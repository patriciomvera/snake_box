import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s39642 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2105533) (lf 16443277380) (lf 155653)) (node (lf 14966579355) (lf 864790088797028363) (lf 118757993938976) (lf 14966579355)) (node (lf 32439015923739) (lf 8486466129995403804700) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076770979996205891734) (lf 1008926169741606970) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1646729) (lf 3293463) (lf 7453277314084833198088) (lf 1646729)) (node (lf 15369281669) (lf 125351036928011) (lf 999907981276201030) (lf 15369281669)) (node (lf 13624713411) (lf 8486403088396713525292) (lf 13624713411) (lf 13624713411)) (node (lf 15101321423) (lf 981894675970031688) (lf 15101321423) (lf 15101321423))) (node (node (lf 1543675923) (lf 3211591) (lf 96766418878476) (lf 1543675923)) (node (lf 103915460059277) (lf 131950455947348) (lf 103915460059277) (lf 103915460059277)) (node (lf 119310502125765) (lf 8633977045384704884788) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892455) (lf 8486484176279750525014) (lf 1892455) (lf 1892455))) (node (node (lf 12416458889) (lf 3424633) (lf 891813891356016662) (lf 12416458889)) (node (lf 3557187603) (lf 810733698726395932) (lf 3557187603) (lf 3557187603)) (node (lf 12396644407632502259728) (lf 963870381587464246) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 202317723713616) (lf 1103490769752735756) (lf 202317723713616) (lf 202317723713616)))) (node (node (node (lf 1335431) (lf 2105585) (lf 5682227753418909384712) (lf 1335431)) (node (lf 12953329823) (lf 1053941277911760948) (lf 12349390886) (lf 12953329823)) (node (lf 35738356211759) (lf 8634103132980131954716) (lf 35738356211759) (lf 35738356211759)) (node (lf 12691900407449987481672) (lf 1080990361923141690) (lf 12691900407449987481672) (lf 12691900407449987481672))) (node (node (lf 11611021453) (lf 3309861) (lf 107761266884616) (lf 11611021453)) (node (lf 15503581351) (lf 963875879145439243) (lf 7453376426261984362564) (lf 15503581351)) (node (lf 11953868501719538221060) (lf 8265123224305089069100) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6510288977) (lf 8486484168583169130568) (lf 6510288977) (lf 6510288977))) (node (node (lf 1220629) (lf 3391829) (lf 118756651761676) (lf 1220629)) (node (lf 7449485359) (lf 1117010364392734806) (lf 7449485359) (lf 7449485359)) (node (lf 15772246211) (lf 8855401024664405458996) (lf 15772246211) (lf 15772246211)) (node (lf 1630363545429098570) (lf 8634085152666482901082) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 85232590831888008332066826) (lf 810733698323546123) (lf 7305631313796454940698) (lf 85232590831888008332066826)) (node (lf 169328347742228) (lf 8043600157037493141532) (lf 169328347742228) (lf 169328347742228)) (node (lf 16174948497) (lf 8412697182392592056374) (lf 16174948497) (lf 16174948497)) (node (lf 974899) (lf 16442884116) (lf 974899) (lf 974899)))) (node (node (node (lf 2483200005) (lf 3293443) (lf 7969669054559328321544) (lf 2483200005)) (node (lf 2885984291) (lf 100064886947894) (lf 12349423658) (lf 2885984291)) (node (lf 35738356162593) (lf 8486313016404165951532) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245066907) (lf 1026926274868314176) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1695889) (lf 3211569) (lf 828743704692031500) (lf 1695889)) (node (lf 96768164659336) (lf 963880280480464968) (lf 118760544075846) (lf 96768164659336)) (node (lf 98531217785703672605851654) (lf 9150620983040286703660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1153045214564843680) (lf 9150639012831959007304) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 810733704834072708) (lf 3514795) (lf 91269397528596) (lf 810733704834072708)) (node (lf 16040583343) (lf 1026943869403299936) (lf 16040583343) (lf 16040583343)) (node (lf 129756332376260) (lf 8634112153373526245428) (lf 129756332376260) (lf 129756332376260)) (node (lf 16175177957) (lf 9150621011627589025888) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214830101) (lf 1008892087498440732) (lf 999900282681540634) (lf 2214830101)) (node (lf 11437512780695877238806) (lf 1080949679992553500) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14430134419) (lf 9150620988537844842550) (lf 14430134419) (lf 14430134419)) (node (lf 2040053) (lf 16442982432) (lf 2040053) (lf 2040053)))) (node (node (node (lf 319495) (lf 3195149) (lf 7453223270889304653832) (lf 319495)) (node (lf 29140078338053) (lf 1080963975187660854) (lf 7969876242132420296752) (lf 29140078338053)) (node (lf 141300197695665) (lf 1008900880973905964) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690034775) (lf 9150566950839874437184) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 2214731785) (lf 3473723) (lf 6272613637970259607564) (lf 2214731785)) (node (lf 1053936882281627786) (lf 117656804573268) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1646665) (lf 1080962874132086836) (lf 1646665) (lf 1646665)) (node (lf 15504007363) (lf 1035951066443415636) (lf 15504007363) (lf 15504007363))) (node (node (lf 10805764245) (lf 3285391) (lf 130851816718356) (lf 10805764245)) (node (lf 12953460911) (lf 1117019160754192486) (lf 12953460911) (lf 12953460911)) (node (lf 14027448523) (lf 7896071254737473241142) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090831) (lf 1103478674856214536) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2214846491) (lf 94567328596012) (lf 855785095008075808) (lf 2214846491)) (node (lf 12953526455) (lf 8412616103305648078876) (lf 12953526455) (lf 12953526455)) (node (lf 48934106488855) (lf 1026930672914726970) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023607) (lf 1103500667370799146) (lf 2023607) (lf 2023607))))) (node (node (node (node (lf 155659) (lf 140753864851644) (lf 1103503967784779846) (lf 155659)) (node (lf 8191210140627843104918) (lf 98961684070411) (lf 93469494558756) (lf 8191210140627843104918)) (node (lf 1414162721943142426) (lf 8265123215508996046876) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287348821) (lf 1080983764853276730) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 352267) (lf 3244315) (lf 936849886690279432) (lf 352267)) (node (lf 8412526040113556504708) (lf 128649974464523) (lf 13557497930) (lf 8412526040113556504708)) (node (lf 14161600707) (lf 981879282807242796) (lf 14161600707) (lf 14161600707)) (node (lf 122610245099679) (lf 1053952271081701448) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1812127763) (lf 3342663) (lf 909828289194442764) (lf 1812127763)) (node (lf 103915460010125) (lf 136348502523988) (lf 103915460010125) (lf 103915460010125)) (node (lf 936859236700815496) (lf 981883680853753908) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13208400242012121219110) (lf 8412724221582542372950) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 828750302433935496) (lf 3539321) (lf 7305793441184017317910) (lf 828750302433935496)) (node (lf 3959840787) (lf 7896017197248293535772) (lf 3959840787) (lf 3959840787)) (node (lf 12396716473473078722576) (lf 1035927976699134006) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419363537) (lf 16442818572) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 1597579) (lf 17249018081) (lf 828739306377019400) (lf 1597579)) (node (lf 12953329821) (lf 1080962874132037643) (lf 7453376409769309945894) (lf 12953329821)) (node (lf 11732417495893935505438) (lf 9150620974244193681436) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14564384969) (lf 900825484228100160) (lf 14564384969) (lf 14564384969))) (node (node (lf 6346382602072256233604) (lf 3260711) (lf 8191246156226359771144) (lf 6346382602072256233604)) (node (lf 11879637157) (lf 1008911876090232843) (lf 7969903274725300846660) (lf 11879637157)) (node (lf 15369576645) (lf 8855419034664868462636) (lf 15369576645) (lf 15369576645)) (node (lf 12986944728738332016672) (lf 8412724213885960978504) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 46731190509573) (lf 3490135) (lf 828747003763834900) (lf 46731190509573)) (node (lf 4228243495) (lf 1026940568519524359) (lf 4228243495) (lf 4228243495)) (node (lf 129207314768067) (lf 8486484157588052852788) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407546245323) (lf 8855464095949909688410) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 711654513434574986) (lf 819740903416971292) (lf 7969732114849716273178) (lf 711654513434574986)) (node (lf 103915996881045) (lf 8633895967397272535068) (lf 103915996881045) (lf 103915996881045)) (node (lf 132506252353681) (lf 9150566945342316298294) (lf 132506252353681) (lf 132506252353681)) (node (lf 1666396739890462770) (lf 1103469879971020826) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 7305604282303086018568) (lf 10000343173)) (node (lf 6644097059) (lf 981884780365135883) (lf 108863060230186) (lf 6644097059)) (node (lf 175926222913568) (lf 7379517379178834346028) (lf 175926222913568) (lf 175926222913568)) (node (lf 122060489244826) (lf 1116998268757901376) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 1302663) (lf 3375413) (lf 81373255860236) (lf 1302663)) (node (lf 1400875) (lf 981894679258415176) (lf 118760812511306) (lf 1400875)) (node (lf 127007083520195) (lf 7896026217641687826484) (lf 127007083520195) (lf 127007083520195)) (node (lf 7181475939) (lf 1026938369496236116) (lf 7181475939) (lf 7181475939))) (node (node (lf 10256777031044682629126) (lf 3424613) (lf 891813891221798932) (lf 10256777031044682629126)) (node (lf 62125695688749) (lf 1053965465221332999) (lf 62125695688749) (lf 62125695688749)) (node (lf 129756332327052) (lf 9150639001836842729524) (lf 129756332327052) (lf 129756332327052)) (node (lf 15906676909) (lf 9150621013826612281444) (lf 15906676909) (lf 15906676909))) (node (node (lf 86322065875085) (lf 1026906486276390940) (lf 7305793443383040573466) (lf 86322065875085)) (node (lf 105015642742935) (lf 7896071240443822080028) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385299) (lf 900825483422728250) (lf 5973385299) (lf 5973385299)) (node (lf 8121147495) (lf 1103490771363348516) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1368199) (lf 3211535) (lf 7305658325498614562824) (lf 1368199)) (node (lf 10773348923200854310916) (lf 105557411708939) (lf 114361021104176) (lf 10773348923200854310916)) (node (lf 9445602264933595545760) (lf 7896071249239915102252) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 105784551419033653416149022) (lf 8855446067257749012544) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 5436088337) (lf 3309887) (lf 7231844329804901122060) (lf 5436088337)) (node (lf 26941055131661) (lf 123151745449991) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933703852103) (lf 8043645206227906461748) (lf 48933703852103) (lf 48933703852103)) (node (lf 8634112179769926238370) (lf 1035953265466703956) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10805764233) (lf 3457393) (lf 7969687076654419230742) (lf 10805764233)) (node (lf 11879686289) (lf 774704901707366428) (lf 11879686289) (lf 11879686289)) (node (lf 13893198023) (lf 8486367065097252634678) (lf 13893198023) (lf 13893198023)) (node (lf 16175194319) (lf 1103490769484300296) (lf 16175194319) (lf 16175194319))) (node (node (lf 2080595991) (lf 94563637493771) (lf 936849888300892192) (lf 2080595991)) (node (lf 16711622839) (lf 9150485866255372320796) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215151174) (lf 117653516222522) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 1103500667773452336) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 548899) (lf 16577716415) (lf 1103500669920936016) (lf 548899)) (node (lf 10625612834976808796176) (lf 981883683873701940) (lf 108862657576996) (lf 10625612834976808796176)) (node (lf 12685058221) (lf 8855419025868775440412) (lf 12685058221) (lf 12685058221)) (node (lf 66526963769431) (lf 1053965465221333050) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 1400971) (lf 3211553) (lf 7305766411889671651336) (lf 1400971)) (node (lf 56628540203047) (lf 136348502523962) (lf 999917876880851032) (lf 56628540203047)) (node (lf 8338874188302428700867) (lf 1053936877918912556) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967038111) (lf 8265105225299742343240) (lf 14967038111) (lf 14967038111))) (node (node (lf 12013707411) (lf 3195211) (lf 7969849200743446724620) (lf 12013707411)) (node (lf 8707655931444491223180) (lf 981902375839809622) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 1053941275965423668) (lf 1663051) (lf 1663051)) (node (lf 1108016365720846534) (lf 9150593984532266614870) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 972878685320429704) (lf 3383707) (lf 7969885235038023893014) (lf 972878685320429704)) (node (lf 12282388643) (lf 8486313007608072929308) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573321) (lf 8043744286519220420662) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153054011731837136) (lf 1103472078591655956) (lf 1153054011731837136) (lf 1153054011731837136)))) (node (node (node (lf 7158066364012550996100) (lf 17248821441) (lf 7969624018563054534664) (lf 7158066364012550996100)) (node (lf 123708011454621) (lf 100059450884107) (lf 7674755353052736733222) (lf 123708011454621)) (node (lf 106115691372703) (lf 6715425585324827770924) (lf 106115691372703) (lf 106115691372703)) (node (lf 16711950553) (lf 8412616123096857378880) (lf 16711950553) (lf 16711950553))) (node (node (lf 385035) (lf 3244331) (lf 111059801817096) (lf 385035)) (node (lf 11879637129) (lf 1053947875249963072) (lf 8191327254005001420868) (lf 11879637129)) (node (lf 1026930679425286276) (lf 8634085127377715462188) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345490641) (lf 9150593976835685220424) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 10182981059645083369476) (lf 3473755) (lf 7969687075554907602964) (lf 10182981059645083369476)) (node (lf 11879702695) (lf 1035947770391609434) (lf 11879702695) (lf 11879702695)) (node (lf 14027415693) (lf 8412724202890844700724) (lf 14027415693) (lf 14027415693)) (node (lf 1071986469458690218) (lf 8855491117547673960538) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 981871590588432522) (lf 900805696441352220) (lf 7305676349792728727578) (lf 981871590588432522)) (node (lf 9002857884217955877012) (lf 900805692213379100) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107603027) (lf 8855446061760190873654) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 16442933274) (lf 2007219) (lf 2007219)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 6125039683181291503624) (lf 11074117765)) (node (lf 15235063971) (lf 1008906378532012043) (lf 8191327239711350259754) (lf 15235063971)) (node (lf 106115691389105) (lf 8264961094718503436332) (lf 106115691389105) (lf 106115691389105)) (node (lf 794715) (lf 8634040102376557953088) (lf 794715) (lf 794715))) (node (node (lf 1695903) (lf 3522869) (lf 5903651734897633214476) (lf 1695903)) (node (lf 90068884478223274941366282) (lf 1026930675532202056) (lf 122060286967896) (lf 90068884478223274941366282)) (node (lf 127007486173379) (lf 8633895980591412068404) (lf 127007486173379) (lf 127007486173379)) (node (lf 6913024067) (lf 1117010363385823316) (lf 6913024067) (lf 6913024067))) (node (node (lf 10671546515) (lf 3408231) (lf 107762072190996) (lf 10671546515)) (node (lf 62125695672337) (lf 1117015861950873696) (lf 62125695672337) (lf 62125695672337)) (node (lf 6376005711) (lf 100061195747382) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929871) (lf 9150639029324633423974) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 103914654638221) (lf 1116978478555529244) (lf 7969903251635556663322) (lf 103914654638221)) (node (lf 9076653869361651925142) (lf 8486367050803601473564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385237) (lf 1026926274868150330) (lf 5973385237) (lf 5973385237)) (node (lf 7986798647) (lf 1103489671985922086) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 9740205138888510980100) (lf 3178773) (lf 91268592222216) (lf 9740205138888510980100)) (node (lf 99517413499043) (lf 9060384826) (lf 972881985465417790) (lf 99517413499043)) (node (lf 1597507) (lf 8486367059599694495788) (lf 1597507) (lf 1597507)) (node (lf 12913148743045081579550) (lf 8855464081656258527296) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 11879456909) (lf 3440961) (lf 87970325725196) (lf 11879456909)) (node (lf 1351106279510458380) (lf 125351037141003) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535120437257) (lf 8633941016587685855284) (lf 44535120437257) (lf 44535120437257)) (node (lf 195719848542244) (lf 1053968763756265556) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 14563860617) (lf 3391859) (lf 828752501456273430) (lf 14563860617)) (node (lf 12953460881) (lf 8043555121041219354652) (lf 12953460881) (lf 12953460881)) (node (lf 16040714439) (lf 7896107283534492270646) (lf 16040714439) (lf 16040714439)) (node (lf 131407411994799) (lf 16442785800) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6375596055) (lf 1026915279751708683) (lf 1071957877122252832) (lf 6375596055)) (node (lf 1515701) (lf 1026906483659014172) (lf 1515701) (lf 1515701)) (node (lf 122610110881943) (lf 126450682986554) (lf 122610110881943) (lf 122610110881943)) (node (lf 25233924184) (lf 134703731900490) (lf 25233924184) (lf 25233924184))))) (node (node (node (node (lf 1204357) (lf 140753998954686) (lf 16443441240) (lf 1204357)) (node (lf 10625756967207516209168) (lf 1008905281906409524) (lf 7305676356389798494246) (lf 10625756967207516209168)) (node (lf 1564735) (lf 8634085118581622439964) (lf 1564735) (lf 1564735)) (node (lf 66526426865737) (lf 1053967664244621370) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 9887580933094851559428) (lf 3178789) (lf 7453367386077380771848) (lf 9887580933094851559428)) (node (lf 11745419427) (lf 105558753935367) (lf 107764890763326) (lf 11745419427)) (node (lf 55531042054213) (lf 8265105209906579554348) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338081) (lf 8855401035659521736776) (lf 6510338081) (lf 6510338081))) (node (node (lf 14161207443) (lf 3178833) (lf 7969885229540465754124) (lf 14161207443)) (node (lf 1433647) (lf 1035945568885194763) (lf 1433647) (lf 1433647)) (node (lf 13893198019) (lf 8265105214304626065460) (lf 13893198019) (lf 13893198019)) (node (lf 1108016365720617126) (lf 9150639020528540401750) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 50031738724379) (lf 123154362793995) (lf 118757322850326) (lf 50031738724379)) (node (lf 29140480991253) (lf 7084369465202851627036) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948553) (lf 8634040096878999814198) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011731607728) (lf 1103486372243030036) (lf 1153054011731607728) (lf 1153054011731607728)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 5903624711100845686792) (lf 4630585349)) (node (lf 123708011454609) (lf 900819990360948790) (lf 122056931524646) (lf 123708011454609)) (node (lf 12819292335) (lf 7896017206044386557996) (lf 12819292335) (lf 12819292335)) (node (lf 6107586587) (lf 9150485886046581620800) (lf 6107586587) (lf 6107586587))) (node (node (lf 1187979) (lf 3440941) (lf 118756383326216) (lf 1187979)) (node (lf 12416491657) (lf 1116998270033264704) (lf 7969903275824812474438) (lf 12416491657)) (node (lf 56630151028807) (lf 8634103141776224976940) (lf 56630151028807) (lf 56630151028807)) (node (lf 141302345375905) (lf 8634112164368642523208) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 10537312389) (lf 3277151) (lf 7231844334202947633172) (lf 10537312389)) (node (lf 12819226795) (lf 1080983766665396314) (lf 12819226795) (lf 12819226795)) (node (lf 15906513093) (lf 9150593965840568942644) (lf 15906513093) (lf 15906513093)) (node (lf 16175177963) (lf 8634103170363527299168) (lf 16175177963) (lf 16175177963))) (node (node (lf 2214830107) (lf 963856091224653852) (lf 855785094605422618) (lf 2214830107)) (node (lf 34638307581975) (lf 1008892084880883740) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586579) (lf 8855464076158700388406) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 1103492970118201376) (lf 1859795) (lf 1859795)))) (node (node (node (lf 13221798021) (lf 3260681) (lf 7674566185375712411656) (lf 13221798021)) (node (lf 8338730055520019054755) (lf 1026920779927552054) (lf 891813893100847152) (lf 8338730055520019054755)) (node (lf 106115557171377) (lf 8855256905078282829868) (lf 106115557171377) (lf 106115557171377)) (node (lf 794653) (lf 8412697187890150195264) (lf 794653) (lf 794653))) (node (node (lf 1140957193) (lf 3522871) (lf 7231817308207136849932) (lf 1140957193)) (node (lf 129204361715875) (lf 1080973870792310856) (lf 129204361715875) (lf 129204361715875)) (node (lf 8486430125394151096454) (lf 98961684119604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772459235) (lf 1053962166686400596) (lf 15772459235) (lf 15772459235))) (node (node (lf 14429708439) (lf 3391851) (lf 114359142055956) (lf 14429708439)) (node (lf 11216124835161333678096) (lf 1117018061242564708) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449731147) (lf 1053942375476838454) (lf 7449731147) (lf 7449731147)) (node (lf 61030076833871) (lf 1103464381204840456) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 846764701413228684) (lf 819749699241558060) (lf 91270202834976) (lf 846764701413228684)) (node (lf 106115288719541) (lf 900805693018800156) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761367) (lf 109956800512058) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 1103503965637296166) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1122437) (lf 3162391) (lf 7969759126551875895304) (lf 1122437)) (node (lf 11611185285) (lf 119852807700491) (lf 13154844740) (lf 11611185285)) (node (lf 5033746499) (lf 7896107278036934131756) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195679) (lf 9150620994035402981440) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 11879587985) (lf 3178821) (lf 91268860657676) (lf 11879587985)) (node (lf 103915728511147) (lf 126453166162004) (lf 103915728511147) (lf 103915728511147)) (node (lf 12101424440460528091144) (lf 7896107282434980642868) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1099008066820260004) (lf 1117021358502264916) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 14563942549) (lf 3539315) (lf 91269531746326) (lf 14563942549)) (node (lf 8855301943827497320592) (lf 8633850931400998748188) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62127843434569) (lf 8486403093894271664182) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911023) (lf 1103473177566429196) (lf 16040911023) (lf 16040911023))) (node (node (lf 12819112095) (lf 1116987274916986924) (lf 7674737335355692335136) (lf 12819112095)) (node (lf 16711688377) (lf 1116978477548601372) (lf 16711688377) (lf 16711688377)) (node (lf 122609976533143) (lf 981902372551442490) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121531563521802424) (lf 16443228222) (lf 1121531563521802424) (lf 1121531563521802424)))))) (node (node (node (node (node (lf 286725) (lf 2007277) (lf 1103492972668338246) (lf 286725)) (node (lf 12819095703) (lf 864790093830291508) (lf 130852622024736) (lf 12819095703)) (node (lf 1414164371814629418) (lf 8634040082585348653084) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9076798002144061472918) (lf 1026940568519524410) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 1138699) (lf 3326231) (lf 96766150443016) (lf 1138699)) (node (lf 125906229502117) (lf 126452897726522) (lf 13289062470) (lf 125906229502117)) (node (lf 14161584323) (lf 8855337969871575646252) (lf 14161584323) (lf 14161584323)) (node (lf 15101321375) (lf 1008916274136907848) (lf 15101321375) (lf 15101321375))) (node (node (lf 1812111379) (lf 3227975) (lf 855785093665898508) (lf 1812111379)) (node (lf 103915728511141) (lf 131948912214027) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455614601) (lf 8855337974269622157364) (lf 114912455614601) (lf 114912455614601)) (node (lf 56631493189671) (lf 8634058128869695373398) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 14563942537) (lf 3449251) (lf 972878684648833046) (lf 14563942537)) (node (lf 3959873587) (lf 7084360458003596869660) (lf 3959873587) (lf 3959873587)) (node (lf 12396716465226540187664) (lf 981884780365381686) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 202317723713584) (lf 1103492968776024076) (lf 202317723713584) (lf 202317723713584)))) (node (node (node (lf 1597575) (lf 2105569) (lf 5903588682303826657288) (lf 1597575)) (node (lf 15100813471) (lf 1053941275965161483) (lf 7305793449980110340134) (lf 15100813471)) (node (lf 35738356211743) (lf 8855464061865049227292) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709622509769) (lf 1117019159478976570) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 10537246853) (lf 3162407) (lf 7453376393276635529224) (lf 10537246853)) (node (lf 15503646887) (lf 981890280943468608) (lf 7674737355146901635140) (lf 15503646887)) (node (lf 13490495683) (lf 8412697176895033917484) (lf 13490495683) (lf 13490495683)) (node (lf 6510288929) (lf 8634058121173113978952) (lf 6510288929) (lf 6510288929))) (node (node (lf 29139004465171) (lf 3490133) (lf 122055186694156) (lf 29139004465171)) (node (lf 3154468903) (lf 1117010364661170262) (lf 3154468903) (lf 3154468903)) (node (lf 15772377291) (lf 9150548929844295155764) (lf 15772377291) (lf 15772377291)) (node (lf 1630363545429098538) (lf 8855446081551400173658) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 120407194837147) (lf 819740897712504839) (lf 7453205266386399789082) (lf 120407194837147)) (node (lf 103915996995733) (lf 8264961085922410414108) (lf 103915996995733) (lf 103915996995733)) (node (lf 132506252353737) (lf 8486484158687564480566) (lf 132506252353737) (lf 132506252353737)) (node (lf 811091) (lf 1103512760522489876) (lf 811091) (lf 811091)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 82472499068936) (lf 4630683653)) (node (lf 3422855203) (lf 963870384875814966) (lf 7305793452179133595690) (lf 3422855203)) (node (lf 175926223028272) (lf 8855247897879028072492) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610245001371) (lf 1035933474257272896) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1302667) (lf 3244337) (lf 7010429357724455305228) (lf 1302667)) (node (lf 101166211170440) (lf 963880277192015883) (lf 122059079008326) (lf 101166211170440)) (node (lf 98531217821735768159698950) (lf 9150638997438796218412) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153045214162190496) (lf 9150666034429723279432) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 1237015) (lf 3539297) (lf 7969759133148945661972) (lf 1237015)) (node (lf 8781505959783715651750) (lf 1026943867054456843) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114362766885004) (lf 8855473082258443518004) (lf 114362766885004) (lf 114362766885004)) (node (lf 1974509) (lf 8855491120846208843872) (lf 1974509) (lf 1974509))) (node (node (lf 88521223397525) (lf 1008892087766876188) (lf 12349292570) (lf 88521223397525)) (node (lf 101717107957927) (lf 1116978477548388380) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569923) (lf 8855491097756464660534) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 1103475378200330276) (lf 2007269) (lf 2007269)))) (node (node (node (lf 581639) (lf 3244301) (lf 90169080578056) (lf 581639)) (node (lf 55528894341157) (lf 1080963975456096310) (lf 7969885249331675054128) (lf 55528894341157)) (node (lf 141300197630113) (lf 1026915279751823404) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690001999) (lf 8412724209487914467392) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 3288473609) (lf 3522875) (lf 6493974566855176880140) (lf 3288473609)) (node (lf 1053937981793255562) (lf 117657073008724) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535120453701) (lf 7379562419573154644020) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007331) (lf 1053965465221333076) (lf 15504007331) (lf 15504007331))) (node (node (lf 10134659209) (lf 3375473) (lf 828747003898052630) (lf 10134659209)) (node (lf 16174686383) (lf 1117021359777448042) (lf 16174686383) (lf 16174686383)) (node (lf 14027448519) (lf 8043645207327418089526) (lf 14027448519) (lf 14027448519)) (node (lf 132507192090799) (lf 134702523547656) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214846487) (lf 900814492534374444) (lf 882806692772347936) (lf 2214846487)) (node (lf 136902151184567) (lf 8486403079600620503068) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232641470535) (lf 1035937872303685690) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577781975) (lf 16443064362) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 286731) (lf 17248936159) (lf 16443293766) (lf 286731)) (node (lf 1318945) (lf 98965375320116) (lf 96768029491236) (lf 1318945)) (node (lf 12953559221) (lf 8412697168098940895260) (lf 12953559221) (lf 12953559221)) (node (lf 48934106603593) (lf 1117012562409111610) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 614411) (lf 3277083) (lf 972878683709308936) (lf 614411)) (node (lf 1368103) (lf 131950455947322) (lf 1071967774337515594) (lf 1368103)) (node (lf 15235342531) (lf 1008900880974118956) (lf 15235342531) (lf 15235342531)) (node (lf 14967070927) (lf 1080973869248577608) (lf 14967070927) (lf 14967070927))) (node (node (lf 5570224147) (lf 3457353) (lf 972878683977744396) (lf 5570224147)) (node (lf 130303739076749) (lf 136347495596043) (lf 130303739076749) (lf 130303739076749)) (node (lf 972888033719779464) (lf 1008905279020630068) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13208400238163494748198) (lf 8486511197877514797142) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 972865490509791368) (lf 3187075) (lf 7969876227838769135638) (lf 972865490509791368)) (node (lf 12282405043) (lf 8043591149838238384156) (lf 12282405043) (lf 12282405043)) (node (lf 14027448521) (lf 1053942375477051446) (lf 14027448521) (lf 14027448521)) (node (lf 132507191877809) (lf 1103512759985618956) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1335443) (lf 17249018049) (lf 7231754255613330292744) (lf 1335443)) (node (lf 15100813469) (lf 1080962875944468532) (lf 7969885243834116915238) (lf 15100813469)) (node (lf 11732417495893667069982) (lf 8855491083462813499420) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 16711885015) (lf 7896107289032050409536) (lf 16711885015) (lf 16711885015))) (node (node (lf 253969) (lf 3309863) (lf 108860778528776) (lf 253969)) (node (lf 12416508069) (lf 1008911878976176192) (lf 111063828348996) (lf 12416508069)) (node (lf 13490495621) (lf 9150566939844758159404) (lf 13490495621) (lf 13490495621)) (node (lf 123710025179345) (lf 8486511190180933402696) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 46732801187861) (lf 3539287) (lf 7010456383720266088468) (lf 46732801187861)) (node (lf 7449468967) (lf 1026940571136852058) (lf 7449468967) (lf 7449468967)) (node (lf 8634058124478159274122) (lf 8634058110177997701172) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962059) (lf 9150612001129799385178) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 8043492070650799079562) (lf 85765799510023) (lf 7305658335394219212826) (lf 8043492070650799079562)) (node (lf 9002857885867424759972) (lf 8855256896282189807644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8855446076609906933904) (lf 8412724203990356328502) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023669) (lf 134702523695130) (lf 2023669) (lf 2023669)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 7453178234893030866952) (lf 11074084997)) (node (lf 11208532131) (lf 981884783653765174) (lf 8781541985277836836906) (lf 11208532131)) (node (lf 106115691421881) (lf 819749695819005996) (lf 106115691421881) (lf 106115691421881)) (node (lf 122060489179290) (lf 8043744292016778559552) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 1433735) (lf 3391797) (lf 5903633720499123699724) (lf 1433735)) (node (lf 58827831877675) (lf 1008916276754251848) (lf 122059347443786) (lf 58827831877675)) (node (lf 118211393167559) (lf 8043600170231632674868) (lf 118211393167559) (lf 118211393167559)) (node (lf 6778806339) (lf 1035945568885194836) (lf 6778806339) (lf 6778806339))) (node (node (lf 10256777044238822162438) (lf 3457381) (lf 972878684514615316) (lf 10256777044238822162438)) (node (lf 62126769446959) (lf 1053965467167572064) (lf 62126769446959) (lf 62126769446959)) (node (lf 1695823) (lf 9150666023434607001652) (lf 1695823) (lf 1695823)) (node (lf 1941677) (lf 8855491123045232099428) (lf 1941677) (lf 1941677))) (node (node (lf 103914386186389) (lf 1035913683047514123) (lf 7453376403172240179226) (lf 103914386186389)) (node (lf 135802505322647) (lf 8043645193033766928412) (lf 135802505322647) (lf 135802505322647)) (node (lf 5704933445) (lf 105558753935418) (lf 5704933445) (lf 5704933445)) (node (lf 8121147479) (lf 1103500666968145956) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1630343) (lf 3244303) (lf 7453232278088559411208) (lf 1630343)) (node (lf 11611185315) (lf 105562444922938) (lf 8191327243009885143088) (lf 11611185315)) (node (lf 9445602264933595480224) (lf 8043645201829859950636) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 12913153249393756520478) (lf 9150593972437638709312) (lf 12913153249393756520478) (lf 12913153249393756520478))) (node (node (lf 5436219409) (lf 3350935) (lf 7305631306099873546252) (lf 5436219409)) (node (lf 24741897609229) (lf 123154362794068) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453641) (lf 8265006135112823734324) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 1053967664244621396) (lf 1876069) (lf 1876069))) (node (node (lf 12416458903) (lf 3482023) (lf 8191048005539336503318) (lf 12416458903)) (node (lf 16174686381) (lf 7379472334386467536924) (lf 16174686381) (lf 16174686381)) (node (lf 14966972619) (lf 8633941017687197483062) (lf 14966972619) (lf 14966972619)) (node (lf 16175194287) (lf 1103492968507588616) (lf 16175194287) (lf 16175194287))) (node (node (lf 4228112411) (lf 94567328809004) (lf 972878685319921696) (lf 4228112411)) (node (lf 12953526453) (lf 963856087936303132) (lf 12953526453) (lf 12953526453)) (node (lf 103367511405016791359471638) (lf 119852807913530) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 206716307161176) (lf 16443113520) (lf 206716307161176) (lf 206716307161176))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16040845503) (lf 1103503968455868496) (lf 77978150488493595035746308)) (node (lf 10625756950164884652048) (lf 981883680853491723) (lf 114360215797796) (lf 10625756950164884652048)) (node (lf 12685058205) (lf 9150566931048665137180) (lf 12685058205) (lf 12685058205)) (node (lf 66526426882121) (lf 1080987063388209210) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 1663115) (lf 3244321) (lf 7969849198544423469064) (lf 1663115)) (node (lf 10846928735012479320070) (lf 136348770959418) (lf 14497022040) (lf 10846928735012479320070)) (node (lf 1613893) (lf 1080958476085788716) (lf 1613893) (lf 1613893)) (node (lf 8265145767599913156766) (lf 8412679177889687191624) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 14161191059) (lf 3244363) (lf 7969876222341210996748) (lf 14161191059)) (node (lf 8707709976289488486540) (lf 1008923973335646294) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 58829979639883) (lf 1080962874132299828) (lf 58829979639883) (lf 58829979639883)) (node (lf 1108016365720846502) (lf 9150611998930776129622) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 972878685320413320) (lf 9328607239) (lf 108861718052886) (lf 972878685320413320)) (node (lf 12282388627) (lf 8633886960198017777692) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595529) (lf 8265105215404137693238) (lf 132505178595529) (lf 132505178595529)) (node (lf 1153054011731837104) (lf 1103473178103300116) (lf 1153054011731837104) (lf 1153054011731837104)))) (node (node (node (lf 872488965) (lf 3162371) (lf 8190984947447971807240) (lf 872488965)) (node (lf 12953329809) (lf 100064886734902) (lf 8191291208715307974694) (lf 12953329809)) (node (lf 12953575607) (lf 810742494819418156) (lf 12953575607) (lf 12953575607)) (node (lf 1117015867454570696) (lf 8486403099391829803072) (lf 1117015867454570696) (lf 1117015867454570696))) (node (node (lf 385055) (lf 3260715) (lf 7969930263337716285448) (lf 385055)) (node (lf 12416508041) (lf 1080969472745799744) (lf 118760409858116) (lf 12416508041)) (node (lf 47833655337027) (lf 8855446056262632734764) (lf 47833655337027) (lf 47833655337027)) (node (lf 123710025113761) (lf 8634103157169387765832) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10537312403) (lf 3539291) (lf 84672327663636) (lf 10537312403)) (node (lf 12819243183) (lf 1053962168632688730) (lf 12819243183) (lf 12819243183)) (node (lf 15906463941) (lf 8486511179185817124916) (lf 15906463941) (lf 15906463941)) (node (lf 1071986469458493610) (lf 9150639022727563657306) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1286173) (lf 85770967351324) (lf 7969759136447480545306) (lf 1286173)) (node (lf 9002857885867424645268) (lf 85767544586268) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107619411) (lf 9150593966940080570422) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 1103472079396962336) (lf 2023651) (lf 2023651)))) (node (node (node (lf 13221601413) (lf 3178761) (lf 828750301493461000) (lf 13221601413)) (node (lf 11476983971) (lf 1008906381418037302) (lf 118758665027626) (lf 11476983971)) (node (lf 106115691389089) (lf 8412535047308448284716) (lf 106115691389089) (lf 106115691389089)) (node (lf 745557) (lf 8855401031261475225664) (lf 745557) (lf 745557))) (node (node (lf 1695919) (lf 3359031) (lf 6272586616372495335436) (lf 1695919)) (node (lf 90068884532267570048622602) (lf 1035937872303685639) (lf 8781650096957661364312) (lf 90068884532267570048622602)) (node (lf 127008023044291) (lf 8855256909476329340980) (lf 127008023044291) (lf 127008023044291)) (node (lf 7181459523) (lf 1008926169741606996) (lf 7181459523) (lf 7181459523))) (node (node (lf 12282159251) (lf 3424615) (lf 7969885233938512265236) (lf 12282159251)) (node (lf 62126769446929) (lf 1117015862219309152) (lf 62126769446929) (lf 62126769446929)) (node (lf 7449747535) (lf 981884780365168694) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929839) (lf 9150666050922397696102) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 103914386137229) (lf 1116978478823964700) (lf 8191327230915257237530) (lf 103914386137229)) (node (lf 9076626847213796245654) (lf 8633941003393546321948) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972254741) (lf 1035933474257109050) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 1103492970520854566) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 9740205138888510980100) (lf 3195157) (lf 6494019600652427411464) (lf 9740205138888510980100)) (node (lf 125905692565667) (lf 5637619723) (lf 12752191550) (lf 125905692565667)) (node (lf 4765294659) (lf 8633941012189639344172) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195735) (lf 9150611986836148224064) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 14026940557) (lf 3473729) (lf 8781370831999322030092) (lf 14026940557)) (node (lf 1351104630041640972) (lf 125353654517844) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933166948361) (lf 8855301945472603127860) (lf 48933166948361) (lf 48933166948361)) (node (lf 1603336999258325028) (lf 1080990361923141716) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 14564139159) (lf 3424627) (lf 7305649325995941199894) (lf 14564139159)) (node (lf 16174817457) (lf 8264916049926136627228) (lf 16174817457) (lf 16174817457)) (node (lf 16040845519) (lf 8043681236124437119030) (lf 16040845519) (lf 16040845519)) (node (lf 16040943823) (lf 1103466580496564236) (lf 16040943823) (lf 16040943823))) (node (node (lf 6375858207) (lf 1026915282369413164) (lf 104464342564896) (lf 6375858207)) (node (lf 16711622837) (lf 1035913683047972892) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415303) (lf 128649974677562) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315284696) (lf 134704671424600) (lf 1153058410315284696) (lf 1153058410315284696))))) (node (node (node (node (lf 1335429) (lf 140753462083774) (lf 16443490398) (lf 1335429)) (node (lf 10805829789) (lf 1026919677798285323) (lf 7969759143044550311974) (lf 10805829789)) (node (lf 35738356244535) (lf 8855446047466539712540) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526963769417) (lf 1080989262411497530) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 9887652990688889487364) (lf 3195173) (lf 7674728314962298044424) (lf 9887652990688889487364)) (node (lf 12282290339) (lf 105562176651328) (lf 108864402407486) (lf 12282290339)) (node (lf 46734143692805) (lf 8412679162496524402732) (lf 46734143692805) (lf 46734143692805)) (node (lf 53332690018385) (lf 9150548940839411433544) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 12013756563) (lf 3244369) (lf 108861046964236) (lf 12013756563)) (node (lf 3288719403) (lf 1035945571368353878) (lf 3288719403) (lf 3288719403)) (node (lf 14698537163) (lf 8412679166894570913844) (lf 14698537163) (lf 14698537163)) (node (lf 9076870067985174806694) (lf 9150666042126304673878) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 50031738740763) (lf 126452897726475) (lf 828750302701420570) (lf 50031738740763)) (node (lf 169328347856932) (lf 7379517370382741323804) (lf 169328347856932) (lf 169328347856932)) (node (lf 14027399313) (lf 8855401025763917086774) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011597390000) (lf 1103489670777962516) (lf 1153054011597390000) (lf 1153054011597390000)))) (node (node (node (lf 1409392645) (lf 3227907) (lf 7305577260705321746440) (lf 1409392645)) (node (lf 8265006124671624773776) (lf 100061195714567) (lf 96768432144426) (lf 8265006124671624773776)) (node (lf 12819292319) (lf 8043591158634331406380) (lf 12819292319) (lf 12819292319)) (node (lf 6107521051) (lf 963875879145603136) (lf 6107521051) (lf 6107521051))) (node (node (lf 1187975) (lf 3457325) (lf 8781623031379431981064) (lf 1187975)) (node (lf 12416589961) (lf 109960223162440) (lf 111063962566726) (lf 12416589961)) (node (lf 56630687899719) (lf 8855464070661142249516) (lf 56630687899719) (lf 56630687899719)) (node (lf 1153045214564909264) (lf 8855473093253559795784) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 12147990677) (lf 3318163) (lf 7305631310497920057364) (lf 12147990677)) (node (lf 16040452267) (lf 1117012562409111563) (lf 16040452267) (lf 16040452267)) (node (lf 14027366541) (lf 8486529193584326639668) (lf 14027366541) (lf 14027366541)) (node (lf 15906726117) (lf 8855464099248444571744) (lf 15906726117) (lf 15906726117))) (node (node (lf 15944730714125) (lf 963856091493089308) (lf 891813891624452122) (lf 15944730714125)) (node (lf 65424633159703) (lf 1026906483658801180) (lf 65424633159703) (lf 65424633159703)) (node (lf 102157552558725185994768402) (lf 9150611981338590085174) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1859763) (lf 1103496268653133856) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1105927) (lf 3293449) (lf 7969714090555602108424) (lf 1105927)) (node (lf 1351717) (lf 1035927978913873974) (lf 972878686393663536) (lf 1351717)) (node (lf 106115557171361) (lf 900814488306401324) (lf 106115557171361) (lf 106115557171361)) (node (lf 696349) (lf 8486484164185122619456) (lf 696349) (lf 696349))) (node (node (lf 2214731789) (lf 3359035) (lf 7305604284502109274124) (lf 2214731789)) (node (lf 783720904639398026) (lf 1080973871060746312) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8486466154191170060422) (lf 981883680853540916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369789635) (lf 1080983764853276756) (lf 15369789635) (lf 15369789635))) (node (node (lf 14429905047) (lf 3441003) (lf 8191327227616722354196) (lf 14429905047)) (node (lf 11879702701) (lf 1053968763756265483) (lf 11879702701) (lf 11879702701)) (node (lf 6375989319) (lf 1080963973643714614) (lf 6375989319) (lf 6375989319)) (node (lf 61030076833839) (lf 1103469878763061256) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 846763051944411276) (lf 819749693805658123) (lf 7674611234566125731872) (lf 846763051944411276)) (node (lf 12416639157) (lf 7896107269240841109532) (lf 12416639157) (lf 12416639157)) (node (lf 48934106587207) (lf 963880277192015930) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130743) (lf 16443031590) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 13490004101) (lf 3211543) (lf 93467615510536) (lf 13490004101)) (node (lf 15369347237) (lf 119856096297018) (lf 909835988728627270) (lf 15369347237)) (node (lf 5570617411) (lf 8043681230626878980140) (lf 5570617411) (lf 5570617411)) (node (lf 123710025162959) (lf 8855491103254022799424) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 14027071633) (lf 3195205) (lf 828755799320117260) (lf 14027071633)) (node (lf 97318390292621) (lf 128651921014868) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101460469257547055112) (lf 8043681235024925491252) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1099004218327990436) (lf 1117024657037197396) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 12416360585) (lf 3252619) (lf 7305676347593705472022) (lf 12416360585)) (node (lf 1466419) (lf 8855211860285916020764) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 8633977046484216512566) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855513644349823500462) (lf 1103475376589717516) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14966595743) (lf 819754097288069172) (lf 108862389141536) (lf 14966595743)) (node (lf 16711688377) (lf 8043744272225569259548) (lf 16711688377) (lf 16711688377)) (node (lf 9076798002144061571270) (lf 1008923970718318650) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410180837560) (lf 1103490773510832196) (lf 1153058410180837560) (lf 1153058410180837560)))))) (node (node (node (node (node (lf 548869) (lf 2007229) (lf 1103496271203270726) (lf 548869)) (node (lf 14966579351) (lf 900818890580885556) (lf 828753601907441700) (lf 14966579351)) (node (lf 1414164371814629402) (lf 8855401011470265925660) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9076798001593970114710) (lf 1035947767908483130) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 106507) (lf 3162395) (lf 882806691161735176) (lf 106507)) (node (lf 125905692565637) (lf 126450682773515) (lf 936859785516154954) (lf 125905692565637)) (node (lf 15235326147) (lf 9150485875051465343020) (lf 15235326147) (lf 15235326147)) (node (lf 122610245099727) (lf 1026930672914825288) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 3422724115) (lf 3260743) (lf 882806691430170636) (lf 3422724115)) (node (lf 97318390243469) (lf 131950724382804) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311039013001) (lf 9150485879449511854132) (lf 119311039013001) (lf 119311039013001)) (node (lf 61029808136231) (lf 8855419057754612645974) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14564139169) (lf 3473785) (lf 12349259798) (lf 14564139169)) (node (lf 3691405347) (lf 7379508363183486566428) (lf 3691405347) (lf 3691405347)) (node (lf 12396716473473078771728) (lf 1008906378532257846) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1657386792661942320) (lf 1103496267310956556) (lf 1657386792661942320) (lf 1657386792661942320)))) (node (node (node (lf 1204363) (lf 2105537) (lf 6124949611188743929864) (lf 1204363)) (node (lf 123708011454623) (lf 1053941278180196404) (lf 7674728331454972461094) (lf 123708011454623)) (node (lf 34638576148527) (lf 9150611967044938924060) (lf 34638576148527) (lf 34638576148527)) (node (lf 136904298930391) (lf 1080992560946430010) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 11610988677) (lf 3211559) (lf 7674737322161552801800) (lf 11610988677)) (node (lf 127005875298467) (lf 981890281211904064) (lf 7969885260326791331908) (lf 127005875298467)) (node (lf 125907571876035) (lf 8486484153190006341676) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510223393) (lf 8855419050058031251528) (lf 6510223393) (lf 6510223393))) (node (node (lf 46732801122323) (lf 3359063) (lf 130851279847436) (lf 46732801122323)) (node (lf 4228243499) (lf 1008926172358901850) (lf 4228243499) (lf 4228243499)) (node (lf 129206509461699) (lf 8265123228703135580212) (lf 129206509461699) (lf 129206509461699)) (node (lf 1630363545428901930) (lf 9150593986731289870426) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 120407060603027) (lf 819740903148535836) (lf 7969714100451206758426) (lf 120407060603027)) (node (lf 99517816152213) (lf 8412535038512355262492) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085524113) (lf 8634058111277509328950) (lf 123709085524113) (lf 123709085524113)) (node (lf 811059) (lf 1103490770423824406) (lf 811059) (lf 811059)))) (node (node (node (lf 4630814725) (lf 3326211) (lf 5903651732698609958920) (lf 4630814725)) (node (lf 2886000675) (lf 981884780365135879) (lf 7969876238833885413418) (lf 2886000675)) (node (lf 175926223028256) (lf 9150395803058917769260) (lf 175926223028256) (lf 175926223028256)) (node (lf 120410684874907) (lf 1053947873035190336) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1433739) (lf 3260721) (lf 7305577262904345001996) (lf 1433739)) (node (lf 101166882275464) (lf 963880280748900424) (lf 130855172161606) (lf 101166882275464)) (node (lf 113812943986883) (lf 7379517383576880857140) (lf 113812943986883) (lf 113812943986883)) (node (lf 1859683) (lf 981902372551442516) (lf 1859683) (lf 1859683))) (node (node (lf 47832447049751) (lf 3375461) (lf 93468420816916) (lf 47832447049751)) (node (lf 1450033) (lf 1035951068658057312) (lf 1450033) (lf 1450033)) (node (lf 129756332376204) (lf 9150620987438333214772) (lf 129756332376204) (lf 129756332376204)) (node (lf 16175177901) (lf 9150639026026098540640) (lf 16175177901) (lf 16175177901))) (node (node (lf 88521223397517) (lf 1026906486007955484) (lf 7969849208440028119066) (lf 88521223397517)) (node (lf 105015777091751) (lf 7379562406379015110684) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569875) (lf 9150639002936354357302) (lf 14698569875) (lf 14698569875)) (node (lf 2007221) (lf 1103478676735262756) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1122439) (lf 3260685) (lf 6494001586253917896712) (lf 1122439)) (node (lf 55528894275589) (lf 1116992772206690358) (lf 108863462883376) (lf 55528894275589)) (node (lf 7121298999747529801888) (lf 1053936877918699564) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 53332690001951) (lf 8486511185782886891584) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 5435957257) (lf 3244351) (lf 828750301761896460) (lf 5435957257)) (node (lf 1417261) (lf 119855827861588) (lf 1417261) (lf 1417261)) (node (lf 48933166964805) (lf 864790090139303988) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772442819) (lf 1080987063388209236) (lf 15772442819) (lf 15772442819))) (node (node (lf 12416376981) (lf 3408241) (lf 7010456384819777716246) (lf 12416376981)) (node (lf 132504104607919) (lf 6641602571436743295004) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966989007) (lf 8265006136212335362102) (lf 14966989007) (lf 14966989007)) (node (lf 16175194343) (lf 1103486371437723656) (lf 16175194343) (lf 16175194343))) (node (node (lf 4228128799) (lf 94563637493767) (lf 891813892027105312) (lf 4228128799)) (node (lf 1515703) (lf 8633977032190565351452) (lf 1515703) (lf 1515703)) (node (lf 52232641372183) (lf 1080973869248479290) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 1103490772168654896) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 286739) (lf 16577847519) (lf 1103496271471706186) (lf 286739)) (node (lf 53330676293663) (lf 963869285364187188) (lf 855785095276511268) (lf 53330676293663)) (node (lf 12953559213) (lf 8486484144393913319452) (lf 12953559213) (lf 12953559213)) (node (lf 66526426882133) (lf 1026943867054456890) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 1155211) (lf 3293467) (lf 999900281473581064) (lf 1155211)) (node (lf 30239724199971) (lf 131948912001035) (lf 972891881070067792) (lf 30239724199971)) (node (lf 14161633475) (lf 1026915279752036396) (lf 14161633475) (lf 14161633475)) (node (lf 14967070879) (lf 1117002666804412488) (lf 14967070879) (lf 14967070879))) (node (node (lf 10134659219) (lf 3490121) (lf 999900281742016524) (lf 10134659219)) (node (lf 6936768500368374268044) (lf 136348770959444) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 972891882211819656) (lf 1026919677798547508) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131407143526599) (lf 8634085150467459645526) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 972878685320429716) (lf 3219847) (lf 107762206408726) (lf 972878685320429716)) (node (lf 12148170915) (lf 8264952078723155656732) (lf 12148170915) (lf 12148170915)) (node (lf 15101206735) (lf 1080963973643927606) (lf 15101206735) (lf 15101206735)) (node (lf 132507057660081) (lf 1103464382010146836) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1597587) (lf 17248952545) (lf 7305541231908302716936) (lf 1597587)) (node (lf 106113677893777) (lf 1116991672963498036) (lf 108862791794726) (lf 106113677893777)) (node (lf 11732412989545260630046) (lf 9150638988642703196188) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136904298930377) (lf 8043681241621995257920) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 385041) (lf 3162411) (lf 8781541966586139164680) (lf 385041)) (node (lf 11208532105) (lf 1026926277485690944) (lf 7969930296323065118788) (lf 11208532105)) (node (lf 125907571875973) (lf 8412724198492798189612) (lf 125907571875973) (lf 125907571875973)) (node (lf 141302345490649) (lf 8634085142770878251080) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 46732801122309) (lf 3178841) (lf 7231817312605183361044) (lf 46732801122309)) (node (lf 7449600047) (lf 1035947770123173978) (lf 7449600047) (lf 7449600047)) (node (lf 14027415749) (lf 8855419039062914973748) (lf 14027415749) (lf 14027415749)) (node (lf 131407411765419) (lf 8855473103149164445786) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 981871590655615114) (lf 85771235573788) (lf 7969741122048971030554) (lf 981871590655615114)) (node (lf 9002857885867424759956) (lf 9150404801462079504412) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 8486511180285328752694) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 1103490770692259866) (lf 2007267) (lf 2007267)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 7969687068957837836296) (lf 13221568645)) (node (lf 11476967587) (lf 1008906378532012039) (lf 111062083518506) (lf 11476967587)) (node (lf 106115691421873) (lf 7896026213243641315372) (lf 106115691421873) (lf 106115691421873)) (node (lf 120410617757850) (lf 8265105220901695832128) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1695879) (lf 3424565) (lf 7305586270103599759372) (lf 1695879)) (node (lf 58827831861283) (lf 1008916277022687304) (lf 118761215164496) (lf 58827831861283)) (node (lf 127007486189767) (lf 8264961099116549947444) (lf 127007486189767) (lf 127007486189767)) (node (lf 6778806307) (lf 1053959967663112276) (lf 6778806307) (lf 6778806307))) (node (node (lf 10256777044239291965446) (lf 3539301) (lf 12349243412) (lf 10256777044239291965446)) (node (lf 35737416605713) (lf 1053965465221333003) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436465227) (lf 864791188308705334) (lf 5436465227) (lf 5436465227)) (node (lf 1957999) (lf 9150639028225121796196) (lf 1957999) (lf 1957999))) (node (node (lf 103914386186381) (lf 1053928081825431563) (lf 7969885237237047148570) (lf 103914386186381)) (node (lf 7010591510958326464662) (lf 8265006121918684200988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5704933397) (lf 981890277923356730) (lf 5704933397) (lf 5704933397)) (node (lf 8121147447) (lf 16443015204) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1122313) (lf 3260687) (lf 7674593206973476683784) (lf 1122313)) (node (lf 12148056227) (lf 109960223064122) (lf 118759067680816) (lf 12148056227)) (node (lf 9445602264933327044768) (lf 8265006130714777223212) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 12913153249393756454942) (lf 8486529200181396406336) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 9731940489) (lf 3375425) (lf 7969714092754625363980) (lf 9731940489)) (node (lf 26941055082509) (lf 123151745449995) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166964745) (lf 8412580087702768582708) (lf 48933166964745) (lf 48933166964745)) (node (lf 55531981545509) (lf 1080989262411497556) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 14563942551) (lf 3539313) (lf 7453205264187376533526) (lf 14563942551)) (node (lf 106114751766673) (lf 774704903452196892) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714443) (lf 8855301946572114755638) (lf 16040714443) (lf 16040714443)) (node (lf 16040943847) (lf 1103500665089097736) (lf 16040943847) (lf 16040943847))) (node (node (lf 6375596059) (lf 981879286095626284) (lf 999900283084193824) (lf 6375596059)) (node (lf 12953526453) (lf 981870486714220572) (lf 12953526453) (lf 12953526453)) (node (lf 119311441748119) (lf 123151745450042) (lf 119311441748119) (lf 119311441748119)) (node (lf 25233924214) (lf 134702926594110) (lf 25233924214) (lf 25233924214))))) (node (node (node (node (lf 1106053) (lf 140753999085790) (lf 16443375696) (lf 1106053)) (node (lf 10625756967207516225564) (lf 981883684142137396) (lf 118758262374436) (lf 10625756967207516225564)) (node (lf 12684992669) (lf 8412724189696705167388) (lf 12684992669) (lf 12684992669)) (node (lf 53332287332425) (lf 1117015860944044090) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 1155085) (lf 3277089) (lf 104462731952136) (lf 1155085)) (node (lf 10847144907794593103878) (lf 900825487650652224) (lf 14899675230) (lf 10847144907794593103878)) (node (lf 55530236715075) (lf 1116987273641623596) (lf 55530236715075) (lf 55530236715075)) (node (lf 1843297) (lf 8486466154184659615816) (lf 1843297) (lf 1843297))) (node (node (lf 10403111059) (lf 3260747) (lf 107761535320076) (lf 10403111059)) (node (lf 8707709974640019669132) (lf 1008923973604081750) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12175256455500754599946) (lf 1116991671688134708) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1071983720075411622) (lf 8855473100950141190230) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1269787) (lf 9328820231) (lf 114359276273686) (lf 1269787)) (node (lf 819754100241744018) (lf 8855247889082935050268) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 132506252353743) (lf 8412679167994082541622) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919390896) (lf 1103475377126588436) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 76974940848136) (lf 1409359877)) (node (lf 15100813457) (lf 864791193341919286) (lf 114360350015526) (lf 15100813457)) (node (lf 12953575599) (lf 7379508371979579588652) (lf 12953575599) (lf 12953575599)) (node (lf 1794139) (lf 8633977051981774651456) (lf 1794139) (lf 1794139))) (node (node (lf 647215) (lf 3309867) (lf 114358336749576) (lf 647215)) (node (lf 12416589989) (lf 1080969473014235200) (lf 122058944790596) (lf 12416589989)) (node (lf 56629748359235) (lf 9150593961442522431532) (lf 56629748359235) (lf 56629748359235)) (node (lf 141302345441489) (lf 8855464086054305038408) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 12147925139) (lf 3178845) (lf 828750302298767380) (lf 12147925139)) (node (lf 16040468655) (lf 1053962168901124186) (lf 16040468655) (lf 16040468655)) (node (lf 13624713357) (lf 8634085131775761973300) (lf 13624713357) (lf 13624713357)) (node (lf 1062978719843958954) (lf 9150666044325327929434) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 18143888236565) (lf 85767544340491) (lf 93468823470106) (lf 18143888236565)) (node (lf 1499191) (lf 963856087936090140) (lf 1499191) (lf 1499191)) (node (lf 5839151171) (lf 8486529194683838267446) (lf 5839151171) (lf 5839151171)) (node (lf 2023635) (lf 1103473178908606496) (lf 2023635) (lf 2023635)))) (node (node (node (lf 11074183301) (lf 3211529) (lf 7305631303900850290696) (lf 11074183301)) (node (lf 12013887651) (lf 1026920779659116598) (lf 122057199960106) (lf 12013887651)) (node (lf 106115691323553) (lf 8486322023603420708908) (lf 106115691323553) (lf 106115691323553)) (node (lf 745501) (lf 9150548936441364922432) (lf 745501) (lf 745501))) (node (node (lf 7600842271574581133446) (lf 3408183) (lf 828747003226963980) (lf 7600842271574581133446)) (node (lf 129204361732267) (lf 1035937874518523976) (lf 130856380121176) (lf 129204361732267)) (node (lf 127008023109831) (lf 864790088797077556) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181459491) (lf 1026940568519524436) (lf 7181459491) (lf 7181459491))) (node (node (lf 14429642899) (lf 3457383) (lf 108861583835156) (lf 14429642899)) (node (lf 11215908654132681342992) (lf 1035953265466703883) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5302214727) (lf 1008906378532044854) (lf 5302214727) (lf 5302214727)) (node (lf 62129856897103) (lf 9150666053121420951658) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 720662262378037388) (lf 810742494416699403) (lf 118757591285786) (lf 720662262378037388)) (node (lf 9076653869361651826838) (lf 8855301932278463594524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5704818709) (lf 1053947873035026490) (lf 5704818709) (lf 5704818709)) (node (lf 2040055) (lf 1103496269055787046) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1188989884648439812) (lf 3227925) (lf 7305676339897124077576) (lf 1188989884648439812)) (node (lf 125906229436579) (lf 9328820282) (lf 891820490707484740) (lf 125906229436579)) (node (lf 5033730115) (lf 8855301941074556616748) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195727) (lf 8634112159970596012096) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 11879456905) (lf 3522881) (lf 90169349013516) (lf 11879456905)) (node (lf 1351106279510409228) (lf 126452897726548) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933703852041) (lf 9150449850652492824628) (lf 48933703852041) (lf 48933703852041)) (node (lf 195719848296484) (lf 1117019159478976596) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 10805747849) (lf 3473779) (lf 828753600967917590) (lf 10805747849)) (node (lf 16174686353) (lf 8412490002516081475612) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 8265042165009354391606) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 1103469879031496716) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805829787) (lf 1053936877918584843) (lf 7969876233336327274528) (lf 10805829787)) (node (lf 16711622837) (lf 1053928081825890332) (lf 16711622837) (lf 16711622837)) (node (lf 119311441649815) (lf 131948912214074) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315284664) (lf 2007224) (lf 1153058410315284664) (lf 1153058410315284664))))) (node (node (node (node (lf 1597573) (lf 135255903944894) (lf 16443621486) (lf 1597573)) (node (lf 106113677910173) (lf 1026919680415924276) (lf 909828290939273254) (lf 106113677910173)) (node (lf 35738356244527) (lf 9150593952646429409308) (lf 35738356244527) (lf 35738356244527)) (node (lf 12691792317210438565960) (lf 1117018059967332410) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 95118293082253) (lf 3227941) (lf 7969876220142187741192) (lf 95118293082253)) (node (lf 15503515811) (lf 105558753935371) (lf 114361960628286) (lf 15503515811)) (node (lf 55530236715013) (lf 8855401020266358947884) (lf 55530236715013) (lf 55530236715013)) (node (lf 53332690018337) (lf 8265123239698251857992) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 14161240211) (lf 3342673) (lf 114358605185036) (lf 14161240211)) (node (lf 3288719399) (lf 1080981567373705302) (lf 3288719399) (lf 3288719399)) (node (lf 15772278987) (lf 8486466143189543338036) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 8412724223781565628506) (lf 1925227) (lf 1925227))) (node (node (lf 50031738707987) (lf 774704907143184412) (lf 7010483408616565243930) (lf 50031738707987)) (node (lf 169328347856916) (lf 819740899725983772) (lf 169328347856916) (lf 169328347856916)) (node (lf 16175079633) (lf 9150548930943806783542) (lf 16175079633) (lf 16175079633)) (node (lf 974947) (lf 1103496267847827476) (lf 974947) (lf 974947)))) (node (node (node (lf 2483134469) (lf 3260675) (lf 81372987424776) (lf 2483134469)) (node (lf 1335331) (lf 100064618512438) (lf 855785095679164458) (lf 1335331)) (node (lf 864796144030826654) (lf 8264952087519248678956) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 52232909840411) (lf 981890277923520576) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1302673) (lf 3522861) (lf 122054918258696) (lf 1302673)) (node (lf 828759099600830600) (lf 109960491597896) (lf 7969930297422576746566) (lf 828759099600830600)) (node (lf 56630687948871) (lf 9150611975841031946284) (lf 56630687948871) (lf 56630687948871)) (node (lf 1013431976446263456) (lf 9150620998433449492552) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 12147925125) (lf 3342687) (lf 7969714097152671875092) (lf 12147925125)) (node (lf 12819226791) (lf 1117012563684425818) (lf 12819226791) (lf 12819226791)) (node (lf 15906513037) (lf 8855464075059188760628) (lf 15906513037) (lf 15906513037)) (node (lf 1941739) (lf 9150612004428334268512) (lf 1941739) (lf 1941739))) (node (node (lf 1946378261) (lf 981870489734168604) (lf 909828290133966874) (lf 1946378261)) (node (lf 11437512784544503578662) (lf 1035913683047759900) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698602707) (lf 8634112154473037873206) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 1103500666699710496) (lf 1728691) (lf 1728691)))) (node (node (node (lf 73735) (lf 3326217) (lf 8191075019440519381000) (lf 73735)) (node (lf 29140078338083) (lf 1053942377423388726) (lf 12349472816) (lf 29140078338083)) (node (lf 106115557105825) (lf 94563637608492) (lf 106115557105825) (lf 106115557105825)) (node (lf 1567305452923551772) (lf 8634058116775067467840) (lf 1567305452923551772) (lf 1567305452923551772))) (node (node (lf 3288473613) (lf 3391803) (lf 7453178237092054122508) (lf 3288473613)) (node (lf 8633859947400709554314) (lf 1117002667811340360) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466157489772093574) (lf 1008905279020417076) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15369789603) (lf 1117012562409111636) (lf 15369789603) (lf 15369789603))) (node (node (lf 118209782145171) (lf 3457387) (lf 118757188632596) (lf 118209782145171)) (node (lf 106114751783085) (lf 1117019160485757030) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731143) (lf 7379562420672666271798) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090855) (lf 1103472077786349576) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 846764701413179532) (lf 94567060160556) (lf 93469226123296) (lf 846764701413179532)) (node (lf 12416639157) (lf 8043681221830785957916) (lf 12416639157) (lf 12416639157)) (node (lf 52232775721031) (lf 981894675969933370) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023655) (lf 1103512761730449446) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1187977) (lf 3227927) (lf 828759097586614280) (lf 1187977)) (node (lf 12148056197) (lf 123154631229498) (lf 936857586492899398) (lf 12148056197)) (node (lf 6644359235) (lf 8265042159511796252716) (lf 6644359235) (lf 6644359235)) (node (lf 15101321431) (lf 9150639008433912496192) (lf 15101321431) (lf 15101321431))) (node (node (lf 14027202705) (lf 3342661) (lf 7969759128750899150860) (lf 14027202705)) (node (lf 103915460059301) (lf 128649974677515) (lf 103915460059301) (lf 103915460059301)) (node (lf 12101460473106039095304) (lf 8265042163909842763828) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9003074083391570215076) (lf 8265123247394833252438) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14563844233) (lf 3375481) (lf 7969759134248457289750) (lf 14563844233)) (node (lf 3691421747) (lf 9150359765465805717532) (lf 3691421747) (lf 3691421747)) (node (lf 53331750363153) (lf 8855337975369133785142) (lf 53331750363153) (lf 53331750363153)) (node (lf 1974385) (lf 1103478675124649996) (lf 1974385) (lf 1974385))) (node (node (lf 10671579287) (lf 819754091852234763) (lf 7674755349754201849888) (lf 10671579287)) (node (lf 2039993) (lf 8265105201110486532124) (lf 2039993) (lf 2039993)) (node (lf 8191327264458147414166) (lf 1026938369496236090) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105589) (lf 1103496271069052996) (lf 2105589) (lf 2105589)))))) (node (node (node (node (node (lf 548871) (lf 1941693) (lf 1103500669249847366) (lf 548871)) (node (lf 14966841503) (lf 98965106884660) (lf 7305658340891777351716) (lf 14966841503)) (node (lf 1414164371814563866) (lf 9150548916650155622428) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1777753) (lf 1053962166686400570) (lf 1777753) (lf 1777753))) (node (node (lf 221195) (lf 3195163) (lf 891813890416492552) (lf 221195)) (node (lf 125906229436549) (lf 128651921014842) (lf 972888582535184458) (lf 125906229436549)) (node (lf 13624729795) (lf 963864884029325356) (lf 13624729795) (lf 13624729795)) (node (lf 14967070935) (lf 1035937872303784008) (lf 14967070935) (lf 14967070935))) (node (node (lf 5570207763) (lf 3293511) (lf 891813890684928012) (lf 5570207763)) (node (lf 103915728511117) (lf 136347495596039) (lf 103915728511117) (lf 103915728511117)) (node (lf 7969930299079227113608) (lf 963869282075836468) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13208400242012121219142) (lf 9150566962934502342742) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 14564139145) (lf 3506553) (lf 8191210135125922136086) (lf 14564139145)) (node (lf 3691405331) (lf 810733700471226396) (lf 3691405331) (lf 3691405331)) (node (lf 101553901350691461298454544) (lf 1026920777310175286) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 202317723467824) (lf 1103503963892465676) (lf 202317723467824) (lf 202317723467824)))) (node (node (node (lf 1335435) (lf 17249018097) (lf 6493884492663606050824) (lf 1335435)) (node (lf 10805813393) (lf 1080962874132037639) (lf 7969876236634862157862) (lf 10805813393)) (node (lf 34638576148511) (lf 8855473069064303984668) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272279) (lf 1117021358502264890) (lf 15101272279) (lf 15101272279))) (node (node (lf 11611119757) (lf 3227943) (lf 7969885227341442498568) (lf 11611119757)) (node (lf 8486322024707295297670) (lf 1008911878707740736) (lf 108864805060676) (lf 8486322024707295297670)) (node (lf 15369543875) (lf 8634058105779951190060) (lf 15369543875) (lf 15369543875)) (node (lf 53332287299617) (lf 9150566955237920948296) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 29139004465157) (lf 3408215) (lf 82473304375316) (lf 29139004465157)) (node (lf 7449468971) (lf 1008926172627337306) (lf 7449468971) (lf 7449468971)) (node (lf 129207314800843) (lf 8412697181293080428596) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630361895557480490) (lf 8486529214475047567450) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 120407194820755) (lf 819740897712504843) (lf 7305649328194964455450) (lf 120407194820755)) (node (lf 103916265447573) (lf 8486322014807327686684) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178546321) (lf 8855419040162426601526) (lf 132505178546321) (lf 132505178546321)) (node (lf 679987) (lf 16442900502) (lf 679987) (lf 679987)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 828747002958528520) (lf 9463472261)) (node (lf 3422871587) (lf 981884783385329718) (lf 107763548586026) (lf 3422871587)) (node (lf 1441187619047604256) (lf 7084369473998944649260) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122060489244874) (lf 1080969471202066496) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 1695883) (lf 3309873) (lf 7969660049559096819724) (lf 1695883)) (node (lf 101166882259080) (lf 981894675969933319) (lf 114362765934666) (lf 101166882259080)) (node (lf 118210990497987) (lf 819754093865517108) (lf 118210990497987) (lf 118210990497987)) (node (lf 6913040483) (lf 1008923970718318676) (lf 6913040483) (lf 6913040483))) (node (node (lf 10256632915856606773254) (lf 3391845) (lf 96766955749396) (lf 10256632915856606773254)) (node (lf 35737416622125) (lf 1035951066443415563) (lf 35737416622125) (lf 35737416622125)) (node (lf 129755929673868) (lf 8855491096656953032756) (lf 129755929673868) (lf 129755929673868)) (node (lf 1941733) (lf 9150666047623862812768) (lf 1941733) (lf 1941733))) (node (node (lf 103914654638235) (lf 1026906483658555403) (lf 8191210137324945391642) (lf 103914654638235)) (node (lf 105015642841239) (lf 864776895999770652) (lf 105015642841239) (lf 105015642841239)) (node (lf 981902380672499858) (lf 9150666024534118629430) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 1103489671851704356) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1237127) (lf 3162383) (lf 7231871349203642138632) (lf 1237127)) (node (lf 10773132750418740527108) (lf 1116992772475125814) (lf 7969903263730184568880) (lf 10773132750418740527108)) (node (lf 9445602264933595545776) (lf 864785692092792876) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 52232909938719) (lf 8634085138372831739968) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 3288604689) (lf 3277119) (lf 7010483400919983849484) (lf 3288604689)) (node (lf 26941055131685) (lf 119856096297044) (lf 26941055131685) (lf 26941055131685)) (node (lf 40136939708425) (lf 7896071253637961613364) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772442787) (lf 1117015860944044116) (lf 15772442787) (lf 15772442787))) (node (node (lf 14563860629) (lf 3441009) (lf 7305604289999667413014) (lf 14563860629)) (node (lf 12953460909) (lf 6715389547731715719196) (lf 12953460909) (lf 12953460909)) (node (lf 16040730831) (lf 8412580088802280210486) (lf 16040730831) (lf 16040730831)) (node (lf 132507192058031) (lf 1103489669972656136) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6375612447) (lf 94567060373548) (lf 909828290536620064) (lf 6375612447)) (node (lf 16711622839) (lf 8855337961075482624028) (lf 16711622839) (lf 16711622839)) (node (lf 65426780905495) (lf 1117002666804314170) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577650871) (lf 1103496269726875696) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 548883) (lf 16577847487) (lf 16443326538) (lf 548883)) (node (lf 53330676293661) (lf 981883680853491719) (lf 12349374500) (lf 53330676293661)) (node (lf 12953559197) (lf 8634058096983858167836) (lf 12953559197) (lf 12953559197)) (node (lf 53332287348809) (lf 1035951066443415610) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 1269899) (lf 3178785) (lf 12349145096) (lf 1269899)) (node (lf 56628540137507) (lf 131950724382778) (lf 13960151120) (lf 56628540137507)) (node (lf 15235375299) (lf 1035922479140995116) (lf 15235375299) (lf 15235375299)) (node (lf 14967038159) (lf 8043744296414825070664) (lf 14967038159) (lf 14967038159))) (node (node (lf 10403094675) (lf 3162443) (lf 12349177868) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 981902375571374166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 972891882211803272) (lf 1035926877187506228) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 131407143297191) (lf 8855446079352376918102) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 972878684649324680) (lf 3416479) (lf 7674737329858134196246) (lf 972878684649324680)) (node (lf 12148170899) (lf 8412526031313100505116) (lf 12148170899) (lf 12148170899)) (node (lf 16174948559) (lf 1116992771199762486) (lf 16174948559) (lf 16174948559)) (node (lf 141303419117745) (lf 1103469879568367636) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 1597603) (lf 17248952513) (lf 7453115184498247565320) (lf 1597603)) (node (lf 123705863938193) (lf 100064618299446) (lf 8781541983078813581350) (lf 123705863938193)) (node (lf 106115691372719) (lf 9150666010240467468316) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101272265) (lf 8265042170506912530496) (lf 15101272265) (lf 15101272265))) (node (node (lf 647185) (lf 3195179) (lf 8191264170624869285896) (lf 647185)) (node (lf 12416589991) (lf 1035933474257109003) (lf 114362363281476) (lf 12416589991)) (node (lf 15369543813) (lf 8486511174787770613804) (lf 15369543813) (lf 15369543813)) (node (lf 123710025179297) (lf 8855446071655795523656) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 10182981046450943836164) (lf 3277145) (lf 7305604288900155785236) (lf 10182981046450943836164)) (node (lf 11879702699) (lf 1035947767908483083) (lf 11879702699) (lf 11879702699)) (node (lf 15906513099) (lf 9150566944242804670516) (lf 15906513099) (lf 15906513099)) (node (lf 1071986469458690250) (lf 9150621008329054142554) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 981870491076804746) (lf 864776899690758172) (lf 828755800259641370) (lf 981870491076804746)) (node (lf 9002839869819446395028) (lf 864776894657544220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 8634085132875273601078) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 1103500666297057306) (lf 2007251) (lf 2007251)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 84671522357256) (lf 10000375941)) (node (lf 12013838499) (lf 1008906381149601846) (lf 114360618450986) (lf 12013838499)) (node (lf 106115691421857) (lf 8043600165833586163756) (lf 106115691421857) (lf 106115691421857)) (node (lf 999919527894007962) (lf 8412679173491640680512) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1433759) (lf 3473717) (lf 82472767504396) (lf 1433759)) (node (lf 90067113590792198824411146) (lf 1026930675263766600) (lf 122059750096976) (lf 90067113590792198824411146)) (node (lf 127008023060679) (lf 8412535051706494795828) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181492323) (lf 1080981565829988436) (lf 7181492323) (lf 7181492323))) (node (node (lf 84023517546408279781031942) (lf 3359079) (lf 7969849205141493235732) (lf 84023517546408279781031942)) (node (lf 62126769446957) (lf 1080987064931844192) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465223) (lf 900819985864540214) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929895) (lf 9150666049822886068324) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 88521223348365) (lf 1053928084040663068) (lf 108861986488346) (lf 88521223348365)) (node (lf 9076653869361651925158) (lf 8412580074508629049372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385285) (lf 1008911876090232890) (lf 5973385285) (lf 5973385285)) (node (lf 7986798679) (lf 1103486373450989606) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1188959098322862084) (lf 3326223) (lf 7969741112153366380552) (lf 1188959098322862084)) (node (lf 15369281699) (lf 109960491499578) (lf 909831590682116158) (lf 15369281699)) (node (lf 9445602263833815416992) (lf 8412580083304722071596) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 12913153249393488019486) (lf 8634103152771341254720) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 10805715085) (lf 3408193) (lf 8191075021639542636556) (lf 10805715085)) (node (lf 1351106279510458404) (lf 123154631229524) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933703852101) (lf 8486367063997741006900) (lf 48933703852101) (lf 48933703852101)) (node (lf 195719848542276) (lf 1117018059967332436) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 12416376969) (lf 3359091) (lf 87970996813846) (lf 12416376969)) (node (lf 132503030833297) (lf 7895981168451274506268) (lf 132503030833297) (lf 132503030833297)) (node (lf 14966972615) (lf 900819986669961270) (lf 14966972615) (lf 14966972615)) (node (lf 131407411994831) (lf 1103503963624030216) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 4228112407) (lf 1008900883591462956) (lf 12349341728) (lf 4228112407)) (node (lf 136902151184565) (lf 1008892084881096732) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610110881991) (lf 125351037141050) (lf 122610110881991) (lf 122610110881991)) (node (lf 206716307161176) (lf 134703463465030) (lf 206716307161176) (lf 206716307161176))))) (node (node (node (node (lf 1138821) (lf 140753999085758) (lf 1103503968992739416) (lf 1138821)) (node (lf 10625756967207516225552) (lf 1008905281637974068) (lf 828755801064947750) (lf 10625756967207516225552)) (node (lf 864795044384964764) (lf 8486511165991677591580) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 66526963769429) (lf 1035953265466703930) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 80999653353768227677749252) (lf 3326241) (lf 7305793433487435923464) (lf 80999653353768227677749252)) (node (lf 10847144912193109417990) (lf 900825487919087680) (lf 15973417070) (lf 10847144912193109417990)) (node (lf 55531042021443) (lf 8043744281021662281772) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510338129) (lf 8634040106774604464200) (lf 6510338129) (lf 6510338129))) (node (node (lf 12013723795) (lf 3342667) (lf 7674737324360576057356) (lf 12013723795)) (node (lf 8707709976289488437388) (lf 1035945571099918422) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12175328513094792527882) (lf 8043744285419708792884) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1108012517094375590) (lf 8855491115348650704982) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 50029859676187) (lf 117656804573195) (lf 8191327228716233981974) (lf 50029859676187)) (node (lf 1482805) (lf 9150395794262824747036) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 8486466144289054965814) (lf 15101206729) (lf 15101206729)) (node (lf 9445818464107209818288) (lf 1103478675661520916) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 2483101701) (lf 3195139) (lf 5682263782215928414216) (lf 2483101701)) (node (lf 15101075617) (lf 900819990092513334) (lf 118758396592166) (lf 15101075617)) (node (lf 12953575583) (lf 810742496564248620) (lf 12953575583) (lf 12953575583)) (node (lf 6107586635) (lf 8855337980866691924032) (lf 6107586635) (lf 6107586635))) (node (node (lf 81605370723245044590002182) (lf 3391789) (lf 8191327221019652587528) (lf 81605370723245044590002182)) (node (lf 11879620745) (lf 1116998269764829248) (lf 130855037943876) (lf 11879620745)) (node (lf 47834058006599) (lf 8486529189186280128556) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709622460577) (lf 9150611991234194735176) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 99516339626131) (lf 3211615) (lf 7010483405318030360596) (lf 99516339626131)) (node (lf 11745452199) (lf 1080983766396960858) (lf 11745452199) (lf 11745452199)) (node (lf 15906463885) (lf 8855446060660679245876) (lf 15906463885) (lf 15906463885)) (node (lf 1071985919098699946) (lf 8486529217773582450784) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 18143888236557) (lf 85771235786780) (lf 7969786158045244817434) (lf 18143888236557)) (node (lf 30239992635415) (lf 981870486714007580) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151123) (lf 8634103147273783115830) (lf 5839151123) (lf 5839151123)) (node (lf 2023603) (lf 1103490771094913056) (lf 2023603) (lf 2023603)))) (node (node (node (lf 13221666949) (lf 3227913) (lf 7453205256490795139080) (lf 13221666949)) (node (lf 15235113123) (lf 1026920777309929483) (lf 882806693846089776) (lf 15235113123)) (node (lf 141300197744817) (lf 8633895976193365557292) (lf 141300197744817) (lf 141300197744817)) (node (lf 794709) (lf 8265123235300205346880) (lf 794709) (lf 794709))) (node (node (lf 1187857) (lf 3424567) (lf 7010456379322219577356) (lf 1187857)) (node (lf 129204227498147) (lf 1053952273028038728) (lf 130856782774366) (lf 129204227498147)) (node (lf 7896134315035445444742) (lf 900818886352912436) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15504023779) (lf 1035947767908483156) (lf 15504023779) (lf 15504023779))) (node (node (lf 12282224791) (lf 3359083) (lf 111060607123476) (lf 12282224791)) (node (lf 11216124826914795126800) (lf 1053967666190827620) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6375989323) (lf 1026920777309962294) (lf 6375989323) (lf 6375989323)) (node (lf 62129856897071) (lf 1103458883646619656) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 846764701413228692) (lf 810742500255236140) (lf 90170691190816) (lf 846764701413228692)) (node (lf 9076653868811560468630) (lf 9150449837458353291292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544182333624451366932) (lf 1080969471201902650) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130791) (lf 1103500667102363686) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1188989885118226438) (lf 3277077) (lf 7453250292487068925960) (lf 1188989885118226438)) (node (lf 12148121765) (lf 119855827861562) (lf 936856486981271620) (lf 12148121765)) (node (lf 5570601027) (lf 900814489111822380) (lf 5570601027) (lf 5570601027)) (node (lf 15101321435) (lf 8855473088855513284672) (lf 15101321435) (lf 15101321435))) (node (node (lf 14026940553) (lf 3547567) (lf 7674593209172499939340) (lf 14026940553)) (node (lf 97318390292645) (lf 126450682986507) (lf 97318390292645) (lf 97318390292645)) (node (lf 12101460473106039095364) (lf 900818887158333492) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1099008066820260036) (lf 1080992560946430036) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 12416458901) (lf 3506547) (lf 7305658333195195957270) (lf 12416458901)) (node (lf 132504104607889) (lf 8486276978811053899804) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750412361) (lf 8412616117599299239990) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 1103472078054785036) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805829783) (lf 1116987274648551468) (lf 107762877497376) (lf 10805829783)) (node (lf 1581241) (lf 1080949679992766492) (lf 1581241) (lf 1581241)) (node (lf 135804250415255) (lf 136347495596090) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302812229816) (lf 1103500668712976446) (lf 9445854497302812229816) (lf 9445854497302812229816))))) (node (node (node (node (lf 1204359) (lf 2105593) (lf 5460866824533992112136) (lf 1204359)) (node (lf 123705863954589) (lf 1053941275965161479) (lf 972878685722574886) (lf 123705863954589)) (node (lf 35738356244511) (lf 8486529180390187106332) (lf 35738356244511) (lf 35738356244511)) (node (lf 12691900403601495457864) (lf 1053968763756265530) (lf 12691900403601495457864) (lf 12691900403601495457864))) (node (node (lf 10537279629) (lf 3260709) (lf 8191237149027105013768) (lf 10537279629)) (node (lf 12282355879) (lf 105562445086784) (lf 118760007204926) (lf 12282355879)) (node (lf 55531042021381) (lf 9150548925446248644652) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332689952801) (lf 8412697192288196706376) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7748434236364146507923) (lf 3277139) (lf 8191327223218675843084) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 1080981567642140758) (lf 4228259887) (lf 4228259887)) (node (lf 14698504387) (lf 8634040095779488186420) (lf 14698504387) (lf 14698504387)) (node (lf 61030076604459) (lf 8486511200076538052698) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 85231410240267290920763402) (lf 810733698323546119) (lf 7231844337501482516506) (lf 85231410240267290920763402)) (node (lf 1387137825643986964) (lf 7896026204447548293148) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101206673) (lf 8265123229802647207990) (lf 15101206673) (lf 15101206673)) (node (lf 974931) (lf 1103500665894404116) (lf 974931) (lf 974931)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 7305586267904576503816) (lf 4630618117)) (node (lf 2617548835) (lf 100061195714571) (lf 972878685991010346) (lf 2617548835)) (node (lf 1581121) (lf 8412526040109193527340) (lf 1581121) (lf 1581121)) (node (lf 12765570287405265141786) (lf 1008911876090396736) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 1433745) (lf 3178801) (lf 130851011411976) (lf 1433745)) (node (lf 101166882275492) (lf 963880277192015879) (lf 114362497499206) (lf 101166882275492)) (node (lf 98530627489893313900199942) (lf 8634112148975479734316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153045214564909216) (lf 8855491107652069310536) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 99516339626117) (lf 3490145) (lf 87970862596116) (lf 99516339626117)) (node (lf 16040452263) (lf 1026943867054456839) (lf 16040452263) (lf 16040452263)) (node (lf 15906414733) (lf 9150611980239078457396) (lf 15906414733) (lf 15906414733)) (node (lf 15906726061) (lf 8634112177562782056544) (lf 15906726061) (lf 15906726061))) (node (node (lf 18143888187405) (lf 981870490002604060) (lf 972878684917268506) (lf 18143888187405)) (node (lf 11437512784544503578646) (lf 1053928081825677340) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430134467) (lf 8855473083357955145782) (lf 14430134467) (lf 14430134467)) (node (lf 1108019663920054450) (lf 1103503965234642976) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 188423) (lf 3178765) (lf 87970057289736) (lf 188423)) (node (lf 55528894275619) (lf 1053942377691824182) (lf 7305793455477668479024) (lf 55528894275619)) (node (lf 106115288670369) (lf 981879282807029804) (lf 106115288670369) (lf 106115288670369)) (node (lf 1826911) (lf 8855419045659984740416) (lf 1826911) (lf 1826911))) (node (node (lf 5435957261) (lf 3440955) (lf 7969687071156861091852) (lf 5435957261)) (node (lf 1053937981860438154) (lf 1117002668079775816) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8486466157489704943750) (lf 1035926877187293236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772475619) (lf 1026943867054456916) (lf 15772475619) (lf 15772475619))) (node (node (lf 7896026205551422750854) (lf 3539307) (lf 122055723565076) (lf 7896026205551422750854)) (node (lf 132503030849709) (lf 1117019159478976523) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449862223) (lf 864791189650931766) (lf 7449862223) (lf 7449862223)) (node (lf 16175194347) (lf 1103473177297993736) (lf 16175194347) (lf 16175194347))) (node (node (lf 1302559) (lf 94561892663307) (lf 96767761055776) (lf 1302559)) (node (lf 12953526455) (lf 8265042150715703230492) (lf 12953526455) (lf 12953526455)) (node (lf 52232775720983) (lf 1008916274136809530) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023639) (lf 1103478677137915946) (lf 2023639) (lf 2023639)))) (node (node (node (lf 13490069641) (lf 3277079) (lf 7231916385199915925512) (lf 13490069641)) (node (lf 15369412773) (lf 125353386082362) (lf 972886383511928902) (lf 15369412773)) (node (lf 13356277955) (lf 8412616112101741101100) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162911) (lf 963880277192114248) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 7674638256168252833928) (lf 3162439) (lf 93467883945996) (lf 7674638256168252833928)) (node (lf 95119232770189) (lf 128652189450324) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614661) (lf 8412616116499787612212) (lf 114912455614661) (lf 114912455614661)) (node (lf 1099008066820014244) (lf 8412697199984778100822) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 14564139157) (lf 3408249) (lf 7969786155846221561878) (lf 14564139157)) (node (lf 3959857203) (lf 6715425576528734748700) (lf 3959857203) (lf 3959857203)) (node (lf 62127843385361) (lf 9150485880549023481910) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856716849) (lf 134702523580428) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12819095707) (lf 98965375107124) (lf 114359947362336) (lf 12819095707)) (node (lf 34638576050203) (lf 8412679153700431380508) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061571222) (lf 1080981565829988410) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105581) (lf 1103500669115629636) (lf 2105581) (lf 2105581)))))))
set_option maxRecDepth 524288 in
private def p39642 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11fc258542d82b21802a15c4cf0c014bf604892fc90db258449c866c852b018414a40b790da02daa14c03d183f036c60f53e380c24f8aa13c62f0d85509607e94238aca0352433c01310ce218a484c909013550861b080d4a83f0d8c06a487792c221daa0ec0f303b9506e41f8852a83325b447b88f50891505e1f283cea82b1c1c4b88950a8270234a08c0930a89503e191938092232634488540d81220cbc06a540b86de03529d0c0b727420522295c0930a555026034833101a9501e2ce879a829f07ac043814ea80b0ee49c8414f82120ee40a754038066026aa00c85711614ffe2a6805d08f213ac26053fd81e60c5a437c86f016d219e4bd883a80e702dc433898b10a601ca9fdc05d02914fe643380b692e3263c4b887a8a7eb01749fa53f790ae230a03bc05d00ed4fd601b806ea7e7038418e9390a7e301749cc53ef88820d629d4c69f0b0d4e4602e93a9127622ac149800d00064e429d4c05d10b622049d448e792c2239a9f1c10903d202241ff83b9033e4f8c9f6c87d111120e600980b7107220da45ac93b1169242648480b690d321a405b4919816e160448c8866a7d70cd43c853e9a7ba11229f3d3c304214f9642b8862a7c704240a342cf81120b3a46ec98f11b94f864b088b2a7670234078830527654f7e11b86c2a7bb2604478484390862472491c93b1081213642689229303260c4c04921931e24829edc37f07394f66079879a91db110c46dc8ed11b54f5e15483cea6c34d841cd53d58b3a1e5a9e9c37f07354f4623781cf81de073a9e7c37f279b101446d899112fa1fb29e5c56701a94f261a282c4808f03b40234969817a030c4b453c186fe4f02456c98b11594f1e10380d4a78b25ec45353c39126215e4bd8856a76f01849db414f80be02dc9d0814ea7830e6c9ad8404a77f264446d53bd890215229ddc08505da026a9dcc39b11834d843f648af915e23041ab53b7806a01ba9b4d3690fd921864c68860a76b14c43cb53898f524e244a253b380a202a29d5c08900c209149d582d1114a4ec64c688aea75f08c4237539d80c24eaa60fc1e1036e02dc04c890990ce262c42f4047811a011c054490796ee2e441318c1e9147058c0eb48479212210e05b884710dd20d645188ab106a210c4298907273921ae43580b6a73b4e74039490392f6240a9d6c8ab1276241a9d5c24505294ea60378001028d4e9e43088c1931a23029d2c0930ac203529d1d3a1016d4e7e9cf80b690fb25ec43e53a190fa25ec435539f90da4ca40a348c79086231a9cec0050981073e04681cf12d121e64c58878a737017c01b80e1273301bc9bfc0b726fe214a9cbc96111154cce9998354a71b4e344514915867a0f4a47fc98b1145221e4c68886907f262c47f4839931a21a2003c1a1110e222c41c883f10d2245405b80070a294e564478212a727228c4c5888e835b023c0d6487f90fe25844545391828e01bc9c7c879271b262c429538b912221ce4c68872a5d30dfc974897d271326444b7538381224e0a991c09326454e1e42188aaa70b08c43604959931e25629c1c33905bd06c604781b0a703091414941b1822a06c245fc355016e22fc9bfc98b10cd25a602780a89097212c4b4537d84fe4cd29bdc08f03614de62b786baa6ef165c3c8537590421d9440b48d98fce0f840ad839107a1213e42788d8a6b74d6c46d5345881e4d129a9d353195921364268986a6e701f40c8537182b60f4a9b7c09f0a914db63e487eaa69b4d3446d536b86fe1fbc9b4c39d26c325fc465c98f119524963e293609093260442488f108852146492885112fa1fba9b3c34508854d962098808a6c71f3c25d85e8a6c30e2c1d6425184a200c2476c85111d94d7e22283bf11da234e4c888d2a6bb083c22248cd919a111442488f0a6b72644464535986fa0e729abc0810a194d5632c8b74a6a7195c646497392e61ea29a8c5a10f2d4d3e3ea8816a69b26444be47f38f821fca9a5c99112494d264c188cc86cb0ddc1b280d4a68f00ac01686e8a68b08b404f81d8a6871eb497f534186720b6a99fc33705b923e6250801311f2262c419533d8e7a148c2a0533b903e1fd299cc091049a0ce416e42fd849a0bf416d5337812615a4243852aa66b1f141f5840b07551fee41487faa667228c4c588bea66315bc10285f90d254cbe412932d881a2022995c4e921554ca64b0887ea64f031c066803084a3093c12887be8bfb1f8c2fe806b0ad21362992c06b0ad2135a991c56b0a554c863c8879b066a4c7e2b980d4a63b044c2e3531b8f661ee42ff531983f61a4a98bc82b0ff54c5635993138aca16aa988c45d261f03e41bc491993162462301c6030f6a17f235cc6b910114c363588808a6171f1413f86fea613158c03584ff08fe1362281c5630a0616aa983c28704ea00c2982c74b0f5e4c0e20a8808a6031ebc97fc40f10114bf619d82dea5f7094c16d52f98fda1bc497bc97f128f263c4a352f58f5e4bce3a58808a5e31ef43da83e505460f4a977c7bd0f6a07f40ff83d0a5db1ddc38852eb822604740eb52e98d921ea2973c5910b4a0352787d2e71dca183478752e78c22185c76752e58f9a1fba971c34f0f0d4b861c1841b08054b7e1298337054d4b7696e86110c2638ba96ece2b0c36393296dd2db1ae2186c6c952db8c22184c6ba52d9869e0bba27bc4bb09ed) (ReplayFast.packedGroup 6 0x2bdc30687ef12fe23744ac94d6a9d31ed440c81ff102a0d043b980d50b3e529c11786c0a9af022c04487270f4a535c54254e788321112a72c41929c7101c54254e186fe1022a6fc08b0112534aa6ec65715ed536e4c0895aa9b30d9c23354d7810e022420454d58aca16a406a54d1811602243a6875f29a12d5604580890e821ce45aa8b5b29a71b2439354d18e4a2d6aa67c435299b15b43bd54cb8fbe2072005c86b00160a52a64c08b0ab2243a9dec08d01de03528e3d345081e035404681d8a30f201c2a0450188fe140426b516ba77a14aa8b2d16503d2461a8b2d16b22ca07c48e3516b83de07ac0f9916aa8ff03eca3f518783da07ac8c3542383f603eca1154c7837e025aa62c6df0e5d530e26094c1a83601c2930c4e709da4982a5fc3350f1652f62b3877a8d0b1a14a5dc5bd0c8d52e60fe8115035152de3a585469123025c4488212a96b046c0d454b3a62e1fec11d54b18882079403754af87ca057aa56c1ef0772051aa55c5bd0ce6191aa54c15f0be2064a0e1c10f03ea070c0d4546788fe17e4a33546b8e7651aaa53c1a9035a047432348af85ce090445754a5814e0762a51c03700e150f6373943ca943208c2d5549f86660de2a4ec7e11029526e33e86baa933122c24487bea92f104c1d5549593060a5243fc3b90202503c43f814688c70f9421e445d88c6117440454938ac61362282c5650a0a16aaa48c7691029523e1c583aaa91b019c10180d4a917116440454898fbe208c33e8818a90f24742c354858e7a1cd2a41c6d90ded520639c878f8ebe1cca1eac03307a91e363c7878d1011518e06c9462a8ff1acc11d547d904a205aa3dc207087951e63a1947790422022a3ac333040e5092a39c74310114c7e103931e913b0904168889d04d151c6086815ea87f080c033943ea8df084c04c889190c22242a36c98f09614c7e1a0931ea8d71b6439a487590ea218aa34c7390e694f0e9e18212a8cf15bc26b5465910a0682a31c03312450f561ea8922a8c30dfc201545f8ac6135aa2ec39b119623bc221545b90a64eda185c30b06122022a26c10928994e564879394a8b3238c3d454578ba604ba9f6c14927da0682a1cd43908795156097945390ee20f2a28c7350db21b9c144544f88fe137aa26c6510341512e9c6940ea893215c03854478ae211fc26c498d81c613d44c65445887a1f7ca1cc341102950ce2b184dea8071f7c40a54018b2e50e2188c73f061d0c36188880706194fee2cc879a915f0c6c45782d0a7f30144077830903a3074405453f38e7a20229f7c4a90e8e4d0c37b4935868210f2494c92912694f3e04b93ada752218a9d5c85700ed4ea642b8922a7371cfc189532ba71e248a4c8d40100e1263e24284830f7d26363bf85530b05262e41187df0cfa205244ec89d11610f5642a886101310f361e687b707a9260e9d684c092f7239c21540078116001a484c085121125e63e693ce906b018c41a497783c64e6a2fec5fd0bfd10b6030842c8aa315449d44975863e4fba0a7c329029d25ce0f1943292df078c9fd496b83c64fca4b0c0852805257619193aa92af13d4995407580ba01d2038c05d00e1067e043819e85270184149409b810a026a168c08905a1068604381a08983018c2604097810a025a28bc08b0a2d12fe03184be8987018c261429780c20a5a0a4c05f0291052e02f814a829b017c0a6414780be051a28ac08b0a290266042809885a702241694953930625ca4a4c98312a5235e4c188d69283260c4a448b7931e22da41dc97b107522764bd889c90eb25ec43a490f93164fe2419c98b106523de4c5890e91eb23dc47a48e391ee238a468c8f711a122f647b88bc927f250449f4929928224a2486c941121925564b5895c929f25ac4aa490b92d6242a4a5c96b129521164c88844927b26444ab493b9322253a475c8eb12792476475891c91fb23ac47e48a1927622822ddc9610b7524e64b08938925f2584497489592c2225241bc98d106d23ee4c688fa9137263444d47a992f21ea249ac9770f51247e4ba87a8908b25bc3d4465d926a19722ddc91f0b75004e422801290832104009483d907a004a41dc83b002520de41b8012906720cc009406f81c20174037540f80c2503a99fc091267d4d060489340a6771f0499d47fb8f821fea17ec09105f94c5e3e093168a0703dc281531581f64c5237cc7c30df10ebe3e283ae87631f141d842a780d20a9a171c09105c50b6e04882da85bb024416e42df81220b7a97dc09125f50b8604882e089b301ac26c415f80ce057a054c08d01511bde3e186f68dff1f0c37f46fb8f861bea37ec7c30df90eb63e283ac87671f141d943ab8f8a0eaa3fac7c10fe91fe63e087f88fef1f043fb41ab811e06aa0d4c08f035106be04781ae89b701ac26d44dd80d6137226bc06b09ad4c962439324a5bf01a496f54438a7a2022a20c823101150fe1a093caa7cf1d1c404406fa7ce01baa1ec6e5006150ee46788bb92d622ea9dbc0e3276d50e6416879aa86f1d2c1875435863e039c2208354a7c320c420692f2a7031d2c2a0492380ba01ba474c6b70b55137e03584de91cb1d7c453c8211035222e9f0888a88db24ec474442d865207ac1ff9381085a229c4bd88e488cb11b44008464922f23ac48b488593162212455c013124622aaa19c101028d50c60a9811ea85f)) (q (ReplayFast.packedGroup 6 0x23c4c949ad904a26ba46bc8251549211e0cb8143011a023c4238a67135a294c55588d7100227fa555c0c3018a0234047843d152f103c11481d894eb2b9c30b8b2691af235c2078a6b845211a2529c08d011e201c4ffc9ff03b1235e46b8a418f8a4d9246bca6b11ae105451c8a751fda202251cc08d011e08ac0ec48d794d628e446b8a9f0c2e1864555923f152d235e3e68383011a0244047841b146648f488183bf0416235446b81d5119623c40908443073a0ba44eb4a399482185c30c8a53147248fe1158ab98b2e1b0a53aca750c2e2a7c20d8a4094eb2aac20d8a5294d7024404791bf247e0ffc9384a338f9a0e0c20d935e935b00940618a67108e065c0af80c5135a201c4008415081e104c21e8a3294cf0234047816b02ca0752519c093011a005c04887d914ce2ae44fc841b247a440c16582eb16c6514490649ad811a023c4d689ff82c2076a4d6c08d011e07620cbc0250186057c046808f032e26b44238a6b02ca05844ff8a930fb220040ec49ff832e26b45358161011a023c0ec8197135a00940618a6b027627fc519837d0242057c53a80c5081e0e7421e88d113124b9430b959c94d7065c4d68a75011a023c0ea822b0cae29f23ecc7d90fed211e046808f02ce05b40ea4197804a030c0af81970c4e211a0cbca6b032e2094061802502be29ac0cb95a52b52567c53e55a98cfa1afaacfd1e11526567cad3c08d011e46fc88581b723d556965358197046e211aad1c75f0f2d5686046808f2295567e30b8a74a3c31f64315882b0fed29ae1fb8a6aa37344ac0df90d6a18706d40db90c2a1db06ec8764a6b8186031421e802502be5224423c65914f9065e01280c302be065c54987f98fb218ac3fc419794d628cc01280c302be031421e8093011e211c0cb89938b7a1a1c32748478366030c012815f018a10f405c94890475065e04691b9108e106c0cb8a7a908f440c0db91e0832f46e40cb89930bb2024c04680830842522453e820f21ca479c0dd863d226a47b40b181670bf2414c8f591e501b2186c23c8555108e12fa8dcc08f233646e4107841b2b3b522453e514ba29646fc0dd910a84ab095412b87beab37018411f88328987156423c87050985566608493a0ab2f022c2ab890eab2b03740739022ab2704f41d9559183fe06a2ac7c0f92b1b07e406a558b81f256260fd80d4ab0f15c426e42f7865e0bdcac2c24d05b5560e0fc954cab0355b477c557f9e5e194c77a557d8ca63cd2abdd2d5246e1c1496055798ca63caaabbc6531d4d55d63298e9eaae74bdc3f6555f80ce557aab8c6c90de555be3dc8716aadb194c799556ba9b61c8aab4c7832acf212c4c25565a9d64b92312c7d90c49558e3298da49b6f1b1c3678db6a983530425f5561922e004aaafc06b0c0555762b88814891717bc24588150e1a1362457c77f0e3e22baaadc70f054d067e0f48109033d18963129542a74f00f49d3555980660262aabc7470ded555606c803328fe06cc04c54578086515aaa9c09106720352aa8c73d0e61553e0718922aa9b0ccc21e554b82364deaaa4c83710a94e8602f93a0aa8f0164018554590462052aa1c8290fe55506370953f8fca1efaa9ec36d081a1d2c0508312aa770c6c12082e705a14e9e176809b274e0d5a1acc77f06b154e60fe811502bd54de2f795198ade13729d1c5692a3105360f193a3029954d61c58413075954ce0ff8339087954c69a488f0aa5f029c0ee552baa5611baa96c3f507591fee31887faaa5751d436155298d8e1bc2a93c6c71089549609d83acaa4709dc1d5552190562022a8fc5bd0c91547608781a8a8e71f04413947285fb0cec17e551b8e722022a8cc48709b12506377894112b5545e3a0879aaa2b23441cd55138f761bf2a88c5232955543e042808916bd543614183b0aa170fb41d9550984fe0ebaa83c15b2a0b1f9c30255038fce0f42a80c82f06e61e4aa7fc0f90d7607ec99054fd905a2022a7dc081032553e641685a30d8553de2058808a9eb0e2c1d754ef8a461932a74c22b0d7953963f3815b07a1538e36c872ea9bb08c423454d18a46191aa05c6dd00612d6e040850e968f20bc1b9846e965f12a42a44b1992fe1fba499c7c327cd24c636e86db006118fe31f882329ba2d1a31fd4dd168e538c597867716322d6ca6e8b4729c62cbc33b863f1266238c04380891262539440d4b19a9ba2d1ca718b2f0cee266c0418b1895ef1ed43234aaf811602243924a8586be502a498c63f12622554a6849cb843e1b0231fd4e929ba2d1c31f89cb0f6a20543b4876b1032266c041859d0d8207e411a80d4939753a4a6e8b470c7e266c0418af729de272c3298b2f0c922a140d194f310352a1620c94ef139653a4a6e8b470c7e266c0418087011219240d18a8529e620543d58aaf080d53ce3b5876901aa087ca78c5a90d8153be32d8af6a9db1dac06a54eba7ba111210fc22f043e03525aac20b0d812abea7488e112aa2d5446e88ef0832203c4048793081e0d142218aaea9d353745a3863f1336020c5ad94e316322cba5afc34f05e12c66291864b29d2191a31fc0870116197c33b867d165e2c642d9863e96b72d7c5ad87b50c8e2cbca71c65315ed2d6e5ad80870116022440c881508321d34392895f11c6538a5afcb5b16be206440a856d29af0d043bd4b5f8f8e1f7c3ea8b1916be) (q (ReplayFast.packedGroup 6 0x194821560980ca417ab03c7410ded58162d79362ac072aec09589b087c71f6c1f19364ac0301ac03292c309d642f2affc749101151761be945cabfb5454a9450bb80d6019485d8705214d4fde9fb8356abf31f54afc55fb8e7a1deaafcc81f0fe557de06680bb0e8616aa91cd2392beb4b0c38292d695eb195c57a55f39626195c57055f1802a00843a3874b051154be20a952eabdf232c1ce55ed868a0b02af5c06b00d21d9438c55e98e920a0ca8983aaa6771f541fe933aabcf293caf2c6571479578e03580690dae1c5aaf0c7d5267524a63e7892926c5577e034806708660f32002c859120a13ac25f800500e120d641a8294a6bf07a40f5935eabbb1ee43de8258abb708fca24c32b0529246e2c094491235576636f8736a9232084a4855d78fc2205a320c64126f51e6624787be8f2b1e543ff8798aba70724a8e46858a361a129f6c1e9021206d49f64b1da9d61fc2547c1cb2a3929863e487cd10462c74a44898b0cfa0d045308e21151e2a2c6ad8df50eee10ec06a859f0d82087c32d8bc09e2b196c6c64e538c461aecaaf92e69bff574c21e4c9d882a07640ee810f26f5298658e898b2912106433e88230f921f2c3e687a10f8e1e7464e951f032a101447088dd12aa23bc5308dff16aa11126ffcb1d0f8e235c2de867d2a3e262ca55856d291207fc1a08e530c0a01ac6ff4e53963a262c2b694890682167ca464c9d8682208c64e86530caa36345828b011de62fdc21d8777043e1b046ffc59f01a932761a088231b4e3cb459b8edb167210ec3bb865b01aa37fc6084b1f8b7a575258ec8230f921f2c3e687c71b362c7458f8f15193a3c1433b8819102a10e421d877701aa3b3c32d8e52abab1e843ce86490c8e0654288840513521c8278bc1950a22192a64ec7cb1939394e6028dff8b3e272a64ec6531d9d2ace8b5854494c724f44644a6194c2366c7298b1d163e3c543ec84330d061a0440b874d0ef21db406a8f170e460b24a9e8c9d059637fa530d489131619f41a08ab30fb210dc6df8a6314c21ddcae9c0d5156b08e42cf86c0956752244c583410e9a2acc73b8ab51ada1ddc3b6843b01aa39ec6eb87210e4614441658c750b3e5746050874b0a89573e2888720ab9b20b42ce86c2ab9725fc4a386eeab931d94ae3c7dd102957163f387bea867142ca19850eab871264ae0c6c90ddd54d61ee95348fb31f8421987d8ab7f07e4aa942fd8db251ac17e872eab7b148c2a355bb8dae1bdaadcc7e70bf5250636489410e4156de3648945127a1c82adac74f0d9e1c82256c4150e96029c18944a5894a12b401855b38fae4d92ad8c6c90de25456a8a894cab5f0234048874905060c52ad6c277076556ae04082c6ab4f18c43fb55a588324dd63ee9374ab43106440b559f945a04ac4e9559d88160eaaa7bc093011e192a9bfc3f70faa4d9641587f4a33b08dc23749bfa33a2a5c4df865b15de195446b8ae6a26f024c048946b011a00a400b9136937f270c4df89b6a26f1cf489b49bf8ca6235c4df523f8e9a206a3c7c7390f1d47863a08808a37320949f3519d8cb22a5c32b89b6a29f0dcc3cd4a97811a023c54b513584fe1be2894c6290bfd430689a9129036e43028a1c97f11964f6a533c74314cd44de2a385450b2e12c2895c6f12223252c46750fd811a023c0ed4847881e02340478846a1cf209440450d7a6924f4a861c97f11964f4a533c093011a16742a249958d921bc246bc093011e19dc3254847846207623fcc2cb0e4510964e9865b1619065e0cb83f7032e030c4238425004a057c4c991e113a6195459e47d9904a20620cbc197084a211c01280c302be031421e87f90fb20ff44e947f98ff2274c32a89931679235620889948fb305ac0b288d4832f065c061802502be109453388d7108e19543ec49ff881a023404889fe94eb1d1418949ad8596102439189a992aa23823ecc9a913a6106c31589af135a1f62533c0250186264c0af47d987f61f6246bcb3d1496235c315841b0fb20fec5524a53877e48fc3f6478f812602443c749ff86ce0c4a4cac27706292356046808f21862652212c197084a23540b9816d02ce211ca7b89fe91ab0094061842502be17dc0b385f10c0e264c0cb81431496235441283831556106440c4425818600940af8993108e065c0a18a6714a6292c4df838311aa109420c8a3314ea2aae3e693649467209411b95a8884b030c012815f1326292c5199489164e29d486b84251555435e046809107fe43f40dd91429467023451990c3046e29d48a781bb2221430e86191370376439a519c08d011e471489590d714ea06fc11b919c91ab065c42389bf14961f341c18143018a030c046843d154a106c51983bf2186101446e88d4932b46e48ce4425811e00940b4816b0186057c049808d0106106421284272b42185c30d89950fbe209440c85f9208e46f486a9129237600d406c80710aaa4dfa555c08d011e2aac89854f783320234047919b21aa06fc8945365877e1fbc91fc84f1311440e3e294f6955746940df90de94cf030c012815f1326211c062816502c22aac21e88252b52440c32a8a66a20726fc53a95a695570094061815f1326211c55589bf291219645934aab804a030c0af88470caa2aaa7f6c5ab0a892aaea448a678ca2270a529c8470caa27fe32989b691af106c46b49938126) (ReplayFast.packedGroup 6 0x4246033806b2326078c0708069234248b2844c0cb019241e6225843c938300cc4e050758d6201ac940905b82ee1afa358c06b20b641a435892c2a0d301acb18505b89d613b496886b125990e9e38c806b00ca0e9c8558065209f42e403284e92169307e0358065210e422c2749088874f12e438c8c1f00ce019435983a7032140c681890aa874f1c6403290b9074e4126035806521560194818c4e521413db603580651eda3da42728f66a05b007c00a8140874f12e48af8719183e1acc270801f002a14b429d8539221a4c341d383f720920ad4b1c81410196008420a81cb05b60194aca80cb019201a403383e5087a40b4967904120de416c818904d20f250a48495049a2be12e460f852d0a7614e4270910d07ee4c342ce86b30196032405d9599151e58e41bc82f9019603241f2843d209e40b6035806900ce019481f906920aa40b48249075212250a60db93e2a09f01a4032805b20e2417c858903520c6413c84a8329285158e60329082ab3301a403295eca853022c2aa9428a59f01a40338065208641c482f90b1209e178418e81e301161554acc527583c6085a8f6c7cd238323049ac510d804600543e184b0983f019485e49c185d2242238cd15f183e12e48af871909ce13c4249806b221a1aac4e0510d80d605fc93a47198972457c38c86ab02fe4a3c03590a389d64a0a846c023002a1d1c25847198e3205fc0bc91ec8e3301ac38c89c182fe4a0238cc4e109d64b3c35a92b501c2008c00a84b10f861d1c29d880902fe15dc8e0962f221912e68af8af526762d4485184b90c0e1c645a287c90fd625fc4658921211a139c3038aeb0bae196c3d389c1073a04ec50b508d8972457c0bf8af50e322d1485184bb162601948468aeb0ca61a1c59247198972457c38c8c1f80ca05fc8474719a67613840358023002a05fc93b87190c6512e657a933b16a20194575861921722bd499d8b5115d61864851899922be138406680bb00d601a402d8023002a13acb1b84b10f861d1cb0b9237208a4b345a285ab0a7655ec25c91210f121e2c019880924da05dc2bb831d2402307c8ea563789ce4aca851caf522be428c2ba933b16a201ac0328aeb0c3258dcb1890a6ac6f01ac875c17f2505428e57a933b16a2457c270806b00ca2bac30c90a302fe18cc0bc90eb210d58d64bf963391964d62b18d2bf09ea4b028afd15f2c39587eaf58b44a2bf2bd427080cd017601a403394c309d6139c276915d22b245448a69141224e457c35589990b5614b429d915721921554af5803301b22d14382961f22c158be0db83d4849309241238844ac5b1fac81dc84512f92bd634a8af52076530a004c90512064ca44358009029140ee34a933b20762bd4032908f02fe2bd4b15c065217158a636b86f8ac4f1ee43d98600ac4b0194160490d921a261ab11c911114958460458976a3430ca4a024af5ac2246840a784e126762bd40bf90452076588a822c4e1019a02ec27690452599588e06680bb00d64af4822d5eb0b552bd6b0891a115ea4112b10c3f10281411699d903b20892bd6b0891a109ce13b457a817f25652bd62769611234205fc57a817724012bd627691a12c2205fc0a792cd0a76448406c852d259215540458069246e4b44033962100b62bd425d8705029a4b54409929eac4305fc8cc5611a342053c27080cd017601a4b0e84e709da45648a091510b5614b429d91572192022c2aa803301b257acb10961122c158868ae8067224e01a48a0961f8f16451c18e961f030a44fab0fc05b03c64e62b0ec06b22a91c66af184b08e2b1c643d98714ac3700cc9cc51a1a29a46840bc961980d6585e94984ed25054686033806503224684b0ac4e12c034cec3195277a4f2139c9415275a4fa139c93b51a1829e1384875928f09c2033405d85ab09ce01a40328023002a49e425895e324420b143c59611252d460629d910ea1d71764035806724fa46048f280e121d646ec084896f2652216449180330072441c29d9274a1d715dc06680bb0b5601ac0348fef00ca21d63c682c48aef0324547414f80d6053c2bb92828afb06fc43a45778aee15f4270933b029e18ccb0050dba1b646840dd90eaa1b706fc0da90daac271b24ae5560189ea428e03592c08afb15dc0a7857d2146176427a806b00ce464c9609155030a00d408091fb265625baaf1c7e32bc542a6291872ea14715dc27a814f208905361dc832902994116035817f258115de99d85772077186c30a8b088aef053c032806b215241142bb857d09c24cec853817f030a40ec82a90a3215b176431950a380ca01ac033903f03c60404034906927420cac19490ad10264242822c06500d6022c04390a32092190c82253ed8e96029c2a4414f8af6053c32b8b00829f13ac2bb857d0aea4cec03480652c02423cb0590712c2617643a193ed10421e448228813209e053c84a53ed89d6019427490b902fe40f4b05960127da0614b0453ed83c618d408093ed0292413c43d86431222583c858561380ca13ac27490b909c218caaf5c7dd2bd558463828af4ac1f11e428a514383d25662822c0c9003e4dea81cc8cb073540de36386eea047450c3f8501fa04240e480f81b7206d4086810902303764112810c1bf036a408243ac09910ea04bab06c065211d530e032903c80230f9caf040038022000ca61560b80ce)))) (q (q (ReplayFast.packedGroup 6 0x2407080351f5a4ea44494fad8d2a41d400480e1019201ac00f821303663eb40d490da9f5b06d40d9806b00ca04840648067003e14ec29891451f5a06ac8038ffb228d401e298806b09e645243d790070d56191a8a4c12100ce01948a3d06903153eb60358fad239241a427991cca28b02ec0d98015015206d40708035019201ac034806700b6007c18083090352472c8d391b1239246ac8b3847527ea040489f8854829f1a7c0a7514188ea44fa889c1bf222544fe0448245106d44ce01d911381b6026285dc7430df1424e303806b00ce2b8430186732676421e575861b1611421601d81bb025d41e60df946ea0eb01ac03290aaa0e70194033818a921b0ff431944fb8fd6243427d506fa6762d421ddc06b00ca42ac85084e32169002600480650776423a834c6b528851776105806500b61774437959501b6409a2eec31d0bb9416e2ad81e70d2a19be475866ea0ab138c8504577aace1e021ddc3bb001215da81ec2eb1211177619190728aef01940bf903c8013177400483bb00d615dc93b504f877225aa824d3c3124521d64c287f08bbb0024035927707760024273817f22a1130e33488eb11050e9e033918c801300241dd817f074e21d42ad800909c244341dd865f0196032405d806900b64124261904f03e21794a619159228214e4296853b0b3a1adc8ab90c9227e022c2ee90552266451c23083792a5e529a827c067224d130e43a83a700ce130c2f29126898741241d3887509c2130a481c05b20a91186230948a8987530c2ad80cd017601a4033805b22b24504893852d0a7616ac0f891572192022c23c8903098645843c59055228d240e06c808b00d24504065805b00422404481891110c221ac28b896106461c7417282dd2289412643a806509d640f2421c8430b09307e11f8292941b0b2c970484d909a1fc243ac009077615de0bf961c8013138488683bb074e033405d806b00d2019450685390a5a14ec0049149220e307c2d590490aee21d2824c06b24f6197c8dd864b0c7a2b9432b8b24983f0194035908701b21adc35a91e5101215dcb1791ba801358341d3855b141a138429d852d0776197c06680bb00d2019c02d914d25124614910910f011607c42f280d9183e16ac004905524b90026034922100ce4614296928900b61e2c94b832b0012130a60fc52d0a72443435a88090aee189c3258ae10ca62c3a506d28f141a13acb064a0d80d64a0a4e0c7cb0fdd1776070962e87771c6403385dd077613b48cc83a7138217741dd84ed141a197caaf905b24d928360349236877701ac034922d00d6019c8c989c100d6499418e85dd01c60e9c0f889c12092413c32f955f27220eec1db8c1f0bbe0ff41f88b2126d2283260fc06b22a6401c60f8823101214e457a505b8ab6016c0f885e5132e4156071831d121e4e8442980011245413e32f955f209e01a4033805b20b62a3c9369237233214b429d80e3063a07c496490552241416e32f955f209e01ac034806700b6498c8c8922b15ea038c0f8831d0a5a14ec95c911920ab565c01988531245413e03584ed209e2c4c34e915502ee47ea827c60f0c260ff45a85049ac321776032908f29860e9c32f955f209258ac0bb85dd00d6019c032904ea093019485c83a70cbe530c60f84e12092443429c9440983f200482d49c180ca270481e89c12c3a13b48ae49c1874e270438c806b183e585c400865f2abe138406680bb00d601a403382b502ee1afc2d5878b0e2a4154276923723324b542f28705162d41560358af50a5a01ac0348067258a4844916919323f64aec2af832b2c21307e400865f2abe138406680bb00d6019c032960d02ee1afc2d5878b183e429c827d03f20aa177c34e8b12983f01a403587150cbe557c03380650bba410483790bb0bca2c5a2eec0650bba2c4c34e905e9383138406680bb00d6019c03289c1183e5864843908b1ec613943c690850b5614e435c8190983f01ac60f904f09da13ac946504fa4fe13d493e49c193821c627b6c0650d62413a4e0c3a713821ff427080cd01761e34a504af5a54e13cc96049c189c201ac4e0910d1eda2a3c80384f31ff52a3e27384ed2565270632f84e1101205dc35f95f70e311ac627686b08e3301ac032871912ae270483490a4938313b485a4719ac5641a4358c4eb259912e63a58378874f2bd48af84b90e320e9c83a84eb09da270496684e109ce13b47ff86b100d64acc29c88092126585c06580c9017601a40338459056a48549009237233200dc07081e31246214c42c88ff112a084c54783790f164b5438295da951f0c1c5479121036e47524e0c3a720ea13b4275915f09721c6435889c1251a05dc36149c1a2be12e438c83a720ea13b44e0909301960324035806900ce585c9009237233249b407081e312d60c74a0283b520f24a7a849c6b302ee4a42848c2630742404688886f49383138427384ed1ffe1ac44e090109fff44347ff49c189da139c065806900ce016c01088090a724ac48c5922724c21acc29780e3063a47d495481e30e961cf429e855505ba444c4e09244a02313b427384eb09c24044956908d101141d638c83a700d658c438c806b20ea4b02844c323273941d625c915f0e320e9c83a86b300ce01940c883a709e612e48af871920ea1acc358806b23f64a9c80583e50a72202484890892535) (q (ReplayFast.packedGroup 6 0x1e2c85f806900d61c54032810100d2016c15a90712142418c3828473008608fc4cd88ab2bb502ce2708185019a02ec2d584530d561ad4313874b0165114e06580bb07ee0de2059c0cb019202ec032801f08c220241bc8415060e06a481089b90bca42f2005c3d50f1a06140cf84e700161c64059853b23ed02ce38c83d50f1a061403491d90e32067c004803507aa1e340808453030a016c87880d901660ad48eb44538e32002c1ea878d030a067c004845301b2038c871445389c2061408080cd0176477c9db885310f2114c3c4890321de1df435585aa8f134edc42a8861006a1e2404d4903a76e0c7442d88c706ae43c43c4c2e502024edc4298879295a008417491f32682477238cc00b033e139c00483d50e32038401a932b09c204044b7933b21591c660f180e1006a040434a86ab0f1241e438c845322451e26070853b2656114c95a471981c24caa005c19f001200d41ea878d030a1c643c480e11206002c49184eb09ce01a49128101019a0324429887911ee114c4b792330bb212cc25b85350d2648c431a85148017002c07084eb09ce00d4080805b255e484c491823f10a6215443c853512de4b1c259808b106d002e02d800b09d60ad4934400b83c6038408093b7063a214c42b887911fe25bc25d84b70015240e275911d01c200d42708923037e4562059c08501651e2627591fe816708fc05993f509665522059c23f010a03649fa885310f223fcacd8149096a02cc14a47198d2a139c27581850e3249a495784eb017601a400a923523fe1e240d981bf223a14d405482b5258e0bec909808b0aaa454c927478983c6038401a90488e330fdc07184eb006a061408080691246214c43c923523fe52b44b5929d076a401a337c5c70f7d0f560cf8f6d00120f54839445b837e06d486f43d580120f543598695033e41d4080845b03e2156c2f284530cde220a22dc19f09da4b421eac19f0f1a0f5422d865f0bca557c843445b833e0f54837907509da0024275878d0242019c032933b0316082c354894311ea116c7b6933b09c213b42738fff09d6033405d80692bee16ac4049237208a1e245ae870525a9116e105845b156e1114548841b07ca29921eac19f07aa0194004812100ce41d40c5820b09c2033405d871909da58dc29689990b5613ac3c6806b00d2008c00a9237259215548228b45097655ec3e484b10f161e243f5893324da262422d890311ea2a9c0f7844487ab1c640cf907509da2a3c29d912101b219641ea5075833e3db4004962b033e17843c6907320ea1acc115955f13720ff4590861921261954587508787fa2c8283ad33b210e185430c8b50a0e70484839492990461b0a42fc3e5149d1e36032878d211d051e01d80850202078c88980db10c6217c43e883b121e0a340a3478d833e01ac275878d01b249dc8c0928e8f1b002401a8923033e13ac0048035019601ac034806700b60084429885511ee218493b9221230a4a3c080852d0a764a24887855508f2145c04d913f0e3a0b9416e924088a707c42f28148833f01ac0cf9282838f4f743f8419f833e41d4004806b038e49948a6878d033e002483a845300d6457a229c9290202038c064806b00d2016cb18911b0a5a48b495d831d276e214c42a887910c252b494d84532aaa4b0c0f89596a29b06140cf478d833e41d4035818515e912e61a78448838f12e48a681c68973117c25c46b9a54e13c495f44b9819602ec3a184b8838f117c03584e10196032405d806900ce007c0c296310d72071c11d947f0b3a4c4417c83e5035210f48b2922d2326492443f929a838f10540e346b9819a02ec35c878d0b55071e0d9806b2c62117c06580c9017601a4033802106f21e340e383e505b610f491691932492473c9f1929aa2bf58c429d8af4a29b01ac805419f833e45328abc1ef2341453603591fa833f067c0a7907522ae00240708035229a24a20a7c695029d24360f1806e833f455c0cf9075001201ac93e806700d6463c0f1810101c200d4270871912464124429869510f225bc2ec890ca2b3078c08080e110a6216443c889512de084c2ec86952c01455e00481b322ae007c06481a8a2af06d403591cea2a70c8c4bb514d83c641228a2d37b2283190c2a248518f9621442f450078196032421e4fad83c6038482449c58192007c0e681a8833f067c0f1892980ce01ac8c9419fa0ea0024070803509c2033405d8fad0b56067c4949007138a01ac3c680352236499488993e5276d271609084e100d6019c3e1910d1f4a3fec7c081dd020206fc2be84991389401e06680bb09c216acafb806b0a62402c03588090f1a1e24962832b01c201ac02d92bb24ca5324a2d492980d601a49164401a75a444a0cfc19f20ea0024070803500d6248c42a88612226446a0cfc0cd017613847d685ab2bee41d400480e1006a01ac065806900ce016c00a80210a7614c48a2892310a6215443c888511fe21cc80383090152104c0e682db051249dc57a86f7056a181c36291412312488c8e4925f2542490c080896f063a067c2009597273a04bc2d78928a28300d4035806900ce016c9169193257649240809140a00f038403580cb00b600848a3836b0f160b6c8039149258a532495d514986560c8c925514780d25892803c06b00d2019c8bb92292432481c917808b064e15644bb4fada0ea) (ReplayFast.packedGroup 6 0x1bf2849c1f501a942362578548940b0024502508784f61bfa842c6150c2e3ada841c27b0df1420600489b0a0ff002455d50798af61e1a83bc08103150cde129833705c541d63ea8818a02f185430b86091d353efe0fa823a8d3f0da418b469b8d3e1a6c3538fbe8d3f3ef434f90169237185430b8d048be7039448d448b8be6122a448c0db112141ce10294a8816b036c05a400581ca00121acc0eb06b141be070821290ff07bc43f445f81f2117a3c4c7cb0f111ae62ba86b8a0db040c842506b807a4eea57ac061227d2a3e5478af485fb201c17e50698666563a519c6271465419e41195a8807700eca6350658e864fea2a8c0e90aa125d60738974a0c7153423a40b3840202ca830c4132a49417e01d9112a0bb038caca505b867e556a82cc1fb28fd258606c8960a043209481050578e76538a320c2010c81414620895aea09704eca9a504990425722822c81f269d410e19b92faa06b40cc54048358e0a20d2819c087011253822f7c57306760352280c56f0bde1402817c26305e540ae3fa87f30e261c442b785ef0a020aac37d50278cee1b02812ca130ca62822810c4332bad401e20c95d69fff18a43014f6d8fbe51f27afc019005a12c20e8c0ef03a1117e22f823a96bb536c3f74ab78fca0f4c548c7bb0e2d27de36c873b0df127163c395670fe1266e3de83d292e751c40c9496b85ce50d24abc56d06761cb43bd4835800620d24a1c7df0b7a1a1c2fd49038d0e547a455c8231031218e02a81408f1b4a2494b871f24811e2630685af0bd5116e22d90ed23491ae627586b88d631ac485a895721711ac63589630896700cc2594641823a190238cc23f06520a4a356c2012a3918ae37180308bcf11fca2f4585905e1e5a23ac4750a2915f6129933e896703649e74463a93a10f2230c4112bd1100641383f587ea1fd21eac73d0dca148439743a7806a553a125c24b054d0b76114840f104a11a2146c0530151067e3e486c72b961fb20a7c14f15d61844570414f8c2e1834589414d8d8e051e81d87ec82531c14a24400b819a032c3a195fa8013019c0cf800b0012582c27691988013002c0cf806700ca0024273904280131e34005819f001204a403384eb232a019c0c283a722de019c29d803501c21004867412980ce01940059042824f1ebc3d58604816b00ec83c40b1914a0a4a057c8a50529002e004819f07aa1e340058147015e02d405880950aea138484685448163002c034806520e21e341ea800b030a582427080af07aa053c004819f0f1a002c0a380b50aea42342a286310c4e1a542a7910d0c0e0404032814d0bca02c4093808b010e42bc82586ad138a2022093c0e903c6040402d87190382084a058c19f001204041ea86070f1a002c05780b50a9e053c3138631029a179c25980e903c61a540c2805b01620c74195832305ba220c44b897304260a340098129024e0fc450342dd833e03a434a854f001224742c282dd02421e0c4b288b703820bc44e8952f13ed0b76ab487ea829b03a40f1869500b6265c590814d0291053e0cf80090f1a0f5400580af016a153c0c286070202016c16e85d90c5658240f180e9029e05244cc8b51029b21f40a693a111260c7410b83bb90921fc216ed61507a902d616e8185007604040348065016a41440f180db20f2195c2be40b580ca016c82f803b010a04040f180db016a444a16ec2dd00ca14ec81a42dd80ca42d20a3c3d5015e14b4005878d030a0024080819f00d2019402d853512060b741dd906d20b2078c0df80db226602d6431886110fa11840a480b50966051a1ddc0090076002c1ea878d030a037cb0481e3029e41e216ec00b115502ce32181aa815f002c1ea878d030a0024080819f00d2019402d80b30776250c16e960903c6118c29880af20ce41fc815831d01ce06fc899886108c102be270853103c60404032805b08e6010c99d8789016a02bc2308861222640d23c4c53103c601a4032896b204a409c18e80e70f1125ae034806500b6051c8384463830a250cb0481010d2a1aac23184730086078c032853112d602bc2ad9079206525ae034806500b625ac8328147204d25ae0f1810100d201940739079204a266c819446383c601a4032906720fe427c18e80e70bca156c9d042dd833e0f5400583bb128602cc3c6818500120b74231855500ca417c032908300d201944b5907093731a54319496b81ce078c080806500b60c749cf83b92129118e03290b085bb067c1ea800b0776250c059878d030a002408080cb00d2019402d802105ba415c83590992102078c239804301ce0c742308861106e44fc11f907720c20b6c17282ff298e40ba16ec78d0196032416e844b08c517760f180e727410b760cf878d07aa002c1dd89430166061400484e112d60b74afb854685bb250c0c280650d561ad416e81e303e2417216ec9b91012032c0328021296e1cf416e905f00d2019483884790aaa019402d81470bba40cc2f2905a9373200c2a3496b8aaa0404034806512d61aac8348f6f1eb63d7c7b0899b83e21794073831d274125ae27080cd017657dc2d580651ee251da4a1c9030116019429890b092070214455c0652069223e35a880888c321ec23088688777002c1dd4789820242b49d047199126223c43e890f08c312dc0a440b380160f543c6819f00120eec0328f710166))) (q (ReplayFast.packedGroup 6 0x5556b5e87f0a79f1f34aaa45158ab21452888d3cf0b9e174488856bf8fd65af697b8994ad773c8c3298ee4ad1325344a388f512ca110cb448782ad7332843298c8aad6f21144a28994ad6b028c0ee56b38cae3baab58c19503ad5abe41d855912261452b56c3ef26c956ce1fc95b2ad57194432b8c88ad5300bc01585c6ad4f1b2439156a5932a22f44a6565b8cae596ab4bc6572d2d594632b9650ad470df4b50c2632b615066a0c8786ad3f0d3c971969dad22110ab4dc6571a21462e32b918aad331a2c28d864aad2f194476a56958d1e132c301522b8ada1e64295458b8b1648aa1f9c3f32bc15a4ea4c84dea2471f2c8915635ac6a3b8ab48c84b11e52136090884cad1f12ec960502b8dae40aab46c8251eda1a4c40d568b8fba205ab44c74d08324112b43c5bf24d15a161f89060ad070fb4830568184fe1beab3fc5bf0f7d59f628884930a811fd61fe87f4acf7129437b5679869e1e0a4b1c93b12c52136249884cac6f0654b1b56778ed2164c3c8567587ca4dc2b39c6d70df559a63f29668ace31d04b14566f8f6e205ab36d2e31b1959ae3a086feacd3133c38b566787ee064aa9fc7c30dae54fab32c2810dfd598e1a78848acc3129c37e556baad61fb2ae4c6530cae367aaa7d54f2b9140ee3e486cf20764db2b2fc7cd0f923622b2ec4a90ded42363a380a32119596e3288e80acb336cc30a8d7e909b21342eb5657acae38fa48dc91b1a0a34e430a8d149237596448d861b19ed596667e86191a15595e30d8e28aca7361430c8d74ac9b195c3298e56ac93146c2a04fed811a024c05c80c71fd9549eb2695272317194468451238d9e1d3ca565017a246281a307d649202e462c30756518ca23b6ab24d6532ca25922b2ac22903ae54e40c656539d8e3b9c3098e82aca3183430c8e90ac9f03ec9b7564daa4e342ab25c65115c95926758860b1e21183e768860f1d1949fe93f865720fd591e2b5856d267d5916367874f0e4533263e687cb1991590e0fc81d6ac8315ec9715261a4c2151ab1fc7ff102d4e2e097938b042551de3e1874128ed58f63f282a30dae1c4ab1dc7170e2615c426b51b18e8e46c2b1bc20b03ad3066b1b8c18ac731d343c156378cae19645fa4c199dc6196c60c5631ac6258d632b86511db158c6abd8ee2a67f207c99f562f869e098ca2e5039a5f225fc3d29038aa2b1e84a8a562b916e25fab12c74d0f2558761b182bcac331edca4856178d9e3d22b0ac2b10e2958463f286e30f7d013e02780f1015158360408508ac13181c3f85601a5ee1faaafdc6dd04de1be2ab8c6cf295944468889570abef19545fa55e98caa34228a7c82f229d576e6c186511b09572e2d98c8697db2fb4328865517dd2fb6769865917d9212642487ecaae755ccae053a1868a4e82917d22f1c79572676e86511dcd56be76a86511dbd56a632d8bd2ab37194c73055978cb62f3aacac5b12b1f16bc78355698cb655a2abdc6530cae3c82ab4c6530cae3022aadc059096155561be962caa9f195c3298f24aa6316649f655278ca6195c692552581de02a2a90c6070a19539e3d587ad0e2152b625d86132959538e12d86f8a98f195c5d154ada95a1fbaa61c93b12f952b64c2894f0e0d52a610594e6a943098ca4ec6c70f924be2a45c37d0fa22112a3fc3750f3551f630b8d32a8b71964773540b8dfe1be4257940aa6cf10649b3544986e6119a888d1110741510e32c8d0aa7d74fac3cd54298fca0f4aa0fc6571cd5501632b8f44a7f7195c60e53f5820217729f4c26324ef49dc97253e38cae2dca5e6c65717994f7632b8e62a79f1fbc4bf8947119655c42ea83a0971b195c5c653c3904e0f9a9ddc5bd276f1f9c0ad85fea75b0dcc2c253a98b3a1b029d0c20b08914e7e2ce86baa73b16743c853918c324b929b0c375283d4d6e3f184cf0bf54d3e2cc879087cf1f6c1f387f4a67f1f5440a532ba5f63252988c7c90fd94bee13192cf86fa0e6a3ccc48d0f314b1e12d96289e13183430b8f08a5871fd41578792a57715b406a52a986fa4aa295cc345061d4ad624786e8a553096c1cd52a18ac215b43cb529d86d61e6a946c7e30e214a063068bfca4ff0024565527786fa4d82936c48d023a4c9c29552698fbe1efa6abd3db073a0df46ab50ed881a43b2930c52b0ac2152292fc3df07993c3630d86131e194976107924b88365592924c81f20e949160048adc952b002454a524380122b5a919c8dd24630654a70522f8ca238fa915c59b01a948a62ba89c4a44f16fc0185225a7d21fba911c15b1ffd4866105952ea42724f44b15207843603528fbc48f0a5547d641195c6a3e72a143cb51dd8aea1e028ebc8251029051e36787c9028d472e2b6833b2395473e3ee871aa00f1d3480351cb85c600bc2954b5d8f922d74ada51c98c2e186475651bb8c2e186475751b1895256ea8d5c1150355469e9b087f0a32b165c35d519192fe1fb28c6c95912ca1e021fdc22107f611a28c5c6110c3639fa0e3c1c7089146062e087bea2cf54c42245161a7ba1fb28afc6531e3945662ce916aa2a720b4360514d8f5620224a1c4cf128525ce4b98190a27f008406582e2a2671f04a9051238cae285a889d4e126b64f4a886c6cf28b143be25d8706a1db0d9c18b50e38f9e549a85ec4a90df942be2558548a15b23441ce509fac6a4b9284cc4af050a) (q (ReplayFast.packedGroup 6 0x3712bedc59f2ac55f661fe8dc4adeb0fdc3fdd7b70ff6189c83347fb8ff6558cb7a86ab2fb25edc52f8a5d2fba5f6abecd7b71046297c52e97d92fbb10dc21a96e0afb31194be2d4bf10355bd6bdb88230ff6558c52f8a5d2dea5f1423286bf06c25f62b7ad7b710465bd2bedc7dd1046205c45584650ef25f663419424af8b10dcbdc80f712e51fee3fd8dc52ac635ac97997c50b4635ec94997d1af6e184cbe857d7a8ea1e4abeac7412d824dd2be9c6f72bf61292be2c7fb1b8a35ac97997b72f8a259c4c087ed0f965f468338d98af8b1fec6e28d6b25e6558c2ba8dc325c6315cbdd97b710461afc83386831b3225cc0408d7b0c265f12bddd7b710461054bdd86bea5e7558c2ba88230c0e1aac3138d8b1b321f2c3f5897f130a232c425859d1b864bcc9718c570e965f4444784151ab22ea409593daafa31eac40a97cf8e9a1e02979cdc319a21f149718c5708224bcabe6c41110115f2e0af838f0759558e6c597b71046558c36057c38d061b02bdfc0fb27955ede41197c32f7e5edcbe4c8ab2f8f07e4a1c57c59fe64bcabe1c6771b4a19541158ba8af8308e4bdc57b7af82370cbdb8d8b2f86229cab1c6772ac55f0e52f8a5d0ed21dac10f865b17515eeebdd8ba8af831f546e297bf1ad61f1c3d5820b10461fb44bf8989119623d425c8c570e96202420a84111752356466893db0256362aa75d4eb0fd95ede20c87d51b8a5efc6b587dd1b7a1f7c10597b729d64db2223c34f088d5eee33b97baaf7f08c45d4865b1b1553b63b494ecaf7b146c32357bb8caa3692ac5c3352b155ee621b843501a95ede6c5860d1b3144d636b9134a39302040ad8629031d3b8e8e48e890c363b8abdac05300ae07528d6c73120861c6a8d0d04d238a46b48d09168af6702340498546af63023c049864caf5f2a3c85c415d82ba589abd6c8010f355eae3f282a302ba0f4a1ebc3d105560f5abadd74f2eb55ea60a983d2af4f106c221476786c61d9c3ca57a58e8212bcb3257a38fca0a8cb1d57a1879a0aa437c979f8f761ecc1e846dd8dba09bcbcec29b04b15e6e207823103b95e660bf817d0589595e0ac8190aca7594cb2b57978dba09cc37c579583ea4deabc9c1a50266076abc8c1f903a959fe3f3967ea60f0c5418b835f05c50a1e14393068ff31b3c3fc578f87165502177c2cb05dd5c8eb91860d0c3238aabc6c6732a3d5e2e907910f05d64902531ca630e455e262ba84f6af0f0b9c221578585ce51828c0c7e3230132d632b8cb4af0720040ee577381265dcabc0c4130276089c0ee577f90021e4ab99cc670cae31b2b2cc1a52e6557162de95c4ab735964adc577d865e0cd4398577b865e0b6abbcc2cb08055dde12682e0aeeb07fc9bd5773890200c2baed75d1bbe18646f6575d8c2e5d72bb8c10102915d8619c82e2aca7594c30d9760919b23341cd576f879e05cc1eb530788264c1abb6c1c50392064abb5d1b708824692bb4d37b03ad563eb72958f1db95d9e0d18648aec335bc6ba86171afd4c1e98397552ec15d963f2974f0f7d5d8e1988712aec304dc1d6541fa83e3922bafc47f2ea941ce8398188aebb186c6ec411982321efabadc7e723015d6609b8030aeaf31f430b8c76aeab0e341c78030ae9f0e44ba75753990a32d430a8c948bef5d440c4815926f517b62fb85ed0f7d5d460aa8188ae9f0e4c018529fa4a64a7c1ff91d4ae9b068c10d81d6ae971f9c2e083930f7d5d260ee81db04364dea9b8c7e726e15d1e0538544a217056c1e6508ba11612cc885574582760ecaba1c7bd079d5966a838632acaf59646c74e6bacae38e472486151cd5595eb2b86190c2e38baba0c6191bb547ae938925b088247aab9fc1a30c995cf63298e0aae77044408987beae7304743df573787260f3a903c227240d5cd61bf837d1aa9420e36c873f2105027610f80d5013a3272b99c5c50c915cc638188449a73345432b8d38ae5f1b2413192f90f4256c2b96c56f0a195bdeb7b8544ae57173cab95729ae4e18643068c78ae4f321c3098c76ae4b5c9430c860d1d2d5c9674486131d995c8e71486131c753a3eb9186190c1a3a3ab91cec50c263a02b90c52f10114046808839aae3f54e40eb571d85921444393571b9982098c6a2571984b60af2b8bc6bb0d861a0410f571588fe136ab89c6c90e4116c62d885af1e095c461f58b46ae1f194c688570d8ca632a2b85c6531a595c263e58848ae0f5b2c1d557058b6216bc7254869906e0d3443457038c5e53e2b80c67d20915bfe313822b20cd5bf63298d2eadf705fc0ee50ef8e9e43baa4dc82329355be62cb80810c5e143ab7bc56b22d55bd62c686c2ad6f1b24131837d2d6d1fce414862d0fe55bce9c49528ade3027c55956ef8c5a57e2b76c82329e62052b75c22b2dd3165ca1355cb8b62572ab73c3eb08d15b962d885b31da15b8e2cb850cadc3167c2c680d4adbf1b3c39156dd8c223b22a8ad5150de15b6e3f187bf0c571b84315511184c64442b6cc08105855b5eb088030adab21d437856d38cae3b5a8a7c7430b32453aa24c82f28915b4630886171d895b3e3088617190d5b361a792e30d4a1122b65c26d04fa00c2b64c7e505461b842648716ad8f0fdc5a356758fce59d2b62c7430a915b0e79e86571ddd5a96b5292d8ad8320843b290490f2651d43c84875929621d2b5ec68f1029) (ReplayFast.packedGroup 6 0x276602c9772937b1a1ca5d49978e0a4a0a482ce631203195c72048e7a8461e9e2b185fa8f4707d40d4407380ba01ca2efc1f10bbe5dc225fc55508f212fa12bc2df05b6095c39741158d3a079c83740b3822a02ca239c47309ca174c25047298db21cc2381c3e12bbd1a663af879280b7016c47746978ebe1cc2338d21f077249c2332c0e300e1198e3e5936a8cc3107422145e584b60b0a005c7d5001617943ef814e8bcb002c3ef935f1641002e3ea800b1595178e23e85e08b7301ac0338a431ffe28da299c5330889002e3f085e10016285a148c2910e11002e2f095e50bc2195c3e3800b0fde25fc46592cf04b6262447a806900ca14ccaf684428a67106c538400b8bc2002c23ec657153504a62ae823f0251016e46e82488017002c2f08b41202e1f7c0a780c9019a1a4c02d83bd8cae0a3e32c89b280b71f1c3ee87e10fde25fc4a388250f56103c404805b14b61d2c4ec874714aa098ca94405b8f56103c4128809101a1f1c3ee87ef12fe232c3da805b0c9a0654147874b13ba4fa43a38a7e851f23743d994e10592195c39b874b0e8e279c9f482cb16ad016e20785110c861d0c02d93db024214dc0ed405b851e2a0a005c7c71682178480b87dd0fc21f7c0a787ef12fe2374412805b0f561ed400586470c922bac2888743032a1ca440d841904922a0c517828f95162d74543873f0e7627749f48a7e8017002c20786510cb226f2005c7c70fba1f843f7897d11a6002c20c880f0f8e01ac3288a47165a0df4afa83bc801720943ee87ab1036002c404405b8bc21f7c02d828f2be510a60959358851f179433088250d32195c32c86970cbe1eac3da806b15ca191c32489b315d608a429791f884930dfc202405ba02e2d043ef8249029e1f84521837d0fba2c5c412865f087e1f1c03580670fde2aac4bf898512fa1064465894f11a6206c1e0874d05220a3c02d87032325016e0f98009132e016c3d1847d0ab611ec25f8901120a239c49c84290ce24f6c9e985b9008220da23ec7c70e0d09263f087dd0cbe405c2f08b410f8e184433286610cc61e9c52d8b2d06fa2704555897d11a60f0412485e30a650926194934b001217ac124884508fa52523d3c5e11682184480b87c70f4e1fbc4be88d3269617ac5a2837d07821c0e38193ce968b1f1c30887ef12fa4d2c2f58b4516961f1cb984b4b80d2019c8bc4b458fc20dfc5174729819a032c394877a8f4f178433186610cca2d0432f87a30f4e178c29985e10c221f843e380cd0192291c4e08aab130a10644a7968d0e9a1c1a299c06b00ce019481f806922ee20943ee87ab0f6a0334065805b0c8e192457587430a461dec89f85330a5e14dcaf8917b229246248c790cd22e600e4072903c96831f545654b2589ce4aba589c8dd29c12bae064801f1012103c0d44acb8bc2195c5844ab787ee064250bc657140d27be32b85e18bc22c4c57589ef10bf1f7c03580670b7a217a4f7c6531649217e34386048bc34cec5a8806b00d201943e585e1168a217c50b87150e9a0fc4162834513de2d3c553c783149f559c3f649ef8bc2587a42fc5e1168a217c55b8a4e90bf01a42f08b4500d64cec5a887dd0e2e1b149c29543279d178699d8b512a46293c2f08a1706fa0024565885f1682550c0a38b4b13331b6439d965c90bf4cec5a887cb2a46293c2f08a170fda262447a898510960df442f899900d201949dc825b04c60b0c16089ef07ee0d141b58aa708922d3c424842107721e0c838875512ed178642f933b16a201ac034806507e20b0c12d827f24424a0c5a085e10e065b52aa1c5af15d5548e1f2933b16a21f2c034806700ca0b141e683450832577c4248aa6a2eb1eec3d983d2a24f0dfc4224ab780d601a403383e5156d217eaa1860722ea4cec5a887cb00ce1fac4be934b15d616bc3c4912710be4612893d60b00122bac99d8b510c0e1fac4be899900ce016c8c283f1030a05fc1248a1722de449c9e780e1006a049423e9522aa93153c2f95543a6762d442ec814f00ce46628bac06900ce45d499d8b510f9617641f283f1149e285c1be83c1109e26240a787eeaa47552403840018bca0002a79c8212bad53061c1841b077952deb53825b05920c3a9c2c06b00ce181cb13814ea6bf17640a78b090c122d428acc74322b14c3612a82e287f720ac1fd435986420d62979c0a7296d472e2099744a2cf102cb88514390624e125f6d56917d942663a59098a0eb1cb48e5506b81ba41aa5d4c73d2b7900ee06d803a9053207c5d447db8e925e5a1f4c7db10520fa4ad3502b904253ca813c1e126bd260e3eb902a82531c144c18128801f078cbb8400589e200e40384001800a13ac994896f001e0004a604dbd810e450a6ccd16727b50db626786290a190d761b6835d01a935ee41190269ad71b8426b4ba98faa20541a0907494bf1f54aa14a5d8822548a3fdd5630b1a1fecbec8ba929123664b7a8d6b25e6558c4118a5f14ba1f2c986865f0cee1a0c6d285b30b2e5b846bd97d10fde25f49a593631b7a5ede3ee8779102d4c36b7a8d6b25e65edc7d7c8230d7d2ea6b7a8d6b25e65edc41186bf2dea35acbef8dc308325f746e292f32fb6558c2ba8a5f14ba19dc34194751b4a554c6ac85971af65f44b4f8c570e9612b4bdd8ba9035a4c340cc8faeafbf1674ab157dd87fa1fea979c63125e6))))) (q (q (q (ReplayFast.packedGroup 6 0x169e111867f0d7d16563e087c51d1a34140958be886c70d8c0dd85a70c0e1eac3fe88e71156205c3418a6729d90d8e0dd85a70c0e1ff440185951a46239c590836306824f52590c607164241a433b868101aa2b8c3298b10a0d3181c3fe939e9a471ebc33e93b68b2b181c0dd8b211a46239c2ca4d23818a10f2590c7fd0446081c35f48e780125fcc56045958b4e1ff44018595263e1e443fe88032fad16560dd85a70c0e1ff440186bf0d76165406a906906821e4a0fbc1f71a4521fea76898a83ef1f04768812b180d06ee0dd81f68f4f1f34a7546158d1e52420fbc7c10c1e169c3038121100a1ebc0fb96c71f8239ac30a90fd2f622fb230ac6152fe61eac3fe88030f5e1e9cc0281591fd61e4c2ff8441263e3fe23d3d7f3300e1e9c06a46158ffa200c1b18feb0f2611048cd41f78ffa200cbfb9809300e07dc1b193d90f2605a419d833f06823e9c7f18fdb10fe3fe20fbd7f72fe61eac3d788e701a906ee2d386070242201427080810b263dc401a807510a6215443c88730c2a4f640fb8b21011e023487e959f1f623e240dd906d0c2e270a590c6070f820354bf7814f164107de0ef81f72ee23e9a9ecc7fd10060d8c3c9833b067e0d047f18fdb058a3fe443f816b1f4d185627080811ee200d403a885b118e181c2c985a70efa04843fe88030326062c7e083e500ce065c30a80d506c63fac3c9897523370d047fc46159f82181c090818b02b20814a91901b0d3a5fa22d3c6072336169c30a519b8ffa16a4bf5461586ea1ff4401861501f61e6a842ceef210a3cf230ac7c10242181c03e860f2336594cbfd8614983b1864c01461582421f143e0891b100a1854773812b2fe2307230ad7fd02421f0440298111cd618549ec8fc1041e2fe2bfec60700fa04843e0860f2336594cc07980b2ff9604611996c6a3370f948cd580f8f861f04c06cea9210a3a12c05c7cd0f8a1f0448d837d06ea01f409088050ffa200cbfd80fb0f2e1d343af8ee30fda55ccb5089850ba6285c63b57fb8f9a1f143e0891b06fa181c40296c7031639ac0a187ed12fa234c1df841b2eb91e9ebf987ab0f5e5fec3d358098f861eb44018091002e00a4046809313261cd42589260b00f1ff4401879127d65fcc3d587af264203542b885fab00b0564a3f97f705760632c01c61b1dbd50469de9410b0030134a1757ff8f8650babfec7c10ba23a329ecc8050ffa200c113837527b20772bfdc0d10ffa200c2b29320aff30f7c1e757f78f561ebc0fd81f70bfd5fbebf997ef01a9599e1149666afeb0d8c3b58792a3930f948e4547f8f561ebc0ac85ff03f6062a2d3c7fd1006169ca3f559f824220143e087c521fa567c58657f38f561ebc033806b0c015fc604f81dca823200ca0845938ffa200c2c987910ae21432a91d5230326062c1f29538a9ff1ff440185a3280253fca7c57ef8f561ff440187af0182132c2c993210bf55fb63fe85a58b4a5fae11a86c2afd31f145fe8d1902563b1abf3c37f2fcb0b2c20457e38e7e1b7c39857e1a44246141dc9272aad71b3c3a7956aafbf1b7c3b68730a573106c970844305924ae2beec2070d255f6e1a28a16ad130d3cb44464f8c9e52e430257d985965a92be8d73b00615eee151978f8eda1b7cbc75797868a0afabc7c7dd0e255d6e412840d08665362356c64d0d5a191aba2c4432b431d34ad0574384c640e2b98c6df099e1db4946571184b64be2b7ac76d20415a3613d87490df1260e40f8983267d587ebad8030ab1715ccac5560b8fbe1a4440c55f58e821e42af9c081058157b66388e750596374a05bc05d01c60c6c05b55e5900e07629c5c10103c64e2aa8ad5c30c3258028cdc15b031d4356a8a919b21a956f6430906aab4f1d1c37f5569821e044c324556787b6523aab1c59d0a81550e048833b2f7d548e40281d6aa2b06fc86a54b786520a5aa4ac51f09214fde3da9742a36b022404391b4906b157441a53c781b201c2437c1e501d221ba8cfc77b0ae6206289ec33b05c513762b184dca25f4b8420d88eca1d30f7c56550e5904a5ee440c4fa98d7603ec35f4f73a1ca3ea40df8f72a1cb06ec0da8f74a1b343640dd81b521d1436686c81bf233d431687290c4a18f431c89881b72279439689d81b7225d435687281b521a9466e0dd919a96b3293c3c34a2d96b227e41318a2c918b22544625385910e06820a4c10902914d7e20781d8a4e3095416d51f983fe529a8e7c43f00dd463e48e8580a31b204c8e7518989fe179a260c4790aaa1302869c3830809418e10081a88ad3022404390d2815f0c8c05744df8ad2121c26f47298e761ca21e0c05f00c20f0257ac78120c65c4a057caf5015d45ee403879aa2ef21f441d85b52ee145ce33b8648a293056c0c85039a07243363ce9514a07340e43f6507181c64fdc038503f8b6e20da81ec05905112d3e1f88b4e8ecf1d9c21e5017aeaa00c409a83ac86db02041b64b578dc2134c38b4b5187ba1f841c5840b14b6209421983d102c211a25a7c74104fe57ec98586f9075e121402b813500612d2e3de87b70bfd2d163e2978e96831cf48994b178dbe1c4a3b0d2a10ec21cba575c5a1278d2b96218846494ab102c52a4acb85460afa545c8d127a52a1e387850a950709849e94a7f8c5e53a252dc3d9124929561ec948e942f1b244a58955296e1bc24eed18d0e41) (q (ReplayFast.packedGroup 6 0x1b5c3ee87169fcf0314061843c9f77031406189bf08792a463db8a909f7320bc8814fb78b3212c27d2c7e51f493eae20694d89f4b0a8c38b87bb079d3e2e049808d0b2e15127c3c74728153e16400880725393e0e2cc8801100e3dfe25485490dfe4ecc8324f75805e00b41ca4f6384ee472a7acc40f28ed34feae09573129a1e848564d23862a0c5c89f940c9773348c5dc86571765348e32c865b1bd9341601685c3176f19348318646931b38fc32c8bc692c35804ae0492da7f62fe247dc6590cae2fc2473c8e70caa194c5d948e7976e196c6f548c18a3619d432348938122024ca354881882209dc18743818d0e500a091c38102460e72439c7fd0d3b189c361469b8c5253ea2cacf710b2a405230fd3e512c118762889712808713ac27880428be70a2c38445df8a3a1cba2e9c7fd10061e6a021c04320151656275900a8997132c300459381ca038c7f34473a8121c4a22fc23f048e0e6a1b1c7cd11824b3a133c7a5073507de075835483770dac8324115a912262ca4d906706825fdcbdf40b384621afa03ad3890ddd010e80080592ffd0036006800f87ee3fd2006c043001a01e400797ff0f8612c42408ff505760604159816f2016403c7f58fc11fb63e9c0458555063a4fd2007c04300f201f400681bb0c0e1ff40598ff50576060415982b902de40047f58fc11fb63f347d384e509de0c74073823f0202003c805901510f6220443e850310c221cc9c388930d2a1afc8359457052a49d47c481b30e0202a403a951881674004021800d0c0e1f0c3e087c50ba639fc7468cf71c523a1481c974304b631dc7fa807580fa01943d5880510061ebc15d818102de3fac1878fc10c0217fc220856f1ff2081caa94043801a010c7b88ff5016604540fb807510b224bc80090150ba61a8430e41f789e613d47fe4115801a3dc47fa80b3022a052e2799000822b04542b1800d1ee23fd405981bb00861f0c40287c110061f1403a8859125e40042e98e8d19ee3a1430e869520725d0c2d5825b18ee03f49fe4115801a3dc47fa80b30086045403a885511f6052a0aac31d0529052e8008473201504563038a8e816706ec02186070f561ebc24980b3022a05ac98a85ff0bce055422f885309da21e47d285df2011045629d8493029613b408a81551f6e3e0442a886120bd0456402853b02420774303818b0a5a1ff43d785630bce519ca3f86bf0c8e16ac8d580d71ee6248c42a885910c2225404c8f75022a3e1a0a5c8050a7604840ee8607031614b43fe87c10f8a1ebc03a859510a6215441f88610296179ca33947f0d7e191c48d91ab0b263dcc30b8bd8829707dc82f814a83ef3e0425f8f82816707dc80a84f508be02cc29a836304cd02ce40180b30a89117e30387ab0f821f143d7816b0c02183c73f8cf9045604ac5ed40b38c0e04843d588050ffa1f043e287af03161b0c0ee891b0c1e16542c985fb0c2e02cc7b98bd883ef181c4738043024220143fe87c110061f14bff801b002e014c02c8545264a4e8c22f818b0d860774a33891b03ee164c27a8fbb1f0a404c0f380b48b273a0c0958bde88bf0f9430387ab0f5e05ac2ff901509ea01d442a885d10c224747e68593055e416c22f8fea8b271eb43d582c12b161c4a22fd06b131a3e2a0aac075124613d427680d9200a3fec29d8f80808700d47b8400d801a010c0aa41f78c0e1a6c0fb8fba86c700d403a8853107e0d8c25f90050d4e15342f94363a0064034353954884cf3edc7ad803500ea214c41f84bf0a6a3ee20fbc69d0d4e404a021c0810242181c0c983e503161ebc7e08043036606d47d881fd2a7246ac13385f90c8e14c429a850e808713840408f71006a01d442c88950c0e04840c5804303ee17e4133c50b0a7614320fbcfc11ee20484303819307ca062ca91953903ee2fac7d8861703c241ba0aac081001a13847b8803500ea21544308fc120be3e220a5cfb7097e3ee2021d01b022a3f02006c08109c2181c09087ab0f5e0d8c2c9947f1a0a0034300815502d617447f78f63006a01d44298855107e21cc25f8ff100863dfc8368fab029602ca021c0ef0a62010c283414b900a076c321974882631f0c3e087c51a7e04ac612404390a6048411d84e1100a010c29a81db0c8606c2021c83f097e3fc2006c5d1125a00d449681210b26133c8e481bb041613843e187c500ea215442c8873113624bc30f965f0fda25fc4c4894711ea010c6878d1319ca04c468695290972003413340438102048430385931a0a17e40c784cf23921384496807510b224bc30f965f06c61fb44c488f512fa234c4bf88cb10aa21cc42988790416010ca3f8fa70202052c22f81ef83de5dc222fc37d0f86201440183bf020204bc0d9935d0476117c1cd890501de096c131831718cd24b60408f7080871f043e18d851dce3b8476f8e3f0c3a1e9c0cf892d125e108c021887910b25dc403a8f589a0b164c30387ab0f5e17fc0b58ff48b271f043e187c50ba238ec7688ec91a0e40e4020859281f303e418b45938f823b44105808109c23dc47fa807507ca05ac4298d811f4e21e43d384232ee10016072800486c71a5404084e11ee200d403a8859125e0d8a0fbc7c10f8a07da1b1c5d10c3906ee30388050ffa200c0dd8b2106c60204a0085a329f2164c9ec86bb0a1a1e44111806b2822562a590c2372d8d) (ReplayFast.packedGroup 6 0x1a0421c80d5046a01f41f28bcb024206240d88ec502565d0c5fd8c971b4b10540eb4bcb8f9a1f2c43f898b1b220f943e38823102a1a0c5888b0f0d02205c21c80d500fa10cc72587c91e020a8c20c87a1073a232c47793c908852cb62678b2785461c522d3c8010b4d2a961c583dd26e10ffe939924107fe470a53dc36b0e8a501a4b6c4112a1921fe3a6958910fe1de43bb8765241225b47908aa51d3a2c9c59687ff1002209472b8a7b130a1fc430c8ed2964f2c9c3e68d9f0bc21e843ce843b0866035472b8da5068a0d3c650958d1e3a02845998d252b62096c18682c90e4625545e54da58f9a367c2198e5708325a743c14b2dab1221fc3b2920912da3c843e68d9f0e9a1e745968da50f0625944ac87231c020b2c6508dff8e965f326d2c7c7166632846fc834f1cad2cce20882772acd2cb643f87792b121d94904896d164e17843bb87cb1dfa582c06a8f210e9a1e846928b2d1cae36943c087830aea0d141a78ca10142563478e8b330e960c3483a85449b4b1e844258bca965b34943e58efd2c161e846d28bca954b21fc3b292092b1225b47908b270f9a367c3e58efd0bc21ddc3bc874d0f421f1c552881310161a4406a8b2d1cae36946fc8bcb1a4937e6205838b14aa0f649eb84669b4b2c9c2f080d50f3a255439182c91c020b2ca9e8ca0965b2cb46d2884b0f060d3c3a58ca09b4b1f346cf87a1179634948258bec97972614467839d0fe217447694b3384b656c2596cbed0b365bc2552c7cb2b1221fc3b2920912da3bf426787cd2446367a53dc84b0f060d141a78ca1142e563478e4a4b84b65b52523c433291125b641187770ef21f2c3e6896d166a2ccc7818da50cfa522421d80d50c4e3ea24b6c8230eee1de43e6896d14f619f4a448aa51496291c6b184371bfd2a96a44867d10461f6421d8aa5154638f459689cb1663196c5e54b2d95462a94b704a7b92da208c3bb87790f961f346c88b0f1622392c21987d90d06035453d823908ca11a407e80f11567201c5594a7b8f961f341ef8d9092db1de43e5896d14f652246fc4a7b8f9637e44098419104629ec35d8b2d0d81111e1a784472d221e0a53dc7cd0e9a15d43c089671302354c53b8a7b08765efcb04496d8ef21d343e587cd0f8e2cc42ba878112ce25b44c088f525765744a549609ac12419aae8cd91161e2c4421d96e0a57722aca448683161e2c44b704b3190461ddc3bc874d0f962cc433e8683161e2c4406a92bb0c0e5faa95dc7cb0f3a1fc44bf89590e421c8c28882cb2ba2325a598c8230f8e22ac35d86c108322cb63038e5290ff56243e587c90f9a2cc46d18f1f1e02208c33e94890fb23b5c20c83411cb621fc3bd8567165a3a8430c86c11ca7082c58e4b2da91210ec33e88231ca521fe3e487cd1b461f2c780867d1046522421d8ed7165a2cc443f85a92575605674098138cb62f72ac4c7cb0f921f343b687750ee62cc46d18f1f165a3c0433e882329123b5c21d80d50b3e4aee32d86c1045e3032904ca611e4544060498069067e4aea87fc0930ad6562287ad209220243d417390feb0231ffc4038466b01f165c2a4580b881e0772c04c7b50f7a0f42a6ec831081e5372853c4eb09e2429ac03c6850b7a0cd43bd868729a104de208838f026e5432a1dd43b07355f363e297ccb00b1d2437e58038e9a1ca2bffd1b10c1d54c62499530ae3f5c7c0c457fda58e0e6abfdc5232909516e496865b28b55fde3ff97f18a82151cbf7c0f301515d1e3a59746ab1b1d2413d9628a4770d04ac6520b881e11aa904d20924760bac905520985da0ba4904579183fe5e42bf4c3350f160de2bebc40b14b500060708000aa931474aa457038c22185c71d56c788fe135ab2dd3e10b5558061f28464abb31b6437e53cb81fa4f2aacfc80d0f7d552639e94c4aa8f20543d9872ea7970cd49e5552381c201c2a81c78b0b5553e6101815ea9d70cfc2b8877aa9b3526426c54af8792057c08b8118a71b019407a80d4852f4e3414b547f931e551a956c15707a142ce173895ca13b208406a94ed292215943cb44eba166427427592aca167138c27390b2a8cf1d141b58880a1ab4c44a619466a1834354860546984960b1aa33c6c70e1550460708210a81b5d3ca81540b8b7a53429fec8212c154fee4e78aff0256289244fc681292121de43b889ea7eb407480587051fb54f9602b8140a7b3431418a49b98bb226e29cdc0532ffd4e2624084b0962f1f5c3ae8b16a70f088c35f535d999a31441318daa96d731dc32d8b6aa69f596c741534d8ca64c0eb2d8e9ca0ab13ac82a529d8e9a15d4afa50698e821b5c3b287dd20d21c4293ac22b2e0541b606280b9058641b416251ab832652bc0c54b15827643f2577c093012251a2571cae30c1a185c58a4ae395c61844577519b859644d61a7912ea18f1d1c89a49c3a5ca4d3497048d5811a024446a445b88b6431a4dbc9b70cb619645338aee936f26dc32b8a671385431600b8027218944fe3a3944093932cac32a89c8a1b70234048939aa18b0dac14450ad904241be3a1934ea0db09dc1bc506b8caa26ea834c82d018e00a43b2898b0f22168c26b50638e964c0a82fc09301225762809c2cb225d29d6046809114e940362d9948aa0131d1c7f684a92f652a4e1658a92a00b1eec37d5003a1b643127fec7470df13fc63a396289fdf))) (q (ReplayFast.packedGroup 6 0x16f42fe4bcd86fe56c24c6c98d0cb62f32386c7bb072659ea247c5230a89122e3f385bd100a2004343838112062064aff8439087659dc323856d2972123c39581a92a0a00ac245870d0dd23e0c3bd56c1ad8237d2b4dd69b09355b065e0812b19c117f62fe8646ad6319cc8b0569b977e04ac6f956778b7a1a1c48187df297217fab08c1ff28710ca61948325242d17f62de951f297217f2b07c31b113957fe2de868712061f7c40c92692bd707fca5a555d8d1e557208bc11729f109563dd87b70f7a095419b913d0e2506be08d81aeaac703ecc2352238fc6488a5e5c27f17954dce1fb9372822b5fcc08a4d058a3e3412a08c1e3282102de04480b68ec31ce43b04b2f8e8e2cba951d2a326e954ae2aa960ea7331eb49cc550381fa540a059c831016528963a58a24961f1a545874d2590423492a75c70f29d552a607e97e89ec70fc47b154918e86558aa41c3df2eb54f1e01993c6a8d318bcbf64b578fc62d5a34bc7390d2d4e9e411975e8c2b1ceca4145698fbe18520fec0850ad106c60fe81b0a60f1d14983539f8f9652b20a6c7c902994a9606e93a6a54757acb60526d904259da853c3912c212ad64188ab4a14b1914936509b89865dc22f3d3250bce151284bd4690589094602a8250829307a40a4499b8f6a266a275d09709d613b427484e52135425e853909709e613bc8525097a54613d484b50a7a14e4a929ccc7b30f764aea8f0c7470b2e46562548540a2c320b49cf5087a09254f49ba4d4986961d5c3c14d478e9a58f26a0c3450aea1e1a69ac3df1a572094c104d1f8f864782688c24d22793406345949099e322ec17a450f8a1e513c2864a6b881e29aa152c2a504b1126e24d969b1a69334625d92c4972720c4207952b29b9297e14f82a30ef5126e695849a949f0484b58449b9046126a512c4a9210d288e151925e944318bc8ca4a1f8c62297a2f4c22b0d8115de3e195fe8937288424d86311a91126e24d85750d8208ac5c9449b9442126c66887e1102a1d34c208d470c0e15dc3f8449b9442126c3a687cd3082351c30385770fd513f620d90d3036a559224dc7cd3082351c5108607143e288c4c595c71a3e35049b6898512fa242c425934b0c5e340468884bb09ee16bc27e85e90f12126c0f887810f0e0c843aa80e32731288635f8a21046e33c2510c6bb0aea610452786bb0d7e3ea45108a25308e458499f8d48a2c328945108fa90d7e1aecc2388150f8e4584a5458478ace48eaa54d4a90d7d293e6a392491032206c6a487c70e9a293ac22c20b068a4892c20d8411a56288451288a7a75216743a1882d044608d4a768815114e1e5c3f0954cb08361045c95843832a5e32c20cd2b04624ea2c1fd4c112ba4b825c9cb930cb634429d4c82d27515c3e21c95d69a5719dcb878d2ab07b03c4b7b52bd81425bda853d0a7257960ee33b933eb07312c40298544b06f098cafe58358e8e147c2538546ac37021402e80d92c35540e2b39502b067148c3ff87350e661ee44058646b063529c325582fb05e035434690e4b05f1a2c3b991d6b05b1a24bb3582b822e0e52c14d13d0619609e2549606b04b20c4881579780ae12c2145c44305165e5a1cfc37f073d608e19e82a6ad5b102c1f783ab0f6e5ab2057c245015d1fde1d587b70fed37e62198df8b043599440c5639909658e2c0fc65916d91a6e09d869ab03b106440e53bb8d0e4eeac0dc2332fe9576639d95d8b0330e0c4b8540b8d0e502a527ca4f0f01099e13189471196099c3785817aff61ee4a77520dad4e435c4ad52058c2227028b8c365105e482a1dcd205241a0ee48b857f586e211ba70acdf70cae3852bf1cefb0cae3d1abe9c1e304251ea636387cf0f5140461bf9010af7f5ee49fe94ecaebf1f7434096f18eee2052b6bc4a92b4d5a463e493b8accb209423484672b16205ab04c06b2ebd57460d481af0402191aac4d49909ad54f619e947aaa1b00ac0178f870961542e02b946ca9fb014ca364a6b87c229aaa72c75f204152063ee8818a87350e440c542b8172030c11d522785965912089c113244d4dce1199372a7c30f9414f842f221519ee33d86bd0ac6180a9ebc7231352100a9e4c38b168a5b5a9bec931050660120d5c10f03554aeea4c84daa44718a4a1552098fbe208440b50a98e6a14d418a50758cf25d9a802c73d21513c863d593e09e0300bc16d82e106760f5277ec52329013b4e1f891ca9caf1d0ca7e4d258ebe205a650c8212fe9325ebe995fb12621294b324c0988225d541d84bcba00a4df2596c40b2a15296e2058a5500aa296a1eec38b07ba04f41d7487f87160f74a724405880a1f245878f1f0f9a367c3e58efd05460f948854405961e101465087c91e3e21fc3e68d9f2c7a3c743e58efd05465d0c5528d24880b2c3c3e48f1f10fe1f346cf963d1e3a1f2c77e8b2d1d3a380420c87a11796100c16497e31e42101447789472b863b4a202cb0f10fe1f346cf90211cae2ccc69287c91e3e58f478e8e012072096c3d084191796100c1648405088a110c1a2830d0372029c6044bcb961e21fc3e68d9f2042395c5998d251c02106446f88dd269223bc9ed844502420704105952f18112c3e3e5887f13162c3c68b87cd1b22412c5fd865b1d892c461b482c0961f21fc4c587cb0f9a36443e38823102e1f24780963d1dfe20543418b11161e) (q (ReplayFast.packedGroup 6 0x49ae12d96d6a4cf1d442bc8780a4b71f7c31e8600a4a310ec9fe5247af7e5ee49045203ad9e32643068c8a80034a54941855b250647bc94791850002423a8eccf39059638328e9c8030ffa1e42849c08f212547463fe86baa38b183c80c51bf8c6646de30792929e8f3d1c8dd8ee4a367475c21e4f1f9e3e194c77051a9a5664b0427192cca34b18cc0c64e55ae4639543058e48a343043c321937aa1bb021404590dc8357023c977916f0355465e26492eca2ff1d14a00517dacfe587a8bdc5b31c7945968b28692a2f3208cbdb516f8f7e2d162e285c3006112362468b44a2d31d2cc0751659046205a2c3c5530efe161a8add20323f61c148ec514b904622ac35f95630d7544c643193e50df9447e3f6897f12b22a9c1738722a1bf1f24ab547718db21dc207fc07d046a03fa861c5a90f2d3c6e7878f471e36182477d50b78cb63bea122c24506460b4284dc73f0dce0b5c398508b882256b2833d04327060f3a08fc5c5023d17be04885eea09b02f406885aaa083430c3f54fa9a6da536cb224f85a56e491c38f92aa9b7b186430b8c7c9663079c0f8916e95cf017c030917893a7019402497d08d13069c344951e939f04cc0ea499b8c26186464349978b7a17fa49cd297132e4882496c6750c95247e40b958b103106bea5a81af01923414baa4915806a0384491491181fa16aa448c7d908660f64b324883905a16743cd854501e20a3234cc8210d310a362a2828d0a8121ae053874b24c10c0620a830128b616747c28301882a0094603880106021f1c3e787d318522eb443593a717f227444e98653182619dc4558815068210ecb7080d5046a1b02435c41512590c0620a945b082a2fe418082f88ee309ecc024301882a220c5f48025180e2fe42d78411172e2f0c1bf8301184a126403a86c71852105436286c9185a1be63b69004860310544e889d30df21b14180886b18590c0684c84151a0a201c18085232ff6151416b82d500625b842e281a729dd1be620a8025180e2fe44418be90b5e10445cb8bc306fe201c48f894f0ee230b436c852305fa1be23b8cc2f21de1dc2443c5751af5220e20a8bf928b6194c60988010cee288243ec25b27a521ee3f08677115521ae36486cf184a1dc6ac68c288e3701f415e46fb85ae0962334c4392f6d0c26ac4871a80b7065402d430186020c2437d8535290918f63ef847f2aba13622d3c0810c524522289cc150caa3c72261c449244a23bc3d095ee88eb1db4a6240b790662264134405b80b61112012c025288610545f64025881a20040128607016e0c9222dc27b06d659ac3c987db13ee545c1d3c53b30510d563e6838326d10c963ef867d10325f1c833430d88361e9a183c08d06190c0e400917a816f0c1c40380b706065eb2183c36b016d0c0e2ce80b7816e056c3f380250c0e2004403867d1032262ca4d906708723ea4aaf93b70c064c6caa18571274a1cd4978877a85f3194c60941ef8fce07ba169c653166107f632a8e3c804b189c012949a83df1804c04833d13350596062974f122903666e586531b990096a218415016e06b43138025237e0f94a218415016e06b4012862705a60c1c86f8303235200f434a840d10020b940f691c501b246940f2889101b6116c0b2817b055e468206cc0250c4e510c20a80b7035a0b4c17c91b3238a0c9418381fd21be03f42ec840d20b205dc0b581812abe474c89891690c064c6c8b2904d03de017c3b880d910fa0d548e842d3a886105405b81ad0c4e009416983e5237d0b4e3139443082a02dc0d68025236e1a542ec840d100207b48e2831f237e0b4cbb5823520b205dc0b581812abe474c301931b22ca44c48b4904d0ee25dc402f80e323a221f404583558aae21aa169c5d905ca0c7c16991a502ee05ac0c0913122d241341d3938f03dd0b4e0f2835483db19f4a2240b78c4e169a012c627100219f435f80b7004a05ac92d88010c4e19f435f802502d605a40b08195060e0b948a5908a804b07b405b88010c4e19f49c3955f1f52065434a94430bb210542088603263645943b882d306b6189c30185632abe1a542ec80d5002e00940a092d122ba4664964863d0aae426a0f6c0b71002189c33e93872abe1afc7d4869528861764206880703da5114301931b276e158c3b895bf0e6a0b4c4c592f1297d0b4e9359267098645fa05bc8010c4e19f49c3955f0d7e3ea434a9443291207b4301931b016e1dc496441ed82b6065ca1f898a816f557c2ec86030ac656fc8be82d3232e07b42ab8669127202dc82042d38bb2557c30185632b7e45f418d88072636144439a9443082a104417281e9029221ec4419329276223ac334847505a602dc85b818125210b4e2ac851325a60b4cab18199139d11d60a4887b110e07a408481a108ea15649699563002e00945738a15028204ac8ad4475829221ec488831b1b7a037488f853b08ea4ac28bed25122fa130e0f6863d0aae130c0a45041a08206048c146698c7a155c33448c584d609e401847719002201c9d28487266e288416a87310ee2524a1aac0e706aa231410b540d848208fc90d49158fce2454a06567b83f2582ab08c6551db957fe5c58653170d510e20a840d28852f5e724865b17ad43563e490d4aa0b237420450d38836434aa21c8010d0e240c3ef8819091658425c6c65b17193e0ea218b868bfb) (ReplayFast.packedGroup 6 0x22ac3a6834123ba272a532c5af21c528debbe80f106f12846c1c933c940f2594b3c49e78a4647e4325472b8cee1ee43d986470e5623a24e8c009287926ce004867711ae452c47449b1846a35ea474c6772a892336004970690bf002413696cb0dca45ba35cd679069e5a7234cc2c93005178639c8698877b1db4ae3436f87ee11921afc5230e7a534432593010b8a06a2147c43305b9033633b8fae81931cfc404406baece50e2034c7dd2902205420c874d08061e9439140678dbe1db439887ff2b8d0196004813f2eb1008e00480a713f60d7c1b7952f03b6424c2c797470a3a146c983802b2f29005641693768013002400a83f92bc20052010c6cf21dd007e363936d12fe251cc0c85cb206d005600f800907ee01a403282c3002a09fc3e180211612195c2f088312be24bfa010c01f13a1005600f8ac100120d9c1fb806900ca0b0c00a8021051200241fb88cd13a1007e0048023003e0fb446692d30779007e00f8ac1001201a4032801500420d9c1fb82890585007e011806b0012019c032801f002a0fdc55b927104520502035c00900d201941f6828e80470334011800907da233453283bc8047002406683ed119a008c31383bc8047181c066885f00120fb4466840b0f8a2b041a280c900d601a40328023003e18cc4f381a906e60b0c13f97971366261442588e915762c0435c878691d301ac032865313622c9435c888f0d5614bc3c3864b166d1c0e1f6840b106208dc23440cd8c0e002406688e9142220c411b86270d8229b44f3812100121c0c33b92b720fe2c644658653140d2846474927e940f28449ed8a7691d30334004862f0c521c0c95b8a3712fe232c1fb85e10012019c03283bd045206240908657140e4f6c53840cd819a23a431783bc91d32b040048aa306e623a2066cac1001201a403280150042103c5678a6d019a0d9c16182892be21f0c44740cd80122b04066837312212b3e0048ac100d2019400a8021104a29b41b382c327de0a22560c00900d201941fb82c4954729b40338065205a0622536c3f70011299600483ed25d9290e39e9824877b0ef42f04a3d905e545a51bc06b00ca54843f74a058e7a440a4d8c65b1361279e004806700ca08dc0c449e39062103c9d749b3a56e1faa4d2c73f0e6108663a18fb8842b1d1c8ca40ab843202ac10a48cd8012019c03282291199217e00483d92bbd16e612d89f68a671d3cb3c447d8ef620521fec52f0c8d062e33b9438829f09fc4fb40cb8cee458205dc41b2f0e4b82004c14f07ca0022005c7c9031500260a78009001602ec1fe8adc8177053c00580cb0176002c0048a370a661d0423e85b90d322b5a2dcc53300ca01a4160825b259e232493b8607001201ac03385b92c4e578cb038ad50d9e522c2d6882124b516e60048ac10c221784416859d2a2d11f60a7800b001228dc23e8345056a16e44778443083629b22dcc00b001228dc05d853321761b141be87cd119625c49ac85cd20fd14ce0048acf06fa1f341b193692e86096cb0189e308a70dac4fd40bb8012002c51b87cd019a02ec01180150b7228141be8453159e12c4ba1936913c60484b0193ed2a5e08ac2d544538b72002c502800915b228dc035806908a63fbc56a44538f9a01a4032836304b60b044fb83452486062e3a78aa681970fc4502400b829e0fc4005853310be0ff412d8b0906c6281a005c0cb0016217c299814f00d2019c03283f107fa0b041a2902d0316181c4d989a51611032e105885f0a66053c1fe8b090f9a11f403487ed131223d422483452be5002e229800b06d6451a005c45310be49d4acc8533029e279c1f8800b08fa032c064843d14e2349489782cb15f5114e0a783fd10be2c24acc885f0a66114c2dc87cd140e1fb423e897f1312232c47a93590892048490c4453829e114c8a34a2f868a27ee20a80a70e960c5a4f7c17f2a5d1e1642585750f09269623e87cd029e019c032801f002a4894105820f0bc218bcb10818a90bf4b444f745e590465a2a2dcc3f1029d14ce29989a50cb628f2299d5e7001214cc0a785b92bce18bc03280670456062c51e813b13f604843e5860d26d628ba2dcc3fd14c914ce2dc8a42851f09fc161414fa5de11f48c18aa30bc2217c1478ae10f96053c03380650a660624090813b140e4dac53845338bc22b84902898911ea082c2f28a07209614cc51e45e58bc22b84902898911ea053c0348065072e112400583450bca28f4b8c927690bf2a8c2f092ef10be592a968c62f25a1460e8c192ef8cae1784551caa325db18bc969d2d1154516e633e85b8a5a301ac03296e2a48b106c22248cd827606222f2c06900ce01941e683d308320dec2f288cca307578458446718ce2460a840c82d15292a8e840924520fe4b4c5515245a1022a8c09095e1248a00240338065140a41fc0c886070cae17843138ac10cc629b2840d07f21024b4483f52d382764202968c22b13dd420632d90809547019c032818893a32c2432d89d09537126403a48e9819a02ec4744a958e8a5f322f1c5af2c5911f623e8a9b0cee178a510c74f0f0111f623e85e11046288454a4a9b9546194c54d52b78f961f3452152b18fa63a6a955d7b91a554a561fb981a964b1ae485a8b25257d49c60328067031d326664c861318f941563978735067649c235cc6b920aa42aa948c4a92aad)))) (q (q (ReplayFast.packedGroup 6 0x196c33b87eb12fe26144258b411576007c56987dd23ea5204a1c874d03f2221c3c04ad387061fac4c488f512fa234c4c2884b12fe237441186770d2a38cc5f18ad30c7e4b84869841b2aca17a4a6082c9032a409c22180e70aea0c748b99817272a0d3c3c093050ea232fa5a0c0090fd6261442588d70cee1f8447488ab08320d0421d96e11af6082c5a08a6d163a2f125a0c00911ae1f84474867711560d0421d96e11af61fac4bf894710462d042498961206e2f8c75c877313952d0699e877b0a365a642a181c5294d2aee46b88230cee35745cd8a6d1af21b1c2e485e912e215d41bf92e3198a1f1455d461d8e9a1872568c6070c1e4eecb294785829a3a143c28a6f1d0a2b4433b8e9f0cb62f84207823122862d0405994410a7a5bea580c0090fba4e9c87247859d0a29bc00484470f0a33fc0a68e8515a219dc411865b17c22c04584c7e1115610e421d96e10bd12c0675b8e311d6a35dc20d87cd06fe4da44bc88490f4e04840ca834f0416369463f47859d0a1e14537c6571d5124b609d952e8f0b1f147188eb51d0a111c4118dff18fe0d3c32d8be108264fcc75982cb225e412c6bb4447888e2c040a68dd9161200243ea8d01103e29bc33b859d1052272c5aa444796023764537814d088e2c2400487d50cee20a49248ab5086e4394b709647125a450ca5344479bca2c046ec814d161200246e487c1103e1f545378677307620a4924874d0832196c5d8906318b60d3c3c2843b088d1e160048dc914de50e4068844313961e144794b019bb205345808d4f1612377e33b82372751353e6ec8b09001229bc33b88a699af1f141c595889603379c6ec8de1029a2c0466b8d4f0fb219dc5844cd79bb21f346ef8cd706fa1fb4ba1897f18b6232c3a584291762029c9dc825b21d93a7e00487ab0f5e19dc4608ab52f7222aa6efcdd907d62c24537867716822d5632d8bb09683002455a914329ba1634bdc4b01801237846f38dd914de05345808cd72e86195c32d903918b6377c5d8825b0e96029c33b8823082a0c5c982836906b62304bb380d4960337246f28de71bb205345808d4f161200243f08a6f0cee208c47488ab1bfe1d341a084190876316c223c4472dc2082c6bd4b019bb21f343f689851312212c47a8b011613195c6ef4b018cee208c6ff8c5b25c612e42ba8b5495d7103ca39414da6760532542c00914ce16743a188210d062a143cb875f257a53b20a6c14d16022bac5a08e811bb23a147468c77269e1d0c4108b0922062f6467b819904c60dfcb4893c12b4a3a1a6fcc7b70f760e346b9cd2526821a5a5a0c19d029a2c049a68b0994ce00244108743081e20243d5859d113e08c48a1868306ca45c4409858495d705343b08aeb16312c060a6874310422c247408dd91d0a3a345a08c771a6a33dc5208b009a6b2af41bf82632d224a8c7434b41829a2c243b08b1997b219547404b0996124d32575c14d033a1d8641090630f560dac4fd84ad049a1d8453ac2e3227a0ce440b476180121054410906306d629d425687ad0f561d0c3af8d250ec20b543cb8aeb10292a564108a94961305345848b19168255d43298ea719f631ec58791111d452cde1468b3701512d063a1882114820672077c59d0e86458436196f701de07441468b37803a4c8a58cc00914ce16743a188210ebe1e5c58c86830d024d8258cc75f10421b0447288150fc2560a584c14d033a16743a18821014e5d1c1b592a12b4645aa580c65517b12bee2078b40829b4cec0a64ac988365172435c73d08e906763299812829b05344358e811d0a3a340ce8cf72e8640e432a8c7704b62f64448c36713f506764128dd91d1a3a146ff8c77033a106432886551d062b245ec419d957a102c0ce8d6f104a22445028e8891230e0c36482cb27ae100c328874d11be3a0c4c588910b6639fa570c009086634d2435c86b2aed2b2620582312dcd254e1c1840327ae237c3a6895313164ac2435c14d2aea2b843298cfb1592195c32d97431d3a2f7463d8f21014e21aa029c05303a12b86004865315920fac32b865b1d3a2f744f194dd06e20d8421b97b92dc21a048a1486b801221aa56ec7e11bf12b6612d8ed2957731248318b9a90d708c464e80bd01a21a0c872414d829a3a046ec8e8b1d0a3a3471486510caa3a0c5ec882315763a244358c77069e0b2cb9796a519ee096c2099567225e35ba435ce891bb23a143a597cd014e105467b837f2b62096c4fd831506b60b8c00d802f096221aa55dc8230e7a290467b903904c6096c63b89fb014e10541a28315059244bc6b78abb1316575c73f84192e112aee3a6876d154e1f247434aa3a30e559a0a6c14d1546194c74f8ea51d4e38b47518abb1ae6195c32d840517ba2b5c8258cfa95af0dfcab985d526d12b56115952e959f1d2c05383149583212cbed8782829b1cf4aba8aa30ca63a947538e2d157635cc0a68ea108ea1474004876d08ea1b7c3f08ac90cae196c74e8bdd1046262c8fa95d7264a1a0c21c809d235905360a685c98b96172481b92f726d9053632b865b1d3a2f744118a4119f60dfc0a64abb88361f3432d87ed17ba25fc4c488dd11ea4b8422182c9068a0d3c2568c7a9547194c6ee4a778012208444f94d523e522461c187cd12a5067600487e11121066e0cd819d107129c633e8a6d80121f7441191f5274e) (q (ReplayFast.packedGroup 6 0x3a143218bd915be377c5374adf81f23a140a6801f088e190c5ec8b0914df196474146439d1a1d0c4108761148231dc69a8cf681f3053400f864301f2377c55e4643801203e400f8743029a2084207930110125ec43d58d010c8626f4923851f0b4208b404f936f2f2e0772321c14d003e208407c8743081e202432187611f72377c223860f0c6629bc32b8ead18fa33f416582631fc25ddc7e540f9829a007c07c8b09157903e60a68447003e20843a1876114822c2458f8a6f15be2d0407c4adf904216f43ef8687137a5d9c82493a315bd2d0630786571d223ab467e8b410b5e1f2c9744b4193823a4258fc7430ebe148c77e900504ae1ecc19c8d249613002433b88d7114d190e004840f10421d7c39c878f2a361eac3d68d011a4a475c39797b90c860ddc11693b526bd2bde3af882111ca20543da87b30fc21924a99869695c32bdc4744adfab7250e2569c0090fc222ac21d96ec95a30fbcaf04abb95763a0a3c2c7d50f092b3612d8994957b196c32b8bde803f4cec00f49798d8e1f3cb7948918a46192a3c2c631136501ae16593d6803f111c0a68785003e3a3403588910cee03e2448ce8d112203e24a9c74b265d224600487d91afe0e0c4128adf156a3a7c5808ebd163e1b1c2c697b921ca596c40d87b5190a1d348b994d1032a26b4760406b9d1a01ac07cc6571d6101ae746806b0cb62fa2035c009104619dc7468adf161238e46bf8383083601ac64288911d821b2416580f927ae16bc3a6898b1d35224633b85230e56534432597fb0f6a54cc45540f98d920b2c4a9406b904619dc83193050f5601aa00fc14d003e3a2c44880f9003e3a2c3c28447029a202c00487d91afa0e0c4128adb156a3a7c5808ebb163e1b1c2c690e52f72596c3da881b190645cca68874d032a26b475f40f9803e3a2c0a680f9112319dc40540f9888e007c745814d0f0a03e4405c6571d5d1726221830d85920d1425640f981f2181c30689b30fbe3a6207cc0091c6e2b6c07c8ad31af903e653092e512fe237486992e1032a0b248b998170b5a3afc3649818803f1e14223814d061a03e42e486870c1e007c55e8e831cfe1f2c3f5897f0cb223744ac8bd9081e202c37c8d6e9017103c4488383104a1f146ff93f318ee3a2416596bf2d4e100c12d93350e9a1064b37401f8cb6195c5668bdf1d22103c2d787cb003e35d437cc7e115c1007e3f5897f003e606475586c50d921be475645c9801220942e486070c1e2b44b3b87df13261a14481881921ca065420c809f2f0225e448d45c98fb220942e48e831ade1f343f5865912fe2f6446e8959081e202c448ccf727d249dc63b825b1121202e3e28dff27e631dc74482cb1f5201a474345c98cae35d43e6801f0fd63aac4bf83bd1d5a1b244b085cb303103e61868785029a111c2e480f90d0e18cc4058e291d0639fc3e58be1157719645ec480b8d0e196c32b8bdf1c5e3a442d787cb0fd625fc4c488dd11ea2aec6ba8b411016412c67e837f15ae25c475686c520092d063438e910f961fac4bf88dd131223d455d8d75209633f41bf91a704c631f41f28ff320c51726735860f15a2240c1c187cd083606549e640f980120c340a684470f0a2d043ff8fed10021ff42e48e291d062d546b7865917b259645f087a10f921f2c7438e7f0b7a502c34295b9214e5d9c26980310146412c67b9023234e098c090825b18ee5e0c07c8d2297c32d546b7904b19ee0dfc81191a704c6048412d8c772a5e61144fd45c9829a111c3c2830d168220043ff8be10cae38bc2e487cb1d22502c7568be319fa408c3f885d52c252f8e5f187f08b93195c1868785088e05343f585c917c633f456b8ead17cb148c23a4be3931223d44c2884b0fc22f8c3c184430e9a60725f1c34f166631f22e4c7eb12fe251c75586c70b9254a44b8825b06fe559c67e4be18cae196c7178d7517be4b944bf898911ba23d455d4b419682181c30785bd0fbe59dc9dd806a96832d047148e8316aa35bc3f08819083219645ec904b19ee0dfc81191a704c62c74090921918ed2d561c192e5083619644bf898513122c745ec88dd109623d4352840308864b8c1648345095a31da5a0cb410f8e1f243e5881510321d3420c86571d563a441de85bd2baa3ab25a0c0090fd6195c32d897f130a26247178bdf11ba212c47a9659157635d43f088150e9a1e043c196790aea0d1463e93ed13f65d1c13589d89577106c970844305920d141a784ad18f90c360048785029a19dc41188d7061a2ad458f858d15764394bdc896512ce1ed43e387df103625644c094d10c8e1d343f585112e265c9258fc2371af52aee0048ab5104615d42c687812f7248fa186c823029a19dc2238abb1c522d0458f860713661afc3f0820b061a35ba5a0c6770f8e1f243e588e911563a1c73f874d08321db42de95d51d112c7e00488d70cee1a5431a87eb12fe262446e88f50cba35bc569c7e111d222ac20c834108765b847298d7a8cbb0e0c869841b1556409c222810903720684442865c9577053422388230cee2aec303860d13661afc3f087df04165c8c1868d709577053422387850cb62aec004882311ae19dc3e387c90f9a1f2c47488ab0e9a10641a08ad308765b845a093a70eda272c5f28b1f17b52d060048be31d2a1a144e54ad3904619dca1c8b9b1ae216f483a4abb9046) (ReplayFast.packedGroup 6 0xb2c4e15627904637fa79dceed0cae3ceab10cd870cb62e92b0fc6531b4157be36d95eeac274c8c40a5607882a15dab01cc7d08c957ceb5596b8abe31a0406a55ef894e555a956c43b2559579e36b9556abc737240ee4f83a4261a047dc4b8d971a3e0a1e2c2c7078a0b023b5c4390ed653ca7a3c7e90c0e4f047a391bb0c363a2a78bc2cb2fce3c5c39255df89525be208fcd4f0062054c099811eabab201c64b52ff90624bfaae7c50909be1502adfc27f2acd56e624995a6ab5b0a041378030ab4b58a4afd82810061568e0bc86baab3311a435f8be30d85562e2c686c0ab07186c7a3445d88ba1b0237fc6790d810e9e3ed86ff13ee0e9aabbc223031155d63e186d92e95132e31484caaad70f84218956582ae0f32ab1cde90c2237b2940d7031c9a183471f4befa5022fba7dfc18d031e01f47df45a18b42163c06a555f8182034411d55539d92194c77f4b8f971e3432aa2c7e108761a0c40c551fa73a1d0ca8f888294f720b453d544f8ca639629bcc5a3105a18bc9ab8b5b26f2513aaa1c43b0d1a2062a90c6512da5547e3a695ceaa371d34a795517a68e5d2aa86c65b1801540632c8bf2a9ff185c76554fd9a66195c68754ed8cae3b2aa6dce650cae390a990c82d26413cde76a865517e12c9e5938f36a9ab16f4c1654c5843a11a2a53c82f30221e4aa3fc2570e6551d6b6e8edea88710e406a543f900e5dfaa1ec743110535ae38a87130ade35aaa12c54129fa1512742ce930c1a3a12700c6530cae3802990c743307a4c829cec82d0e864e72a11c82d264150865c1865b19c945fe1b5917ea83b040c0d054078ac65622588cb111a613b96772865917ed306e32b865b1835500632b8d12a7fb14444de53ef8fb215cc81053e98cb6344a147c3e1051d4f369e58d1280f701ec16153cb8cae34da9e4ce470cae39a2752c2351d494f0633e8fb89847308c32d8eeca77b10bc1b0836ea77308e49dac3df06e21192909c62f10464aac5aa9212a7631b0c35f867916a93ab63f282a307ca4e943e283dd1d594ebe32d865318152e3e32d8b8ea74b0e4cbd44fb990463ee29d0c6531a4d4e3e3298e02829b208c317814d25562d5208fc1a5023d4e1e3bc8ee98eee0352593c6571dd12c4632b8d0c80ff01fc588407b964e5b2415187e500f601fc6a783cf07a610e4a464b27899a1ddc593537d854659a260ac29b04da0b0a1eec27d07b923ee47d8c150cb63b7a9bbc59d13f65d1c9f6805927114d8675786571d153ac62df8eb0957b08e4bfa4abb957a2aea9a8c3f717254d3e32d8e8aa69b4d6424d4a2f84b628ba99bc413256d4cbe3a19500a6431d0ca03436f846e0dba4cbc673132d4c7e5cd865b1add35d66b786571ae94c1e09d83f103194bbe0ca841529494bb63a18a40a5d306e43d352e786ce4b4e418823124154b461f5908aa33b04ac9b44b939062467258cd511093517f6bc68673295617f4a5c84870c0502ce1188847172602ca0cec19d16314ade11581d703620632958c65b1d1917be2f78bd89f5b00dc7d6406b883601aa1bbc37726a14aae3419386a5431d0c9514a858d022a12077c0ef1cad49fe3af8790a4e30b2cb53525b8c76534a923c43320420f847548464a487467c40b523b928a24f4b535219a52a405a909d7eb01a93ee67dc8814a40f1d3447452058aea5f3a8fcc35b06d203528f9c81b03f2118a8eec68f01a9471e1bf96a0923f209422a891ea35b10cc7dd8e2ea32b1a0c3bd881aa3075dd49bd8683115545f63ef868f2de145e620786f8a2e35dd4b05937aa2df4dec9af4d419a824fb28a5d2cf26b2096c09090eea28f262412d812111ea43ba888c2632021440e165874f2c8a484cb3c50ff887245e2435c52310d543bea9793a113f543b60c9818f0436057a872d55509352b3e20a8acea1c75e0ca1c97911031429e10186049eeb3dd4ac4509d857e4e3416143098f721ef418450939aba272a83fc9cb043e507406a502d83fe590a815c0d10ef53a0e29d86c292f316bc4bc4be986e23a0a2f7cbe90c1a2f6a229c25b08a5002600485ee835700240d5501780124aaa7f7c00922dd2d160048b449f7300248a54faf801245f2128c00904a1247e004891e918b0024462416580120592386c0090e193e1e0049562972700245c94f21801260ba695c0091a55229e00488a69dfb00249b04c098012302275bc00926f93ad600490fe9d670024a8641138012044a4e5c009139518ae004862a9d630024b6d4ead80124f22755c00928fd276600489d89d5300249e54ea5801248ea74fc00921393a460049764926300244984e8380125082729c00921c938e600497d49c630024a7f435d80120d72717c0092f71379e00497c0969f00245a74de18012405a6efc00929d9325e0048c969b9300249034da580125dca143c009050d35fe00496ec9af30024baa4d5d80125b826a7c0092e9d0276004809c8b1700242c54d3580125b2a67fc0091f0d129600484a499fb0024aa94cbf80124ef210fc009043d321600491c698ff00248154c7d8012508a62dc009263d2f8e004947497c30024a12436580120d925efc0092641035600480d496ab00249734031801200c25a0c95912a12b7e3a5944095171b94b434a6f89724b8c321c20b110d111e33b94d0829b0024411971681f32a2c4a6401fa676007c223814d01f2))) (q (ReplayFast.packedGroup 6 0x4e9c82583dd274a51b496e83090052023446b85c70f7e498436288072ace096c4e486f1129626143f587cb20d62c3a184c3db05460e2c1e787c51d5a0354184823510264d6e6ae86c0a5bb181c309861913663b165f586551d8906a6264838b0fba0f6c15183cf08764e0c1b687c520960f749d281a928da2fb4682969925b6023404980b90b56150a96dc3dd05463ab469a95dd00614a36264920587160f6c1519370a30734d484e44c98fba132420583eb137e209459692951bc2405c370877709a21c42786c27d00ae0eca64cc6510cb2302a264c4c90fba0db400f8c9910463c3490287fb230619dc4749717115650e43a6857503fe1e048b9864b12ca1ef428888dd12b25a14b898ba4a307460c6c1cd830cb6194c5d04d839b0619545ce52058f9a1fac4c2884b251a23a49029716a51b208c34a928d2307104cb42813b0456075c1c79182a51b1f343f5897f11ba2e94473838306a65d3c8cbc7eb12fe1b244b0971912e10d4e1c187cd0fd6262447a897d11a62614425897f11ba270c925841b21a63b8c1e094c10112110c0dc81e116f20c8c1a9926727293c36411801f0c2618646c087cd2e46266c774cee30fd93266264836d003e32641f887dd0e021fa43198f6d08265a1409d8ed321fa1eec1c7825b21da3b7c03e82ad2e9a5b74774871299334b7496d86130c363c3464c919b1bf53b8e4c488f5130a212c1a797452cf113261f884c9081626fc412917d243113263ee84c92912189c7dd93c089930db41f8801f0e0213247b684132d0a04ec769838f21fa096c0328edf0a3e26f276fd57b2e925724af980950f9a0bccb1587ea89931fa473596531dc6186430d975d08361f346458edf2ae613bcb4f436d86da0e2c3f283db05460f3cb64843301020f749d28c1520da00c21b6d19708261f74040813b07e25a143dd819721fa019426487110eee1de46e4971e832f5a143dd87bd0c52133c1b6869b24464a349ad81970ef231f292dc383141a0b2c204925b1c7955eeaf996352af60b2c7005635ac6a0b2caedcdeb0ca237b2ae4d5c92bb553ae4118324a32f53ac4df83eb08161f744128b2d252a378480b86e1232d51d6a3a8e3aa9d74d5c84454758cb62f229abc62f07e202043ee8823274e51d4955897328721acc9ab94eb24260a84bdb833305895d56625865b16cd5d3e5e9865b1c895c662e5917ba2f638eab8bc8230cee5f246bd4ba5974a595aa75cfbb20da53ac40b4de187e235e46f05475904619f4a449475288942263808f6da98e2fb44c68bb90f9a18d420d83830fda1e9c4bf897d11ba234c97090d321125302347cf6d0d1e38bab84c2312f36043c9af4d8b9b16331c62597e71aa136ae3ee882523ae34ac237877706e246b25ddcdab0cae361a5a1cbbb0cb2383259fc40f07ee08a4b8f48338f9a194c32b8d31167e2d0c79c9277213e1fbc02085cd024a25fc9e788dd0daa1b4c41e8833272e22641348e0d23b25f9ca3081eb03415c1e1159680a92b1b8426484a30b865252a7dc3f129f55c0e3ee8feeadbb1f74b6e56fb87065f926d8cdb10cae36326f0cde10056233290cc8250fbe4862b40c8232dd1575613f968107e20ebc1d581352ba94cde09d9336ade319dcb7856f387d620c4b2356f1a74e208c8fa877913955a063dd838d071e1294b4056ed8c464f02b73c27f2dad591e3ee93a72c8d5b8e0c8810d29f12e9632d8ba518422dd45ff8bcf17761834b164bd5992628346fa4bc1975630ac5bd8bd5141a2f02b70c3f1046e1c0c4b98203156d2cb613e813d16594fa69f48b94a7bf18bc9ef56dd8ef21c4a9efc83127bd5b6e3068bfeada720c411b96e89b271f744d94d85ada6364c6c256d38c2e18446c056cf973a18345cf4de3999a185c6634c179bc6195c32d8c169a33185c3068d18a6a35f1423551b3881a0d9c9a84ee58aca159c8d94c1b98363b92a6bd48929ae262ab65cd370c2e344ab5cceeb0cb630829c2c7cb0f9a366a086c193021a0642844d089077e07a40dc8109270a2292a01c691280536d63e687c91b69364e3068d92ad571f7c06a948d0d2217fab52c6cf1359592e2e2964aa4132084b058ddf24113dfe41087410b323dfab0fd61f1b0d5a76a6a86872871595eb4e8deea8eb18a4b3d96569e133c24a3a569d9b0e3bac6468a0d1c81365e3e48d96ab9f2d6c04086292b9d51f6a3e8d0ea94f36b430b8d8884970dcc16382c504960cfc19e94a6ad2354741d64065ad1609f413680649b5f36bc32b8d8aa15f028c857469b87e21a6ab45c413292e0ecc09f8d7880cb104c0328d79075959a610382030c052e665cc865b1abd531ea6396688dff089437f55ab846a0352a80c3f72b551d9e9ba9049040e168c3b34ee18f721ab26cbc7cb0f9a365a22dc74508b53ae613d89fa9c671f0c41090629bc754047704c819d7232046f1962d1c6557ae6c4865b174d3d2e33b95ea9c37126c6218cf32c5a338265dcf4b1b7232ec70d962d1ce157aeaf588aaad0f09fc7694c6f98de39bc1658dd09aaf04846ab513f8f8644fa0c5d1830346062ab3fcf431cd236c4659962d1c2559dea44867d156a38bab37c25b1fe14aa69548ff0acd71f0c3a392feacd3361432c8b9caccb1954747543f868a1d34a1f54c78cb6531ab2dcb452c97069c32656479a56405c6f397f4ac87184c30c8ec8ac5b) (q (ReplayFast.packedGroup 6 0x398c56a97230fd6372cb1a897f07065412731c22b1c9b18bca7d496d804621c448097230f9a21c456a87eb12fe232c4364901845618bc83b953903ae2004b7448718f9a048409d91c119c9008e94087cd0fd625fc4658901004638fc72685af0e8e373cc0c86cf1cca04dcb438cea826f4b1c9674023826e240432b92810f9a1fac4bf974f130a212c46e88cb1c52008cb438ce4804706cc967935904b6010401196351b965184a708427020604bc32884a5a8ca21c2011c02313f6391c1a29078826f24043e692810fd625fc09b8e3f1c9a16bc8d88e650d9e5d1209bc9010f9a4a043f5897f12b25d3c32b91b12dae096c93b8ce5026e4bb4b3f4137a0a20a0c09b896d0f760e342529804920324043e692810fd625fc71f8e4d1cc616bc3649745b032373a480c7cd25025d5cba28900aeaf2414ba9c7cd0fd625fc4ac88cb253a195c436574f824204ec84f974d8cae3392ba4c7cd2e8b1fac4bf89470991515e24d93fd82424702634c7cd27fa1fb247ec1972ab920f60cb8e428b77339c63496a31c9d12863e687ed12fe232c9ac8363008225f4469837d0782256436494df2ae6097ca29865b12e2048c32a8477107a004c2dd88fd0c261282a29c0410fda25fc4ac86c929be55cc12f8971020e11dca299456a10f1fb44bf89590d9255cc84392f899ab0df466a5207869e5e9a8c7c7dd240d3ea622180e90ea61d4478ac423272921be8c7886e99bf31045068cde9ba319dc5364c6f979e374463783830806102420c8195033239648b986771ad31ed44554d4da7da3694ba34d419a8227ea5d5cf1517551a263a095fb105a167453397a51106508c9ce95ef27d60dd42b6803101aa1a242954c47988e35b46b48fa91a995c7eae480a70e961a1434f94d51a455c763f8897f128e2eecaa289952e33195c9ae56f3804a44fa56fc7c5004a2b7a9a3cdf30cae3842934d34724d15bc632b8e66addb20b42ce967ba91219f434e967b28895b166488ef11be602eca94569f8cb659fab45c25b259e5082b3fcc671c8e390c9138dcaacab15ec51056359b960b2c6334cd5870633527d4c2cb1f514bb641092ecac575224411867d29ae0344a225583a5ca25f43e6837d20d555766478a0d1be14ff64bf91dd92b223746338dcb0596534c9fe925a8c47188c94c80c729ad22d697d878890db390463392fb19c91e2602294df0d921f341be935904be4f3c1e08477020e210441e88b50b7618dc31c971329a6434c19382ce8eb71a448ee42478f8a2b7a0f8c5af0fd625f49a58985129e1b3c25e939f0976051c9b1875b0e161e2412381f10526195c454865310d9448e6b78d811b12448c6c65545998e361ca56d74318950ede2d787cd076d31de36785330e9e31dca568c86a9d71d34856529dad7e1b24843896086630cc415350c788262eba1dbc6cf028e12ec38583b70f1137f67218e47004238a265cc4bb09ee4a743834c9b993628346fe4759a18e32e225ec6cf0eb212f438342918d9e1d6c14854af9b2a5d0c6265449a10e570261acc350a66340a186d0df061a002a9e0cce719de00846795385838212e29abcc390042310a30ec61d0f2d2e9e5d58b9f00422e9a99bc84b129e1d3c010967916dd4b7673880211c9d4b6e46b96f0a5571f7cb76469d90461a721bbc74306ed4a8641192aa982b0f6c60a52998fbe4f02011c41500452a1633b8a84a18720b4861458781d6161a31ec63d2e2909563d882549d67009c759404389c2010a67fd5ef19fd06a63db81a8a2ef1674b6250698fbe557271cd0691c7143764119544878f021c86e4117878e045a085c10b22ed486610194ae9d67006c7594835865620d28c1cdbd2ea53ade8288eb680431f3c0104287850e5a2a863c0bb1c3142564ca90878926096c836cacf2e3a4bca365c4950d961bba5cacb65172a1f747b6c8231dc53d2e93c928309c64a3a6ded7571b7a186c6454bef97de185c3088bea9e8f399c1b6c6571c89065e3e28701032e10445998f630e9651041b64edf8c4e208ca44867d03da080c5a5469f8e96028434f4eada5364254273929885c70c5c18a835b05c52c160ff864a83531ef47a59172832f431c0d487e507b60a8c0cb904b07ba4e943b28713136e18aa4e4c9bf06e6459c1f8840b28921d94824843518fa1e523b3c7650fba412484387671ad506a60cb93751f764a820cbc19716a2065c1c587e507e20a8c1e793a5209606a421c90671d5a29849d389c9003e308c7b6865b0caa2c1476d8d0525b53ab68258c1a93930e2c3f283f105460f4c1e78203274a5b24040906d2305065e0cb840b137e5bcc0cb81a90e02306c09d8ead1392020459f4ead832e06a460d8ed304b608a409d840b137e2cb46f0802d07e21a6c00f8dc31dbe1a1490c4dc38fd2560a0cbc1a9032e4e143f18ead0fd625fc4a388dd19762b3432d8bc1082604ec769822b04b6075c4ca81951b8638948698e7a9d5b1f8c30383f10fba26cc9ab801f266e4b723f1cf0f1d59065e0d4928d1d5a306c09d841321fa1f8c0cb8f46a51b189ca75506b8d9255cc2e588449edb2fdca8a8c2a9d5b59fc32b8acd9c8e363477b8c932c5a37d24e4c40b07e21fa4319836d02765952264cacd1da50db67b6830997da102c4df8b2d1a0a37820d4c36d0f8a007c3ee84c907160a8c1ed83cf087210ec94681a91046) (ReplayFast.packedGroup 6 0x1e2441d8d1b0c1a343241dc7cd2ae6173c30886071a0e184c67b8833170e19542cb8d09104619dc35d48339a0e184c67b97070c23346468386111a151e263e687ed12fe232c25093591e12048428a89010f1210a4b6d47898f9a1fb44bf88cb26b223745f881bd21a637ba28ad6431d090b3e0118833155a0b3c5c787cd0fda25fc36489610a2a196c2e598191701145634a87cd0fda262447a897f11ba2e1c32a865d19b110865c386551af63422167c695059e1f343f6897f11964d641b1837d131223d4210851518461e2432d85cd16ea051c4118ee30fba241a3c4cbf1270a323228ac9b70a2a4ebc33b88a68a2b26dc5f88655114e19dc76a44218f9a1a5416787ed12fe232c9ac8363008225f4469837d07820b94210865b024a17344e393cf0da61b5405b44218d2a1f343f6898911ea25fc46e8bf10caa19746f742cf8f9a1fb44bf88cb26b20d8c020897d11a60df41e0898911ea256446e86c912c2537c41e96a304be560c9e781230caa07043c485b50cba2c7441d84211162244c16796a70a2a534a556caad15aa3434419822b0f9a008c3f6898510962f2461f86531a4e32dc69e853316c932de2ce8d7a9793343450e8bc91a7a0c3469d86531ba2349a5e4d27506d64dda56acaad106608ac01196810f9a1fb44bf8959253a007ca8a8c372c5a3362556c8330f9a008c3f6897f11964d640908901036620f41be822b0d2a262447a898510962ab400f914b15aa194c2e6814719762d94651962d1c052d966bd88d70aea37449718cb695ab1f343f6897d11a60f044c488f5130a212c5788ec9191a3bb40a284b92cf24b8c93380e90ea64e52556c8330f9a008c3f6897f11964d640d9883d06fa08ac4c488f52296299c2ce8743155a194c2e68147254635ec7934aad91ba595a419c833171a20cc01188fb133f1f343f6897f131223d446e883d2b06196432a865d177120ce4cf8b110046267c0d987cd0fda262447a897f11ba232c8a588332cad267e0d9802312db20f43e687ed12fe25644be929d116a0e0cb16906b186d22d666c865719b920f63e696bf12c201143f6897f12b2537c364897d11a62374465837d26b2097c9e79583078222d42da85b728a9108e3e687ed131223d44c2884b16ca267c25c9679069e3ea49714145884605141df41b58836434c0da87a688c33bf43cb4023804620f45e4896d0f9a1fb44bf8959032e2ab4b4f842787e2414456a8a5d08c204f42134ce3817203141bc4aad8f9a1fb44be934b130a253c4d795d5155925b65e4883d12da008c3e687ed12fe232caef8ce30e8e5a2cb144ce38f9a1fb44be934b130a253c4bf88cb155a338c2148dfd1c75338e9e08ce29903299c5a74bc9907a25b4011886d90da220e4db86798e8257bc441939d284615b477e852b044619e49d4486d905a116a41ec83d1c82008cacb483d8d9221b44b680230f9a1fb497c897f1792320441e947504b61f342d7981912e2196c1bd90c707e20eaa41ec7cd0d924be47238c67223e1d3c41e4c818fda25fc4ac8c718d92547a5e8c4df0a0d2f264b6962710d92f16b82917a90db25b4011886c950b2a14453486d8f9a1fb44bf894711962f3c5e4886d18e22f145e88e6319c92f46b9187cd2ae61fb44bf8947132a0114249895929be1b244be88d3130a212c4a7837d04be2f449e783c12a2a1b2c8cb81070b6620ec489861d1c8e37f457ad18f15e931d633b91f48c3b1d2c416836b2922167430e486d8f9a1fb44bf88cb179e2f24ab985d510d92f3e6768bcf08523902638c4e10f9a1fb44bf957317922f442ea8ce497a31f34ab987ed12fe251c4ca804512b2537c364897d11a60df412f83c112e251d483581070b6a23e25e4d63328412d3e5a7827f0f7642ea5e2ce2b1c9e570c71d4ad587e2422a556cbc517922f1c1db8bd092db008c4c648718b3246c425487412b9d20e63a3882d2752167433b86830b774c845ef40238b765a1c0114427894e35e2011c0230b7621c411587cd2bbe5c8c3f5897f12da280c56a874719aa109c46587cd2e0a25c4367865319d25ff472d44279af615d446b86770f9a1fac4c2884b12fe256446e88cb1072109c6e891f519e6375c63a874d1e2d20e62e685af26b2339a213c7cd0fd625f44698cd507822614425897f11ba232c4b881470da61b5473b863f18e232046e995ed19de2d649338a8308064d64092834906a2109c41c4a038e8220b453393a90b3a19dc34196f7013e2f7a4b6c7cd0fd625fc49088cb024204e4099935919ce280c2d789310bae124caab4871ad0e38ec3e6887119ca25b4b9187eb130a49dc4a7825b1fe237f24b6c82d1c7238ec67297231c52390c3f58dcb0d9e2614820890b129e096cadc8cb890e31f3448093fd19c916ee01187cd10e216ec2098a3912da5c8c3f5897f130a251c4a7884b25da007cae18e6c92db008c438896d045639342ddc02310e225b43e689012e461fac4bf8985128e253c42585bb003e570c5568e6d9ce24b7473686531ba239622ddc871004608ac4b689010f9a5c8c3f5897f128e54bc2dd85af12fa4d2c3a193a914ce197c00f95c326c64a8c736496d824204ec4b64e63ab86338a4b6c7cd0fda25fc465896d26b216ec67685af0d9233544b8496d8f9a232c4ac935919da339c306929c90e3008c11587cd10e225b420981d7032a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a543e680230fda262447a8985109625fc46e8acd134231dc32a88232aba19743ee8ee318b90e1e1c28125190202da1c2c24710da049434a87cd00461fb44c488f5130a212c4bf895911ba25f448089c70cb6275c4b094df20d6545424b849f07060e1c1c28bc113562da400984b92cf24b8c48e875101d216024ebc65b0f9a1fb44c488f5130a212c61193af14de2dd24e3c023016e21b41238901024a1a543e687ed131223d44c2884b12fe237456689a10caa197462e853311f926865d9962d16d92406123886d024a1f343f6897f12b223746388ba4848f02dc2088247024921b605b9687024a02dc209822b0276075c976952f00461f343f6897f11ba06548698a39130a212cba48def1976318c32985331c06374470b44219046062a092c0b70f9a008c3f6897f11ba1084092886d177258b4869924b120206e49f1490198ba2db492e8c8a90db1d1c3e687ed131223d44bf88dd08220a0c95c8bb890831f343f6897d269626144a78bb517620edc5de41258f9a1fb44bf88dd12fa21040928bb9070658b4869924b20d621a60dc8b6c908310443a587cd0fda262447a897f11ba23ec5dc96bf1067096c95c4421816e5a1c21047e38dae5c0a25ec7bb071e0e3437e84a7095e00c2210c023016e3d8c3e687ed130a212c4bf88dd25da1f8cba48c9b032e5a144e3837b0a66051c2d78c8c859f56bcb4b915e824b2d0cb169355195902de16780b70842184425e886d024a1e263c486190c26341a3c4ccf90c1a33da092d1b1024a141a25ec8330456183430c968119f1108605b82cf0f9a008c3f6897f11ba232c9ac8421097a577c2e886d3037a434c36acdd90c2637a2369c7e917d6184c2f744bd86c6096c36944218f9a008c3f6897f11964d64090836304b602dc167898911ea06cc210914b0da61a5448085d109791b4e3f496d70c1d12f623d883d2e4d11ee76786131d15108e08180ae884302dc30382cf0fd221c430782918456573205bc2cf0f9a008c3f6847b0d2a210405b886d0842141c2118b950cb61f343f6898911ea26144258d13186e12e414892e288471f343f68985109612f45c7865b1342108a25ecd1318ee343a210c2cf08f6210405b886d2b1a0492148c57504161082092c7cd0fda25f49a58985129e0494aef865b17122e141db8b90824b341c6898d0f0042289467b40b790820b3c3a3847b0d2a008c1b1825b13ae049428382912c52196c3e687ed12fe232c9ac8363016e20f4556429186c6096cb1487cd0fda25fc4659359131223d44c2884b052231dc5f99385191d0a463e687ed12fe232c9ac8363008225f4469837d078226144a78bf71d9e2c0c7798c93024607040a284bd0522051c12e92250b6a21a2283c7470c5e46c425491e10b2e603c26f80470a0d04963e687ed12fe232c9ac836305ca1e24ac680b7824a01043e687ed12fa234c1be83c10dd617349e781470da61b5431f80b6955b1f343f6897d269626144a78c0517ce0edc6134789abbe563437587cd0fda25fc4659359130a253c46e878909fa5b046f88dd9004237a24ebc841059e21b423d484188f60b3c3e680230fda210445095df155a2d945e48e1b0ca6261442588230fba3b8c4eb8dd118752f263e687ed130a212c4a7897f11ba2e3c66f853326ae30d25c7c7cd0fda25f49a58985129e348468183b71a852d96167847b15ab105489f4aad8f861f343f68985129e341c67b8d130042343c41187dd20c6280e7718c36914308ac501484188f60b3c3a386950dd61f3401187ed12fe232c1be836326b2096c5568ad5024a17349e781470da61b54b1487cd0fda25fc465935906c601044be88d306fa0f040d9863f10822284134962d107a388256acaad08f61f343f6897f11964d64090890106c6096c16787470d2a58a43e680230fda25fc465898911ea452c0d9898510962b3463b883d191d2ab623d822b14060b3a43bd5b517211e263c48bb2907b1f343f6897d11a60df41e0898911ea2614425897f116e543c25c9679069e4b8c07487530ea23c54424447b907a2e3441e847b059e1f3401187ed130a0d8c12d88770fc61d1c42596d72c522aec60b8c770cb64cda43bc7cd0fda25fc465935912fa2614425894f183656345128c1715761b3c510948b004215ec2e68ec6907b11ec1678023107a21dc9e6830d2b1a53f241ec1b3059e1d1c23d86eb0f9a008c3f6898911ea25fc46e88cb06c6452c12d87e3107a58a44e3d55d0cae32bcb168e0e907b1f343f6897f11964d644c2884b12fa1b3c299948b0b9a20f223dc2cf08f621c45c695ef0fd218cc3e687ed12fe232c1b1935904b659c485d84db0d8a4b049e78abb182e173425d890712271964763490797d62fcc25d8bd888f70b3c011847b28ee105443bc8b52c5a20ee61b8657187911ee16787cd00461fb44c488f512fe232c3f483632296096cb6b863310420d8c12d96710f9a1fb44bf88cb26b201044be88d306fa0f043a08985129e242c85d95a72bf6328441d86c52732124c17082a72c5a4f3c9609253246e041c23d85cd015e37a465c8dd8907b1e2462e483b84b659c402087410dd642ecafd8ca10d8a4e6417082a7279e4b04929940d020e11ec04480b68f130d8c3e687ed12fe232c9ac804106fa25f446988dd2c5a106c86989c3077e0424120826910ee04ba167c023059e) (q (ReplayFast.packedGroup 6 0x196c1a992e30aea526a2f7c023026e045414180b7052212843e687ed12fe237432d8bc08943189c2f74353933a4a62148c0b705061f3409b87ed131223d414840b780465bfc01183530506045409b968703661f343f6897f11ba02dc250865712c2240c0ca90d319ba20f463040b7a0121d1c3e687ed12fe256446e80b717aa24044de8903034a144428f95b52b4a55721a9c023251a0d4a2f7c7cd0fda17bc3e687ed12fe23745ea4353826e0a0c1a988688bdf1f7c94c88231dc627aa1a9c02306a604ec2098751004604dc3e687ed12fe0454141835311ba12842f7865712c2240c0ca90d31c1a5cacba445ef8f9a1fb44bf895911ba02dc48089bd0a2256d447e44a18f9a1fb44bf88dd17aa195c7098a0d19650d4e0118283026e5bfc3e687ed12fe23742f787cd0fda25fc46e80b71202240c0ca90d318ba37bcb978cd88507008c01283530da60a0c0118353004a04dc89f874b004a1f343f6898911ea25fc46e8b8d10662ee2141c35300460094250813b0505128609b802306a60094250913f0f9a1fb44c488f512fe232c8a588dd1206065486988b4894344fc3e687ed131223d44bf88cb2296549a1a9c023026e19741a987c50e960094a20802509410d4e32e813700464a341a9465d804604dc7b187cd0fda262447a897f1196452c8438b11143a0e1e3139298822b1f3409b87ed131223d40118387022a0944148c2910cba195c496c65b16e519765b68c8b18ba083c92242918f9a1fb44bf88dd141a2ee208ac387004604543e681370fda25fc46e829128ee24b4400865d12c357cc5068e00925b0e1c011811505221f3409b87ed12fe237405b947710021974480d5f30ca228346f54387870e0452419c83306c51326048808d0629045609b8023022a132412888698f9a1fb44bf88dd12fa23ec5dc83830836434c506906b10d21e9a264c92d082604ec0118291026e04543e687ed12fe237426489610cae24024b0c7cd0fda25f44bf8947132a096c1d8837b20d524b60118137022a0a443e687ed12fe237426485ef8cae17bc480ce0d141a32b22f7c1b30f9a5cac4b644c980460a4409b81150f9a1fb44bf895911ba02dc32888210cba37ac644925b1da909463a185ee822b008c128908102290946011813704a200943a184a18f9a1fb44c488f512fe23744a388fb177220cc4ca4353971a23ec250899e84a31f343f6898911ea25fc46582912296421c7b18b10826f008c12883532d0e04da1a9c3530046132448087cd0fda25fc4be88dd18de31a432d906b07062eba480c98d099304dc011813b082613243a8c6270456077418983f1256d132609b87cd0fda25fc4a384c912091b4e8288283027a04d475b84a71bc10a0e141874b07621b4c3dd96608da70a0c82883b118121eec84c4689a96a5a421a9c02306a62b7c09b4353826e3d8c4c64137804604dc128c98d0c4e094432d89af2531094654f9298826f008cb7f835304a2335434487470f9a1fb44bf88cb12b21b4c32b8ceb18da39a46e78137244e3992369c7cd0fda25fc4ac88cb19ca04dcb3f46898f9a1a243f6897d20d62412128c0230ea20944b79898c84a3008c3a896f306a6008c3a887cd0fda25f446989012c9a402405387c3004a535434285bd306a335436987df0d0e240c4969659017e4c34af18251159d24b6053874b004a1a140d285ab1a4642341398d4c9203391c186958d1c851d460118751131a189c3a587cd0fda25fc4658bcf2ae6124cbd992988ea3008cb7f875090db5454ab9801f1083124c8b447518f9a1fb44bf89590d124f74b95929c8d1333941be86888da71a1c3ef85bd0d0a18a4894894302860efc20c94cb300e1dec19d84ac8d131f343f6897d11a60f044bf88cb036633947208e3f26d24b3ca299752876f1b2484a957286a7008c1a983b70da61a244c646d380460edc148947710021974339d64d245d19763ef969c876f0d4c3a18023076e26342f7c6272b9a1674b589161046a2cdcb7b43b786a6008c3e682910fda33544bf897d120a41ac8ee435386a6008c0129476870f208422d435380460454011898d0f9a0a443f6897f120a25644a387e9253a5704a988e6a8523189c14843138c4e52ac339853129d104964db8b4e822b0094065882d024a0452065c7450122023406541158fbe227cb8094890cfa189c08a94451dbe5364b3441258b4659ea065d3d9062502de6458a0d1bd9008e3f48023016e04941a98387076e5a1c28380cb0c32196c2f740cb8da65994303865d019611ea32ec6070f9a1fb44c2884b12fe237463b8d932ab90ede208913e870f04943e683b7070e008c3e68125016e0d4cb1383b70c0e1fb44bf88dd0cba007c36a8a0d133519762cb88232dd21aec10586770f4e106c47343b7804602dc09283530c0e08ac09d841303ae54e498343878c1a196c2e7957317fd0e16115892c86a71fa41a9860f15c657521a9c7cd0fda25fc46e8f092ae60d4c9018a0d0b9e558a1a9c7cd1e121b2497c825b2ae6124c3f6898911ea25fc4ac88dd08221d2c83692b917de196cab1424787e25422092c7cd00461fb44bf88dd024a21b41238385070e141c32e865b1782196c34a87cd0fda208c1a9962d1dc61f7442043538cb61f343f6897d269626144a78b6b16de2da41db83530fba2dda32ec247024a0e144368507070e) (ReplayFast.packedGroup 6 0xd3c6bd8619245102d632986950f9618343f6897f130a262445b88dd12b2212c47a8385084212846278ccb1aa60d3c25c86630596212417881e5016912866bd867711ae15d453692e314423152210c60d0f96208c62c8d5b1afa369c165867703e201a46df4385946a35b46238dd11ac50c4e6af8d811b1a312c3e5834f00162a9c4248d890e9a10642f2430d822a228400941cf94ce2a12009c115251a004a085c1972bd5004e011810b2c42008c08a801302162e643648d83104606a46ff81cf061a0614303817914960eba186c677104626cc6c991610d761f1c2cb9573003e126489141cf8cee208c0668d7b2dd24ea43038575003e1fc44bf8985128e5d5442595c32cd9042e011811500261f14115813b08260774085961f1af614f4a20410b8216004e08a8023002629641c380130046333c08a8d950f961fb44bf89851196212cb0f96210456073c6298a591ace19dc6bd88a70aea4b8c6dc41cf9aae54ba009c023022a004c31396ff1b06264c94c40b7ae862d9a009c1150046004c05b897f128e5704249954509325be400f4137839e02a42cf86c280270454011813700261f2c6c0865b173d004e0118115026e360c009874b2ae6124cbd98823150a26cc33b8d930f6a191c35d85970a6221b489140138fda25fc4ac94df130a212c46589470d924be4ab98045092618d4317931f0d96570c51d8cc7173a097c091861d00263634891891715e904de1159087014e54bc20a87c703b204cc210412f867e205a085c10b0d922b6497c4115822a008c0979687298d04be08a80230fd204bca639653026e46c443894a71b620c34005834f050b312c32b8c5084e72e8c32a8d9e825f008c3f8897f119604bc1398657062509ce66393d31aa104be0118115298e09ccae4863503661fc44bf88dd11961d1c12d812f0cae33346aa973527b61734b1481471b5904be6258d5f198e35446c5826106fe4f6c1658403020604ba139d5c9298e38cc20a80a7201260d41c2828504e65e4c0184385a98e38cc6d881b30fe2262447a8985109627ec6a08345095227143c18d750af215fc3a9857b1aca2944526844908860db60f29394862733349e98d5485a34f4c6a9411585a2008c3f4836d0c0e2eecae48d852ca604542e7819f062504563648023298e3b4c08a971086db008c16894c717761b2456c96d48627250ca5342d180460b441898bbb1bc65514b8c903886270b44011971c825f04bc20f84a485a3008c16894c71776378c6c284152072096cb8f42d18fe225fc4ac8947298e2eec36494492da90a4613f9513048d04de6b286171abd04560cb965e8217065c6cb40b78fda1f2ca578cc880471f3401180b702160a4408a81370fda26144c4884b11ea0c4c1b68c81070a194c32d82d0870b37cc9038ef68627042cb438114826f042c08a80231c8a196cb438bd2822b0a4408580b700461f3424d87ed06fa4da44bf89851312232c42588f5026e04541898353070a10a432982d0870b2fd49c28ef6822b1bac08a87cd0fda2614425822b070a31946f98e250ca64b8c4438e06870b299c41c41378046126c1be87cd26d2042c3f6897f11964b3c12d8747130a242c14881371c8a08ac32985d10baa3974aef96291c6a39d49468d7b2f1239421a9cb7902563242189c02309360df43e680b726d2042c9fd8679052104de011813685a3303c5378c2a8523008c60c82912d0e042a148c0230936042c3758f47268e04563e687ed12fe232c967898911ea237405d82908217008c1a996b9016e008c1a9831302161f3408a87ed131223d44bf88dd06da0b44329865b181e2efc33b841b088a110c105834f27522f021b6cb790cb632421a9c31302161f3408a87ed12fe2374011822b0276104c0eb819521a6386408a87cd0fda25fc46e810b02760c4c115841303ae065486989470046065c7698e1f04b654a2189c0231832042c3e681150fda262447a897f11ba008c09d841306a60c4c70c4353816e008c08a810b082604ec3e687ed131223d44bf88dd05a2195c70883138836434cb1b844485a31f343f6898911ea25fc46e8947032e5b12141ccb10cae3242085c023016e045424d83630f9a1fb44c488f512fe23743ac87cd0fda25fc46e897d11a60df49b4836300820f04ba1825f13ea319420d90d325c2530442483bf204e0c6c168895d11621b1c0859126822b008c73782831c8a56a401187cd022a3914558822b0276104c6ea81dd25da39ec3298e5d062639442d7860d0fd625fc4c2981910961b1c6e88e748507008c7a34115804602dc6399743093502de08a84110f8a1d2ca2080b70046306208ac0b705ca008c3e6849b06fa0a0c375811526d25a6c148c7cd0fda262447a897f11ba0d8c1be93690082106c970960f08850456011849b016e0452141c02309360df405b87cd026e1fb49b4897f11ba0a0c0958df3037a434a141c49b06fa1f343f6897d11a60f044c488f512fe23741b1936900822734610825f177e106c86992e12982111422183bf03c254ec85988b10d8e042ca454137893604561be87cd17a6467472240b780461f3420a80b70fda25fc46588dd022a029c0ed819521a654bc1159346822b048409d934c816f008c3e680b71cce08ac1c294572a5d02de1b680238f9a008c09b87ed130a212c08a8283016e0a4431384a10bde))) (q (ReplayFast.packedGroup 6 0x1e6e6fb865b178517ee9d187950a85059e30281670bf51e5678696088c634b2431892528d7b1d4cbd746899316159ca6b447fa006407c27390d9219211fc0db912c89eb1ce43cd44d1a3023ac4018447fa272139c89d43ef8d7a0fbc27984ef21690fbe85084f5255d09d62a093a31649086610c868907d6086413a84d113c60adc8e54287904a11ba10ccad1043209d43198831022d08661f7821904ea1e541f580b308fe129c804828688ff102c3ca83eb1e1a09d4258801f08fe1ac429c882514811e565e588691062183c41c827510d220c430782190ffe1e5499285630a8e228604f85aa910f04ecb3348839b1e195c6d94869822e09d241cc6bd003d1e56bd7801e8d7b4acc96684f12171045e114813b022d138e717935087974ecc9e8427587960fac20584e307661f14ace87bb04ea1edc4df838d13a6148435e83eb09c61f14ace87bb04ea1edc3de87158e7a415235ec3eb0816138c1d983cb2b3a09d40ba838f0f7a0d9c8d984652b2253bc5f644e3879609dc02382b707d609d42058b9309c62aea32ec0930a423782271c78d04fe1a2420582b707d62e4c307863300fa012c39e84eb09c612c4240854489c74b34959854309c64c9496044eb8b56031c2b383d51bc10fa639e83d50dca100439a43cb87960fac1638b2d079629544df93351af20e341c787bb07d609d41b383612ef619741f482c32d5a0a9c00f86bd2dc21e5427593250e1e1cda32ed5d91b4a51aa1f4cda529090f2e13683eb08160f2c5c983e909a318cc38a43e990560f8cad98838879709fc596827508160fa444183cb046e088430789bf1bc21e5400f83710d621344b8a865c8797220c1f483cb10621c521e5c27514860fac4418193074a1f1413f8ab7081611a4b7183cb2a1609b4596810d10d20fa430797af1575220e1f482750d7b290c31943e987d22aec13a83e908162cb44df8de10f2a0facad986bd2e2a19e23cad50307a9100619d82da87db1cc4399809313a108e611c8dde84eb09d420583ed0802220c3c6c3ed105e102c15b846f08ce01f411089bf0f1a377c3ca478d9f0e4cba200c27508020fb4417840b1642459c94a822102f252cc38ac60f0e2910061f6882f08160eb43db8401022e088411b86330f19045e1f6840b022e11a2441c3b302ea2d1a3c6c9250f1921c692c925709ce41f2344c3ed08164c5c9b2817d0f6e54b213ac27508160fac381823717260d843448831137e10dc369d1ad1aba1b4a3fbd7251e323be43058ec084eb09d460c43ef87de4c5a3c6d7cb031d1d66b7184688e2b0fac949465da56642e4bd784f109ba4b32318c71f25a909d6318827507da102c38a83b302fa1fa432e471587da1fa420582b7172646fa13ac3ed0c62102c13a959d291e0e340cb82c705860d8415346d38d021b0213ac27f07da18c43f48275046e46fa13ac63107da1fa413a865da5261974307427584ee09f431883ed0fd2102c319883117261c0c9d982a9022e4ce409a86d304ea609429c86c110261e32369c40b07da1fa43198703022e059c5c983610d12065c00f89bf086e46b42a586811aba2c9499295870eb23e1436987f709e22cc4b0d924f064648d2268c3610552035426887152a061ac2436c563122121a61c587c519ae5264993427593b2120413a84b0907b56dc4ca4117875a045c0c44839858a608c23348338d8219dc99147f7a23a13c488a4759a16241ec38f90be8ea72a3c81846d3a5ae495438f92ca8d7b4a3c84784f124f11a264188abc8cf3423c851928e8cbb102c1f68b930e060ccc418823716a210dcb7082b72b3a1edc4df9647271a1a0435e94bf23ad18c632e840b0c6244fc00f463188161c0c21b83ed0d122d4431883e9172608dc89f88310cf21b4c59196468da74e9c21b84190da61d343a985af0cb62eb45e18c250fa60e0c3648a9a8ea73bbc5868df71b1e1b241ae838327ae1d461658c948da71f7447482f98da6196c17c46d3ac222fe233cd1c323de19e4768865b180d19e633c874f09764a5cac392828cf306e4614463187d242dc61743e988160fb45c9883107d218c43fb82b72dc11976568945a8c870cd43bd462b893216bc03a461d9e86195c77b43f58fae0fd22f7d1bb0bdd17f63f3862702b6265a2f7cdc31d15179676d865517ed12963f089b28943530c3f6442798be194c62e4421abfe196caf443858fc223a20fec1fd178d0c4e4a389592b8259f4b89430da75e3cda0f8d0dd274e43fc6ae89b101a9073e6828d4e822b55043158e90821726f4481851f034a00c205ac7cb2ae101ee151807a80471f8415190490eca35aa009c01300461fec0118daf0027008c08a80b50c4e004c08585fd1b05042e08a96ff0169004e00995df022902d60e78013022a008c05a830d084e141c5cc83130cb65b3c5cf8b9b0f9607c408543139b0636046c68c4b06261f2c1a789c50c864892189cd810c2635ba186c1150026320405a41cf816a5a1c00940b5804602d45cc8013022a1a540e78507061a2eac189865b134e5b3c5cf89a316ce2e6c3e5834f138a2a9c91288490af215fc3a9836c861b02d400981151106073e01180b5002604540e7830d0cb65b3c3f889852bbe56344a78ba7263d0c36aef958d2245073e0e78114816b004c08a802315aa0c3418986530456208cb7480b51ac231346cd8d911ae2) (q (ReplayFast.packedGroup 6 0xf3c2fd8259176e10e402786c50a22124c3778945127a3064ada8c16877f148c5db418f8516181c0a1838b07e21fa408b87c520960f741df885f04da063c1d481350e2a2a940ad8a8b055a064446683e928551c561f8814305160f743f483bf10be09b40c781350752412c1c587c50e2a0fa457147158fc21c5430380311d5627443cc848f079e4d0439b88131f722fb2247c607055a1d4c285801e831f1f84303838b0f8a24944038153091e024404983ed0e6a278c3dc887f10264eda0a9c153274a0ab40c7485f87ba1f84303838b0f8a53d4ab38135100e217c43f8aa502b60a6c821848f07da024c409931b0e69217e3f0885f13c744dc571485f93a2123c3df802f263917ee1e981630579123e4e880310f3217ea1dfc3dd20961f84303838b022e1f1419283bf0c1e1334247826d10be2d1409a81531f7e50c2247c08107ba0e2c08b87c529ea559c09a880713a23fbc14d82bd146e229c07e848e8517050c825828a93af571495a89bc8217264c08549d38cb63b2a4e6c4930aea4cf2192c3250ea10a2e1458901032d1796b3f8e4489172da432d8c5c8517050c08b87e10516122c41187f103fa222c77185e5134f196c3298c109117269c32d86551911122e5f6828b82860a2c245875190f6437433b838508725334c18448b82861fc44c2884b1832306c60b8b5d144214442ba88fb0fe225fc4a395552b82096c2498aa28517050c1ee832505150efe1ee838b0f8a122c54589931bc10c963f0838b0f8a437433b838511ae1cacc188fef12ae09b4bce428b91f6305c0cf84930ea1050e445811700261f140a18413133506e65e885408287045c009888b00ce06e43038823064a365c3f6898911ea25f446987c51336268c1f888e71b0607f41c1841b077e1114145814304160ea40c641c3835203344d983af0f6a070c8b940678fba1db436f80670e2506e608b81b911150a2e20d828b298106e600989a3061a239c6c181fd08364b94925897f1312237447a90d3088606e44d3834f01765274613488b87e2045c009888b0d53104c58a86a89117222c08b908880cf1b7c3b687dd2086019c398953d2c7d222e08b8013111626aea058bec9117365c44592811b0a3c3c90189ab138d222e3f7897f12fa234c5f688dd0c6a222a4b0d0d312c24b824e4c2c9302d222e009871d17722634a63888b1835271eab1860d0c2e37ea4d8c7c90f9a529a445d24b21a606e444549018fba1db448049af8ebe4e724d5c41b2cc5222e3e6924b0706270c20d90d329822aacb3181e1021206844458244934f2db43298b70934719dc22389e71ad1268632b8e0c933f384c32b8df4933b373c32b8dca93371cf4a204997aa423c7a4b6d6512d7525861648195302d257665986571925245e83a80d492031b7caa890430e25223e9d194470e5d220639f88808df71b7c14e86fa87fb223c35583fc8a9316742a49389051923f63058bf8916309fc85d87bb075d19261d7838d0661169631788010b49069e0d38648914f5df41bc48878ca6196c5fd445588aa00c2434d0730d8120e670e82cb19791e36a3684b10f6611523a8cba92fde4cf2027c04f06f203f42a44715a9324c9cb494703a9ee2d1432441fba0a607ec8f146e59df21d446fb46a980ca1a6e37284559e02115233fc33506f113bec068c1d210910968d48425255e13a4953442589de139495f43eb8c0e50b430740158eba00521f4c67b0cba44dc1f58de104da0fa2169c2f91a0a10946f041fd85a607f233dc27d2b250cc6163833105850fae1d983ab027a1ef43db87bb07d5182639e85fba90a100439745f7952627e228cd5d90e76369482a43eb8f8a197438a42878b2e1cf42a4424b819e056484b41fb89ce47920acc0cf017a0de208bc82515ba2094024808102b208a434d811682b3092c596840b137e37840248825252a17dc1f5815904ee02a425185190f6e1f741d681fb01a60a1a0fdc8251c5e119c1b081fa8a3334ac80b8435086e3b9428c854282b3102c02483eb266a1ef43db87bb02b10a1e0688519050d07ee4128e2f01aa190c23481fb103517de4128a048a1b1f7c3b996bc8a071eec22a8d78850f128c14344cd95c62c345a986091645092e024808107d6272412544c581aa2d54266850c89235c4cb0b872088ab1484a4243cb9e56194c77743098ca636a2143d7f70b160f2c2a142199852196c77a4169aafa3bea0acd017098a128c28c849080975c3464940498092056410c840b07d62e4c3138237056e0ac41b083b32b3a058c4df8b4b0cf619fc84e404987d6012c0248159081608a48e582b7050d012e8b38159081605d43c683b2809301240ac840b06ce0c24968404982b2012415682b7009626fc0238219081611541d687bd0f6e35e45ab81690a0617ea0b4c28702d2060c300445582b2012415b840b061305d4143404982b2102c1d98175050e26fcace815908160ecc0248d790f6e1ef4023821901ea0ac45ab817d02c62d2c30093130bf50566184968302b226fc18483eb0432102c114813b2396221c0c4846f2f0617c402881d71af217dc28f94ba874b15ec354415982b25a0c1844159937e11541d2838f06120fac10c840b06c20dc4114818902b20354342976888ab0fac8e5830986120fac2058b93137e1c0c22a840b06120fac41882190c4e5662381c7030611) (ReplayFast.packedGroup 6 0x14e5338b4f0f8a395c2ce874310420a4401684810a8a011c0298868852312c4c1c827d264614acb0c83ae849739cc70e8f491dde36ec1d58f4d2b2a1f441c1910c848f0dd4861412f825e1f1429241af900e3ebc01883ed256a1214bf8412f825e0f742c783250a1d04be097825b0b1e06bc027811728b6268c3cd8bd70386196c6128c2f16fa5f6461641c3992a3bbc77d97d91df104be2c7812f026a04f41f88d05009e045c169945b1002070c33b88d702fa05e436080310496357414c82c2825f0fc41d98801075e0e343db812f022e192415f807d0a5106be1f8804f04fe06bc2c7945b026a04f43a38823038619dc46b817912621b0437e852d0d5a60c432587b503fe22aa0d7c27f076620043a3827f0f8a091c14887bd0f6e1eec1c6838f094e12bc28c81ae8b1f013c17c45298cfe527c40b452588221d2ca20850f809e516a281d6ed28b513aeb96850e894b20a43bd447d8cf2007a1f5ced11dea12ec74640b990421d7c05c8d24878f3d347a78f49078e59121edc62f1f050f1e41c8f4c875736ec7a68e1d141a32f2198d08b1bf211f41d742d98e6a1cbc3ba9584854f09fc77090ba84a31704934423f9b1e3b747688ef51dde37dc11f96e50706238c3d4423f9b1e3be464a8a0d1bed042633b96590f7a1edc084412f854e608c09741af806203147dd9242835b4bf49c18816832f10f4921415383f22062092c75f10421e5c298872e8213208c0c5917281bf0b6c9a080cf01a61dd48b2881c812f06b40ff82011031013e08b804f166609dc20880130e7e235404b876d01be0eac84583d5027a35e206fc04f022e2ccc00980970eda426c36f87dd0e7e235420882770f8a0f54bc782af062e0294604973b0061025e02781171666004c39f88d5082209dc17287e90f8a1a7ca20819707e20eac84587bd0f6e1eec1c68f63027a378432e8503035e11c409292df05aa03540a982fb078e0cc4040817502c605f42758ae70a861e541f59215240248dc8ea912123324b3411f803d01be06dc04b810910cd054e1f88152832f2a540274153822e013c599801304ee0afc96f8880829f1a34bb341258a4a1dcc39740b9a8f62052027c04f0172053c0cb40b9809e054cadf88072616054c027827f07b60e2ca4b8125009e09fc0a983db29ea09441c587e120ce04d4253805704b25b9cadf8807292e045c3e282d9094a1ee4498808d01725ec41bc90f5111512963f087bf0b8e1d447f6979d00610b6613f83db29ea04d4552829b00624c9ca6b900884a3053c0274153809e09fc08b89f7002504de4c7866e809f013c09b81970eba1ce482f92a2826f013c16c8153026e4bb41284137809e4bb409b428b8e8616648328375051904de3e2813707160b640a98aa505360a2c5f64153809e0b6409b83f10fd2054c30380ef0c0e045c307904b07ba16640408b5b182a143c251955f021a4c9a077c82d0f8a4bb425280ee82a7013c16c813707161f141ee815326f20f4e533859d0e861f843b5944121ba227ca36918701aa1e6411a8d7b0a55054e294813705b2013c1f887e90c660f74825838b0fc2054c2c7897f128e26dc60c8bed11f626546828d0104b600c4a7a829b0bf60f4c1e782031df9163e3f5936d0f9653b47854529826e013c0408c150b32412c1ee874305b20e2c3e287e124da5a4cb0684a30dd226dc7f78bec8a4f15b4c18448f8a161af400f44558052024c05c97b31f6e0a321f6c9d108a90fa6ad1915285b3013c39c81370fc21dac3af88210f1e349421d81438b421e4209bc137009e045c009878f10421d7c2b494031dfa178209bc04f022e004c410875f07e21fa43e2848f23960fa416c814300360e341d790ad0c1e1e3409b414387e2013c08b8013091e1e3c39c875f02860ebc09e813507da3c04018448f809e045c009847d8ebe1ce4410879104da2c7c23dc8210ebe16742c7847b0d2e1ecc69297dd102911eeac29341019e1a4c47242d9809e045c009873910421d7c1f887c523960fa423d801b00560e3437383ed075e1cbc82182d908fa42b43c68bed026f04dc8bb447d8f1e2bdc293868d1dfa1c6c06a447ba3961e3c39c88210ebe045c0a183af027a04d41f689d100624d04bbd872f11ca1e5c294905923d607f21f4c7390ebe0fa400d802b071a0fb41d7904302fa0b0a1f4c7390ebe050c1d7813d02fa04d41f690432c3a0b6a0a1c7b70f7635ca027c143009e5eec0cb428b9a0a1ba4ae2418f88f6183430c8e98809f0fc40a1828b0c0e1f840a9904b071609640c781170f8a419c02783e9004e00a404680b9018e1ba41bc87bf0b8e2a94a6b942b2292020415690f51b790fa6027814307ba0fc41c582590fc2063c1458607022e0fa4017826d05363784a7a937107a60f3c40085fb02c2080c1bc80fd01821b0c349847c87d3013c0a1904b07e20a2c30387e102a60f741c582590f8a00c44c794990e2a123c1e983cf17da080c1f4471582861f843e2838b07e20a2c303815307ba00c4a4c898f031e013c82582592ace2004921843b17da0fa67dc86812426035400f807d0d79054e1c5813502a60eba12cc7e108720a7c1e7404f8286412c1ee87e1031e0a2c303838b07e21fa43e2875127763c2478784cd1a0a013c13686e91fdd013e1ee904b1a0a37844038751022e1f841c5906729ea04d4018829b2bba)))) (q (q (ReplayFast.packedGroup 6 0x46cc24287cd298d169eb989652890b46cc3f68bed12fe251c412840d0a4612149f984930f5e1eb437a8bb729a24014bfd825b2c961a7c0044485904a10343a5852327e62ea44ff87ab0f5a028439a82d51e410d96418850d2ced0d4e13190cc827b169c2429743027a0d4c1b2413dae8604f44d59202827b1cf4ba1888b2816148c23a8d971772305c9b5819f0baa04f22d3cb8d090b26fc24297430b0a222c4d187fb06a6427a2c2c60725325b4cb9444858936268c21043778c0e4a64b69878886cb5d0c8f68c56844b08946bd428d8b3a1214533874306ee1614146851b06c909ce13986590b4d170e32c8c108b4f19445d0459b8cb2196c645458f904614922a4c439053e575c19a82bc8a57208c3f083db017e149686e87e103da2054aeb86812885120641687e121ba1d7c3c784808a330f9403d44818ed6120440a451399ca5d0c633450f9dc630ea281c2a32db113461b88361137e0352232c373137e089423287691062204c7dd91ad1bce53c225ec8232f8512ce1f285a688f7006423d42a58dc60a92242c8310dfd0dde417837683571ef40d5419b810e066a240c74514ed1176418845c874f1d241d3447b8186596a230c7c1238911562708e54882708048d0441187221c321fac23308c90fce6188c33188230e461b83830d8e0fc630685e287db211c460891687d31d34b6f43dd964a061c7a543d38daa1834ba043c78aea17a207ad67115960a8cb1e82c301ea19fa1d9c7b3274a24c21d8d5070eb610e414f910a875f208c40a94bd0d810eb63e587c916350eae1f29292875308a423741938282064a1d1d73b22610a961c882a4871f134401887bd09a618121c6c7c310110dee118970922dd0d0e11b9600866310cc3f08d2a864b0b2486f41c5a2fa0712191cc9308522dea181ccf1119d08e63af8728844b089411c42fdae16344a145c3f7046e18bc0408a33254225ca110c22104660a2a170c523200a5fec16b8031168a1934a68811b2b3d0b4e30f9462857f0c8c44e42a79de63b3c25d8e8a802b1ce400a429b85ae42a214cc5a10605037e06f82e084ef142c13b42918fc2033c21d92428517224c0f6427f8d56357421c88aa84fb10e41a14277803e1af4a4983ef003d09b62b38565103509661a78b58849748ec4ca423fa68a0352107c4792ac254aa0f8c7b70f7a20948eb8647299e20620f6c7750ee603520e2c75b1ca5070e85c84b3224106be41284352f6d050ea05814283171f341c18a5282871f7c2de8687070220641a0877b20d215b4327413db03e322a09dcf3d184a083c73941178cee208c6bd81850d75042629182fc80cb209406780d1086e4652029cc990a25013e029813b00a604249028109027a1a1c4c985bd07e2013c323851f00c9013e0278109027a045ca2d948910465e340ff81ec827b04f4027954e827b0424411811700a6262c3b69701009e37fc09e410980a6042409dc81f07e90426084838b2d0a062a084c3f1031604242098143162a019402991cb0276525401685c3029e057c37086330a3e43b40c686470c9a0ab40e2868b2dba578a0c5c1090a1d050e027954f0213014c084814302eb235c0f841438212412c2c74109822e050c0ba81092d0905d602988231bfe240408b8767009e04f20a1c053104637fc02781170fba0fc417c8d9303525c5c46b88e90cee3414a549481287207fc8b985c51a6a0ebc0be82c6827f305c3a78c1880a70fcc029413589625eca097cd5d0a89014e027812f026a014c97684130f8a050c1c595352b7e559c09f826d13ae553c3ef88230d12188ca6b869d003e51b483481751649050e027805325da04bc08b8135082658ac1f890610cf60e34085954e826b014c7b180532096014c09d8134827b04f4acd813d02d25cf43298da91956466c799413d9bee363c7248c951df61b9489a4135809e014c976812f022e104c87e813d07e20eb41d9837b071e096c09a81430316195c7a089791e21062e73983ab13520f1a0a1cdf70386392209ac7b7104604240c5823f0496075c1058134827b09fc3a384bd076104d609a86531b520e0c7054135ab3604d43298da90836382a09ad595088a194c47a8f2f0f523c1a097c0531ec6014c1f886a8824b2ea42a2859b2f2d014e1f8812f10421d0c029827708222974a33836b0f6e1eec1c68a75024a0c5a077c74310421d7c3c785a108c1014e07783f100a60e2c3f0812f0e8620843e2858f1a0a340440483a9035e04d409e814308aa3bf4018829b0bf506be2c7812f01de0a9c0498b4e82871f8495640ef87e2014c1c582590fc204bc3a187c5124a53d4458826d04fa0a2c07792510286545c22a81ae82871d0c410875f0f1e050a145c743163e341437484551fdd03be02983f129ea09f4136812f11621f841c5874310421f1414880ef053242b4915828a853318cca36801f25761094bf792610f32151a077c38b0f8a03bc31783d285231d0c410875f0521014e08b804f025e140c027805328b508fe11f8e48852311ec3c84053825e1d0c41083f10f8a4de42ce8a671cae2d3c0298677035235ec1f483af046a09f49fc854880a7299c5a787c51cae16743a1882100a60fa41d186830d023bf43cb875f101a48aca1240538b3a208408b833100a652448bb8047052200b400e952510d10a4641093230a564ea4069876923e5) (q (ReplayFast.packedGroup 6 0x5e5cb5a418b8002004c073873d027b208493f40e7831600040099137016e04f40538415009e039c30386eb0456166ca9781d9024204cc4e8828d0b2e007c30c86130386544464e81b104022d2c301942f25e614849d188c50df600c20e1c7891b020d541e9413d8316070c2cb8575009e039c0008013226e0e1cb91818f2e5204f412c431981b651ba0e1c0b7031608ac07386071251039e05b81c301cd0a3620a873d27da0a346a641d385120934a2840e78002004c23a80e70d36062c3758001002602dc11580cd03a61ad435594d10b0a1ed4a1c41d38a461cf450840e78002004c480804f0316039c53087eb12fe0bf4133804a81cf11d43f88985109600040c58013226e02dc11586950e7a06cc1c3882307ba1afc361901924024a84a8c85752882357496089c50f020c64031855d01ce074c8908085272a07840f191d52a7246620e9c1b3039a074c29891d522ba4b240f081030c76001a1eec18b10461bac23a801f0fe22614425800100261cf405b83dd0aea16342cf86ab138a1e041a2874d2a8e205440d85310f66554496f8cfd2f325e421eec823226e0e1c11586eb0d8212f4a8c83dd0d3612c400c937b2f6911d60c59707016d062e027818b08ea02dc00080130a6e1fb4271940b090914de3f487cd1362169c6c244e38fda02dc00095c92a4e262447a897f1196452c8f685d1245d12164c488f512fe232c94086112296361223ac18b0002004c3f484750f9a26c42d3813c88eb000400987ed12fe232c23a940b08a111d63088d8525f6480a0c5c0b70316070e0e1847525260ae415d89fa88eb060c0be952e8387029c17281b3038611ac1f9c18513dd062e00080130e7a1144a05852308ea062ca4e903929f9062e3f8818b09c61bb4000897f09c6365c45a83f3090a195c2e59819199912164c488f5130a212c6728d132d9a342a0c5c7f112fe2374ba180012e66004c38e80b703661bac242865726ba062c63044858002004c62e8961295911ae84782d3221d1146af997432a4d111e157871286ef1cf4069851d28fe1cf428e85670a810d4e34597bc84a31d2c4ff840f104a4d0c98280a72a5e4d7c08782510bf611aa128d775200a204ca6841f1895a0d4c4fd416786ce0dda000c0b7045200020b1c68b0eee571a000c4851f7610dc21a8825088e02dc207843f0fd21bac302845106e20dcc268861f10061cf4000853f0a7a14dc0f881d702c651c40b38759010246da0b3c0b7036605f48f7908f230a49e401c890c82c71f7c3ad917d20d2059c3dc87bd0b7e09440b185ed04ed09467ff860307ba007a0f8c8250392094459f953901024692000c73d10063eec21b8435081e07749af813326f6150c34586850a3614e46d5864729f207c43da950b23ae02042b8800084a326f48be91712a96094230fc451104a103c7fa88088c0b20941bb80b68a871a2c28d85430c8e1ed47724485890a02da2fdd14d1032205c100833517c24512242c40f104a12122f4cff520c5178e3a1882f2685177e06a858b2c91166e09c96b4824b148c39e809f024a602a2c2c5230346192a271c19f29f9122e207848587ee11a2232cc610cae3172223c0b707e30fc4223867708c9111e42382311062103c8a18ab51602163427143f19062103c39e93f326021eac22383f108cb1a0434184d125a646b404f837a87e3211c8a18ab50b1a394a1d4c6ab20310dde20783f7075109269ed8a4f04910d4e1268a7486471cf40f685de853713441b7428d84d60a6a05bc04f016d09ce87c8705223509160cc801e836b066400940b7848a0a3413987cd016e004c3f691ed12fe23741918353036a239a191c7cd0fda25fc46e91ed0256268c4c681b50cb237b2122c273016e004c1918bed051a02dcba180130e3a09cc19183530d2a239c0c5c7cd0fda25f4469897f11ba106ca6092e103161e9c424824501ce22cc44a97d286a702dc0fe43238f9a1fb44bf88dd134626344b08bb8851b02dc1398013051a1f343f6897f11ba0c8c32a8cdb19d2106c97490d286471f343f6897f11ba268c32c8cdd12c233aa146c2730f9a02dc0098b8317021fb44bf88dd12c21082139cd83016e004c4d194c6844b0d8c139413d827a33220ccc75f215902de02780b6827b1f2c3e68353189902de09e80b70e961034112828d06460df41bb86592b62096c0cc8ded06ce0c3c16487cd23da1fb40de8b1312fd0dde1be87cd081a1d2cad8825b03322ecc41283670fda0c3c4bf89850592254c46e8a1708061eacad04323844a531a146cb8d044b46cc05b41998f9a47042ea957282872ad472940b7827a050c0cc80b72e86166a05bc0b706fa5a845b9865716d906665c68143937e04f4364883103320894ba185850fe25554445897f130a25f4132825f0cee122c4a388cb11ba253c4698ab516025d5484f93cf06fe40ccae0832302861f3423b85cd020e321c1e088f90042323a112c7430b3a4eb41fb8464833320c44df813d0d921c740cc83770fe210844bf867712b22ad458080653062144428d87211c5e48fa0ccc13d0d9226fc24283f1199217a411285e3186e33646838d09070606642d9828c8bc71bac2f1428da8b25bea112c59d044a0a322f4ccc90dd6331c2f1d5150b8f453c00f43f199922e045bf8b8717120e0c1f84485acee1a14210413d827a12148d98c18890b) (ReplayFast.packedGroup 6 0xb723b3d55921951d66aac90f28a7b0fdc29e46d581c203948f443b9aca613bc8c1891b04c60ee2349d35d0d2615ec3ac8d768d27371c0008db88c4f0fdc049856b17d214f610382dc87eb023c0638c8484430fd439d889307fe0f7c8108627044214f21fac89307be0fd21ffc43310620f7c7d58485009e023c0138091002e0234449828907fe5e2c4f0459b8b36311222ec7df23ad09b6418826d0d021172327c40f0f8646e22d8d33b1d86013c6818de506fe16c412d864e8b63379499d804f1a06007c9a78be71d861a4c2d88415227e4d82349c37f0c9f4f4c8d388d113121fb453085ee8b63320c99d8ec3003e1b546be804f1a0637943278e37269e2f9c7f88ebb0f921fb44bf88dd1d161d8c20c869329c206542d8822b101516c6745933b009e340c7618de506fe1f249b481210daa35f49a78be703ae0754400809f10164cec0278d031bca0dfc7618adb291221ec29285b1028e3afa349ce8b1906007c9a78be715b60b2c75f86571d5e52243494763af0a212236acde52676013c3278e371a064d3c5f38ec30f9a0d8c20d91ed0fda1e9c090897f1312082c46e88f52a5e02ec641464f803e1f0c9a78be7104a1b52208c767158a1da474987711c561d8c6b8864f07be1214208464f8ee238ac3b18d710ed23a4c56283df0c9d1d8e3b88e2b0ec64dfc74d47638ec63a543e8837d0ee238ac41287691d261f0c9b487471cfe2024095840f17b51dde1658a6327b51dc63b18e950ee223444c4933b26223a6a3b8cddb0ee23a5c3b18e9506fe4f6c99d8e9b028e173473f47718ee23a643b18e9526763a6c3c687c90fda261442596790eee31e23b8c75f0ee11e363b48e930ec63a545618abf0e9a1ca416487711d321d5c3aa877718f20d3c3c68e9b208a106422188ef11ba51846ed478d869e1f243f6884916b225fc4c28989116e212c47a82f12d9a12e406d886e8eef1da48418e928ee31da474987290db22084b4687691d260b6e16d89f68c2b14b430a476d84ce281a3b3c04f19f11d8e00f86230eda3a6cac68c790ece3a646b887630e9a013cad98cf91c5659e44b288cb25511db66b8804f1fe233e412d83628ecf1d943b1c04f19f21d8c74d87670ed23a4cb1e83631ae11da6375801e8ecf096c7f8801e8ec7260c00f4759998a098c6244753a74e437487f80d48e6f333432b8cc6849f093cc15471b863a307a051c5450a82028c2584715a072439217bc00100250b6e12682db05ee5ddc3b187390f251c36126804f05111bfe29192f30c911bee3a78ac08ddb1d1c85e45378f0214dc39042e18ee2129c17046e79eea135a1afc58506bd10f605f80bd08790c5616a83148d6b5624a0386b48dc7441c81484e722091b8600c839328d91b7ea8c958710291b5620793e68d7b0d9c75c45f78bee2d8a35ac56f0d811296252933e8d5b0dfc9eb42e18f861b6484c82e08d531f0440f906281eb19bc07a46938456141c41187470fc21f0c29286d90d36027c2cf908d26de353c09b87bf023a273a283c7e10d251226a8c84df09b6122432341d19046165c8f087470952141c89f95ef165e42bc30a81d110651a7626f84dd2e2a1502349c9b3043635ea345c6cf282919263a386d92bb2148c16c44118c92104455d467b8fc219ec03d46898e4619fe20c951a88231f0c3f08331204210cc9f78807192e189c20895fb00325cdc7f786d914bd19eeb6482a3274a56b233ac7412bf65e94af780308cdf0a041518b571a9e5eacad6411f8e8257ecbd295ef023d19763f08d25268208e2327c76b06e610cc3ec96031479192620783308c771b64bfd4627a7de1f64219854326320814bd08ae48c471b5caf797a28c3f1a6c01895ad095e5762302c74d0c071b6480245fb8ce60d3caf945ed894e12bc6a745e78b3a2aca2f1d0dd046e491c9ef41b9808e06e22dfc4931751169ea028ef88b3732540958b7c8ae3103419843dd87ba24b4645424b8e9e092a1e8d4ef29a252e410094b507a114f681084330a7a4ed40f64543a7de1a4c3ec453d8d1a1f6229cc6531e5d12ae33a851b306106c625580a31751006e34d840f0e7a148c00d80a30c122ea42a287b90bc606c498a94d08863103c21894c48a6f15d428893808a4302fc39e89a3013e148c09744f5a6de0352271d6eb05f10f3e151956b204210cc1e7938689a72ea4291933d014241349899830898f131cb2a437797520ddc450933c80a30144bf744cba64a179c2a344c792c60082259d52b2c46503a161c2c302e20f32242c43327de437423acbe906dd11463f4891b244651f21fad3e108664fbc412960b17d20fd406a43dd8cae607a1e7c233276909fea6a85bd079d089e2d48743013e5bda089c15b0fce47243148133027200c408984c70c01086e86e87e104fd03fe2cf80a106d203fa0b2c4b30436089c0b243cf899603521d8c0a5095645a21c7d761066e0f3a1aac7e70c4e056c978867d0bfd0c1e151815b28520e443d891750fce4e9488592f1004a096421c83070d3e0ec426a80d4860f09e4462838f09a6463209ac017005204d20abc1572aed0a36410875f09ea349440a82070b41096621d956482cb18a40ad81652d2a03520f7ca190c2e282a0b2c165098e07ba0e1d7b1118203520c5c091060d039e05b818b0ec2039a0c5c0e7031616740008013163e013c22841b18962))) (q (ReplayFast.packedGroup 6 0x183c31983aa841f10fc1728191809e105a099c40b081e2e32082c20104f6569cac68a250aee0094b8a87c30e924cb425784932d1a1ecc3dd89f70fb602cc22d804f0fea0644303813300260f941c79241241e4a0c0448241020a16c4153865b180a12ec613410580261fc44c2894f12fe25f436282190f96041432d820f1be2343c89385b30ea23b5a107c9591196018c25d8e8919ee3764ada866302461954108410592b2248403189070b5e194c2eb8971008204141cc820f10ee126a10cc6c5043226ec6018c0107661d3c3e485f28433256446589d300c61f2432d8de91d9a341c89393db2b6a048c31b82118082083a099c0252e2a00ac18080e1026612ec941817f030a45540e091fa8323009413d89f7144a5634ad3968d0d8a06443fb97150f66013c10880130f12063c1e983e506fe4a0c10c82298c1a186420842198432104476584e900161d3c9478345074e4a5a10cc6130bb6051c7434211804a1fdc015830101c204cc3e784bb0c163bec68a8df70e9e0dfca0a89b32b1d064601297150321080613d95a72b1a28942bb80252e2a1f0c3a4932d2d1a1ecc4fb87f50c66183c0c8c02525820eac0098191060107a630596048323196c1f5418d8f86254a0b3c08b041d04ce32d8ed0825333f4004916481c34ac418040b3a106029c20a874904f61f6c17140ab802639f46e2841b1c4d00ae71180ab043200ac73c80b31b82106c027805b1a8902ce10c80b3083202ac0278d45005639e402dc05b02424f6c46488cb277e23bc2e4946080b7029c20a952f03b6082c02d40ab809e35140158e79198202ac7a4971b27a6232c47780e11ea60d3c56484431b82106405940e58fc2575c40e87ff10025e0c399841303b103860278d4501563d24b8d93d311924efc660882101c204a47a882cb01ca401ca30412981c21dac3f088210ebe1ce4692947f102a10ec2b580ee81c3013c6a280ab1e925c6c9e988c9277e33040158e791b824b8450682c91ea21a5c39c87b3194202e2055c129009e00ac0558f5328ee105cabf8b610cee596433a40ab805639e4660834f0156106420d8dc101673bd432b86531e8221ec79740ab809e35140158e79088623bc46e946105920b2c7a88ef50db25fec29c40a384160922015c8250056059c8d9945a8057086407081291062103c6608b61072e59ac7a4802b119e232445d93bf014602cc39e979b2686025404f902f01560b2481681ed2aa1028e0948cc11ea2028c711402bacd63d2401592fb1b8100ae0158831025100ae015812982523d02015c21914d610bc1f08229081e11bc2188b611aba00ac8a141298cae3bd2072ccc105963514b8d920c81c3013c6a240a386fe0b2cbf38403032a106405140b3a36602cc5218d45081e20c44998f492e360484711839f119e252c77a8ebd09321bd2059c83104625ba2055cd4525a60d141188831081e0774a978095198224cc7a4971b05ea22e49a493d31c45028e9698231081e075c09081d9012a0d1441892e7198224cc7a4826306060e82047d74d19d500ae1fb80e501c20d84047837307ee08a4270812900f202ac1b386270322013c15880b3005603449bd864106a500ae207822906c20d9c1fb8627011e138403c80ab2c2a0644027837302520ac4059802b005a046c97580a30ffe200c3a3873d08d21ba440887be81470d841fb8627011e13841b9822902520b74016840f08ae0e3405140b3952e0adc114840f114602cc0be81d681671384114818d084a04cc7599327090602cc98b840f19fe0f540ec82df0a7e07a422b914d0c02118440441e9879a0ee494f86710c6235620c8c361011e0dcc1fb822909c204a454b82b70562103c1b3804f17d2081c100820507f655aca6e81d7026605f467f83b90ce24b34349921481570fdc05540e186e60d841fb8229011e138409480e1011e0fdc1b983610452138433c81298aca04a4a6e8910811f08a41fb8361011e0b74094c20707ea2f8a070ca9701c1023e04783f7250602ae2b782dd040e2a5c5f4408f8156023c1fb847901ca423c15882b7241e4884094929681cb204c16e40e18c4e08a41fb840f0ade2fa4103820508d206443ff85010a8102ae31383f72511023e313822907ee06cc1b88361087e01b429e80e10daa01dc42c889503d2084405581e503c2095c8de928524de023c353948d18b64a1c2b7928b0be249ec41a80e50792487212bc3f7045214f436a807710b2225421f81b303d202ac10881e110aa2184429883f01c201b412b84bf0bb20c9a12bc06d07ee095c193c28f01c9095e2f885f924fa01b40d995590d4e4464bb691cc83d308a41fb91ee81cb51c459f40e1845207a407080e523fd07a611483f700da06240d9807710aa21843b881e90392556487841e98ee21da403b885510c2214c313822903660d9c1b085172bca204c2a5825703d21d9a12bd55921a107a63ac805d03d2532419382572ab243822a5c22907ee479a28bc7710ed201dc42e891d10a62214114853d0c4e06cc1b8808d17d2316c2a5856f0a2e47f48d1916d0b0207a4a26451786ce0fdc114807710ba247442988f7107e0d848f291f108f2130428b871d0e9e1c7c2c182df23b51dc603b8859112a0fdc0d9843f042250440f0916300ee216444a81b3087e504442a886104520fdc036818903925564867476987ee) (q (ReplayFast.packedGroup 6 0x13c41d80192be611941bf86eb01ce1f84099895d027e01844358283034a1fc4811897f130a261c4a388cb11ba212c49f95c1031617543ff88071916069c00f857b0f021d34ae388170cbe106405183a4834f17544f5846506fe04cc09f80610432039a0d2c6072306250c901418b8212013c41d818b012611941bf8133027e0184073903904b61464027883b0212039c81c826504be0064af9846506fe04cc09f8061054621ac14186c903160694249851b012614444ae825b0dd6460c00f87f1204612644bf8121191625644b8857b2e261c9c3e589c50e9a0b24643834504fa0a94a6a838101aa042c400964f2d69069600c846506fe04240d9879f0b9611dc9b489e913ca041ca2a418babe60064232837f026604fc030886b05061b2481c825f04ca26f490187f1204625fc4be894711ba570481984930baa151c2a089e5190e027c3e588450b5a041c23b835311f213842d5413f92ba40e412f8265003257cc232837f26221f24363819f130a25f49b488450926172c23b884b020e322c4f489e511f259542708377050504ce07387e10dd60064af98743163e34043b58283023601840a3819f0b5a124cbd8814f0b4213d208dc74325461d948568134822b0a144b08012821332d464a40b1834a1714a7740a58c82076203dc9fb1a2212b203cce012bb501866578657191d00660528c1b00c2531c5f6801900f623ec3e1874720122024412881f131a516c3e6801305c2180c1ee874d069e2a9a00cc061003201e447d4019814a40245f680ad0b8a2fb403094c7009e2e341be880104020f7440395fb014a402405680191206094caf78c1b29de19340588c190a22042412d8115119e2554ada8c170fba1b5c8d882a12c750426b6b96291576305c0108b412b69006600c80a52012201460d8bed032a046c5dc87e3026604244fb4133982e306409f96a481632fb41a980a5100e57bc402804f171a306c030890329de193460c85110162096c08a88cf12aa56d460b87dd0dae46c4b1d86f715761b9c15582ad0a5a578431986b0822b018496794c68163094caf78c1b2dae58a455d84db182e04fc3bd8cd0815b57bcad68cfe814b2fb43a189b7104201ec47d8d1f0cea32842e2835301321a340d340999dfa0a6203dc06100f302dc99d945a80c3018403c947328b601ec1ee947711f65d0c04c407b80f623ec5f6806100f251cca2d89b70e862a5441087e10ed62e341b5903904b61a7caa18e9e80f70184a3b80798022516c03c8c170f921fb44c2884b12fe0f9460d8061009e2e3403d83dd04ce23ec80481330662263203dc011009e2e34a2d8079182e1f243f68985183601845f6874b00f623ec12b9039033e1bec1a2825b09263064a1b831703161a7c29182d505ae134c0528d050bbe11ec018407b8022516c03c8c170f92306c5f687c312a62634058800b015a2a9a03cc3e50022516c030804f171a090447d974320720f7412d874b099201ec0278b8d07ca0184008945b048223ecba183dd0e96084481c825b0992083c60c8bb906fe1b2434f82a30fca2fb418382530c66183c3e589c10cc64e9412c8ff312fe048411d91ab12e201e42d681cf022909063a39009236258a433786228423084480483ce8423013c5c6801128b623ecba1903907ba096c1b390e8841f1d2c10840b1a0120044a2d8c1b00c22fb41a2834f07ba0b84ac6827b286e30641928c1680c3018404cc04f1719018612083dd041e305c400809900c204149e188fb033e516a030c24107ba2004030820111f5018604c820f182e09041ee802504a61f3c5dc837f10020ed436381bb157612ec24e84952786516c3f6949d273e43544bf825f0656018414988dd12e22294819903e8133083c60b824107ba009412987cf17720dfc400810511f61b1cafe826504be026427083e728b61fb49b4819f12fe175446e8971206616d42db88f900c2018c86a409984820f7440082490132306c08288fb17720dfc1078c172bfa097c13286c70696009412987cf076a2fb455d84bb0c560a9c5768ae90162124c2698c19027e00844a8894912b2259c29b40b18d8e1f3c81b8075128a16d42db893b106e02c438542a79576083c60b824107ba009412988011836041447d86c70f9e2ee41bf880517da131c60c87e1054d094e12986570cb62ff2129c91317d50926400820f182e09041ee810511f6094c60d825704910a9e26984930dc201d42d683be84af2fb43e4800b16b2067c4e68c1884a709041ee8801020a23ec5dc837f17da34140128099041e305c9e181bb06d6516c55d84db0c66183c3e49369033e498c91284990382241a124c3e728b509061cb8099087e0b9420b413397da14ccb3c80ad8c0a306204cc98d07be2634810874d08661f845dc840d07ba04cc1078c1710022fb431a80991832148c1e887b927ee5fec129860881331f841bf83b50e3a0b2c36781ad247a1ddc39189ad037a040c4ad895f03d606849a488bd111a4e5c541846d10ca10ac056831f01320bc2107c801076a1c043f2820f131a10341ee8bb92dea06b42198c1905960a8c92f83df242e52e491e94b7235e0ca445481eb12f508465f28bec841f20044038bed041e0f741f382a3004a1f9410882412f665ec4a0984ff2add0906400820f07ba201cbe68b8d07ce516cac688fb043340e412d85188423) (ReplayFast.packedGroup 6 0xd1c0f087a507121c8c3938559069a001a089c055116a0b2c9ba94f307d253f2047c01b011d0426b3783628037068c00c810900aa0b9400d864f024a0a3c4df8001027e2eec08987cd07060b2c8c8882502c606bc46e895900d210243468195047d068e00c810900aa0b9400d840f0c9e209409281a30f5e1ed43de9479034a000421990212ff20cfc92141a580aa04fc0898f3b0596437c59341a38036042402a97b10346000409f8bbb1b6a044c1c187ed059625fc46e89590812065432685110e4e1b3c59341a3a2f20062092c8250c9e1a6c39e8523024a0d7c9a193010e5e1cd4b9f800882cb01543e487ed12fe25643fc80550226528424d401b8036041c1fc83e302ca26fc00c8aeb15f6006c027849b279a1cdc1c181a302ca0154165840311c2255400d96452b6653f20d1c82b0032103c20c846908ce1f5448f4165839e006e00c864f00364dfcb614113ad663ce200dc019081e044c89980551c2a006c8e385a680370064084805505ca044c1cb85230036074c0b24167881e439a0b2c019081e01541318fcd21cd006e0d8801a824b08b409241619e7e195c778414f9be2195c707411585de435c45c411380aa098c9bf873d1c2a2f342d3410980aa0b94027952702121cf43a187472c6255ec4b682cf04c6044caa795b30496265a089d74300a90426027952700aa0424089954f022a265c7f89743059d045602795270226553c00c80552942193c16741138032103c89941098032103c08491332a9d042612d804f2a4e042481c82ce8213193c00c4055822a042400c80550226053c3a5825112a627fc116821d0f5a07b4802411380aa006408486bd0226553c00082ce829f04243a580550032254c41289ff0f5e1eac1a9814f06ba07c209fc9a11bdd042608980550032042408a80010c9e4d4a08ac055051e0062089d37f00a9032e30393ba80c3076c164923080ab4cec0308019022a195c065941f00aa363c0278d39014637da02ad33b0196045432b8061009e2c34a0f954f0032029c02a40cb822a4cec03081130032029c073804f027e032c229903902ce462a065c019082a02cc06586510cae1d2c30d81612da23a042cc90af07ca05920b0c01908a640e4a4e81a2827f044c0738019014e04fc0b0825b207252740b381a3834a18420b3c7f125ee071a0b0c1130cae039c09f874b003210542648acf13f60d14197816127921a7c0b387f1138a25fc2ba894727da5d1c24985232b8239120b3ce6b04024a020b0c019159e27ec19783450e961054264865702ce0584689869f03463c6c2f782018fce056c13f41a38032069c4cf413f803219cca93896d207228bc0c54115a6760184089813f01ce045209fd33b00c2044c09f941f03463d1400c80a70e96105402787e11c2a34e402d837f083256c412d8acf05c60cdc1c8941683473b9caa781130032029c5d48e150926068c4a2804f281621ac69c8f1100560dfc53241a3aa9e40dc435802a827f4cec030813f1b9e19cc71f81130032029c0278ceb0346399c10085d50b9e408a100cd3f2b82174443a41a3975221ac249819f1cc904fe99d8061022604fc0d141cf809e22d20d1ca7d00f2006405384150ec2013c4cf8cdd2072096c4fd8345039e47e40d194d5294a076c4e3820b0242130a0e7c07900321a1428d89c724525d1a09fd33b00c2044c00c80a7082a013c0e795272072096c09f41cfa676018402780190ec2044c0e797b1029e0d4c107820104b65274699886b0e2a084630393bb0c2108061a9814f2f620802107d03904b608068fc89fa839f4cec03081130032029c2de81cf034e183c1f2808108d5073e2de85ad0032029c3088d371a161fc44bf89851312251c42588f5038e096c6a0884d21dd071e37a85bf0e2906962de815b08a1044e00c80b3120a5b0c08981a51c1a071c0278d30838f006405982cf034e181c9dd8f08834f0dfc3f89023228e469a0d2c113003202cc4828bbb1c1a013c0518d308227006405989050cae044c5dd8def009e028c68641138cae006405996c3120a044c56789fb065e06943f8898911ea43bc6f781212046013c68641a58cae2bccb6182cf00323c2427786a30d425354342858b1b9247fa089c0190166195c57996c304b6013c686826b034a3c2408984ee834b02cc8d3837f1bdd062e0b081678d4a1a840e34161938a1a8ca0c4055882a34e470a8055027f2b3c09982c9024243bc0ed923311dd01561bf80a7082a096c135827927a62d14464814f06a64efc8fc84ad059210240ca81db00aa04843f0805b08321054a52820b02c236641a284ad049a2d141eb864d0a3e353a099d3db11924efc1bf8415159e27ec1648345081236640ca820b294904564418019283e38540518107809e34e2051c41b00b5018699d80a326a61d1c084804f1076119408384a92b7601843e487ed12fe232c93593d2820f4cec08497332be611948c187f112fe237408a933b2be60064084973301464d4c027883b08ca0dfc8c191a704b63fc403087f1130a253c4bf895911ba25f481180410e8e1f0c31a81b30fc202644ae9009020e1bf425785ed1fde08f436e8269059222642018409110a107ca0e41078f9257cc23286350d8a1b6442282830b9a041c86f95b50e9e279416681670e0d02663f094771a021dac85d87b92f62053c04c40a38212))))) (q (q (q (ReplayFast.packedGroup 6 0x1e6347845c80d702fc19a847280ab165c00340238072548a00dc2ed05a5006647588970425002e7d08808800f02640058023000e02c403c8055011e002c165912f003602943a383450706006441387930e9a01ac3678a410eca53f203cc00b00f10296005809900360294011c04f2799006e00383b50036008c0098106814b013c41387430162001c02a808f059644bc1a28a0d11c225540058b112c4a5a9a047c00b0132001c1da801b0046004c00c861d0936169c3a188271481002e00383b50036008c009808f00160294058809900aa008c00383b50036004c50688df26924bec79d96c3023651cc0658b268017029400380b101320ed400d8023002601549e4800b283e2414165947304c64bec46788bb12aa0bbca1f96a6814b026400383b50036008c00980a526765f8a052c007076a006c0118013014a51dc3a38007076a039499d80b1000e0ed400d8023002601542d380cb005503969ba8fbb2545032e1c182cb0d9e44bca1f806a8163008c00383b5003602c204cc01b0046026400383b50163004c99d8e148133006c00383b50046004c04c80a5a676507a04cc0550046001c1da801b00260d3c89782cb011f4cec2d34079809e023a011c05505ca1cf400c80790a46008c36c82d90dfe12a4a3586031d661002011c07910d61cf400383b50036015400c80b1014a0e0c04c8023120a039cc1b941f011e207c52040a580f221ac02a82e500322c7c39e8007076a053c09f80e71c2a207c0528a41116902c602a82e5003201e458f873d000e0ed400d899f27923cec4b080e711be5f8c9a4881f25f629049e640798e7a001c1da801b00aa00643398079083602c416780e72a9e207c520952704c658bc564896d068a1782058c007003619cc03c841b00aa0b94058823912da17ec22188ef009e232ca9385b927a502c603c801b0ce6001c02a82e5059244bc1a7896d10420b6a04cc34f083623b44b04007800e0264ae4801b00324cec441801301ce02c45dd900901590266003805505ca572400d8b1f00264cec44140238036536a005c01b1e8d001e00380230022002c3e18099005646c436b80cb0c464024ba580ac8133553c70a801900aa006ca0f800b01ca096c04c97e313ee440c2d340e59c2a006ca0f805500324f4c46788cb1176255442588ef01ea5f8c1a792d9244e59e425c844305ea0b2407285a681eb23249df88cf12aa553c70a805505ca2c7c2d386cf059603d2005c0550016008c00896c31c2a098c07c952881cb02543a6820b08320392052c01b00aa098ca94894d11a24f4c4ce9689133d002e00580238022041a005c0550032002c1318023132e00ac3e0881f029e0dfc9e99011119e124c45d80a52d420582052d3f3175202540e689c9205d008e01180111c29008e02a837f2d420044aa7886b0b4d002e00896c2800f002c41081030226001c82487650d0e41bc01140078032015408180072e862c9cbd2809904b609bc08580a50fe225fc46593d3029d044e005805505ca040c58f80072e86013c00d87c90fda25fc46588dd0226241409f93d302ca19fc3b141138f921fb44c488f5130a253c4bf89591196002c02a82e50206006458f86350e86001c00d809904b64f4c1cd899d268e1e94089874d0e461c2439084b30e0d044e41094f326ce1e4a081c74300aa001cba182e5059e57ec03c865d2c6255ec06589970f921b3c3f6897f11ba256407ac68928c1032e3b2963c80170154003974300360b9400587ed0fe21f2405280cb059e265c80483e501e9029630387e91e12183c26683e50cf6020425495ef2865002e02a80072e86006c4bf89851196237442580a5001618d40818113133a0b2c0b141038c6a006402a82e50e3a1fa40d9899f1e760dfc9e993db05965f9c201825b024206540f5810308325b5cb4c8903034217bc3198889278a1c6408f92fd14be486a08fc7e12bae2074400868d03b6075c65f83e5053e487a089c01900aa1c744c488f5130a212c00397430fc214cc08996792d9a0b2c8ec874d2c7a383a005c01b00aa0b9433982cf12da17ec00596791a8e265a052c98911ea2614425897f116e015400397430fc2006c1728019023e19cc167896d2c621f0c80485fb1dc659e497184b90db2110c400874d0aea082c20c955107aa207484682c91a9e2d7c3df80950149047e4bf88dd00aa001cba187e105ca006431a811f02c6044c4cf8f3b0c3a0494a3090090c92410c20c85ed282d058e4c2884b12fe2374465801b003206cc4ce93c927b65384a3081eb02060684446846d08560cb418f8782823f01541728985109625fc4ac88cb2e86006c1648125023e267448293d30e8e096c17396290f061d3430196f10bc9049679d863b0c39047e1648089131223d44c2884b00aa00640d9834f03163b8cb3c92e30972110cc19832d01d2154c0f28b492729001e02787e100aa0b9400c9527011e001c24d8b1f28164f3430887f11dc6044c1649832800f013c00c80552a4e22d404787e10596001c9e6811304221fc2089c34f12fe26144c48ee3116e212c47a87ff10022d7cb3c92e30972110c04a874d0aea082c20c81d922822072003c04f022625fc4c48959000d044e027952700321fb43f887c903de51f408f811a800f238c47a801900aa549c45a82cb0c6a023c0d981130832110c2228403080e) (q (ReplayFast.packedGroup 6 0x235c1c3810b0cee208c1de809900261e140278c750ef21c0434a93250a6214b404d87af0c8a3574b9081df015606cc0d1813929521c0c11e829d03f621c4910905d063a084c9c982948157004c20b82e5060207ec37181b705a6411a04dc01918ea1de433b88232902235c0ed9172813305d400c403b9d4a35ea00cc165196e006433b81651af6072c25288d7105249246ae81ff1121006600c81651af6072c33b803b019e02643bd8585036102660b28cb6807700640b28d7b11ae049401d88d7003205946bd8ea9019a18bc1c3848903861d34085867701e602643da87e1101e191c8b985112a7202d400f809b030e268c2cf852d00264404756802b0582046c05584bb04b620f478940b58c5e026c0c3968d0169026646b81651af602646ae40f382ca35ec0e580f2807700640b28d7b0396235c33b8c7f007603ce3d9872b039900ee00c867711ae070c0b296591af6033431783870912042c01d887b1156057c3da864718fe18bc29881dd082a026c0c380b58b3e14447548387009e1d340f691010a5a004c160802b2aae096c00f81d9023620f425d8f12813714441c3874d031203dc0f691010a5a004caab801f2fc2073a01dc0190cee235c0e181651af63aa406683870396042c411880f0682035483f80f701e6201409e82c52432062200cc67711d21ed432387b302ca35ec46b803b2cb20064296851f0a5e069200cc6771046206c08588e90f6a45cc0ff81c302ca00ec231833d070a55340d980cd0c5e54cc4c595390c8e137c3d9933f0d2a18d400f809b03ba201c3988013005648e48ad8b3103e207bc05a8018813719dc47487b50c8e14c46bd403b82ca033431781c30cee208c40d8385021623a43da91732a6607fc4c595390c8e137c3d9933f009e35ec31a84632a9a0cf40d7801f0a5a026c298803a81371ed43d58d7b07fa033201dc695100e105c39882e5002600ac91c915b166207bc49b886103e202d401d809b007e45420f8c273224906be0b2867711d21ed432387b3035e35ea0f7c66d0cd612dc2af92c4839719dc2b0856715c1070e0e589a3039605946bd867710464ea42c681cd0f6a45cc0e1881b03fe54720e1c1651af619dc2c6804f019a072c0be9569297e06c419f817f0385073604c877b11d1072e0b280cd1af607343da87ab22e6072c1fe41eb9ee2078680584e7200107360b28d7b013219dc411881911ae07340edc1ff1ab907360b280990cee192c65b8523075d070e43182bc82cb059443d83850cee437446b822b0a4e3a920b2c10b1612059408588d70cee208c0e192491156206ca4487b50e9a191c8b985112a7207d411a81ed220207340ed8575002600acbf080130ff6371c6db89dc83b714b435b948909be060424741d99eaa126c6618f4d0eda39f20e6c6772492042c411881b11561ed48b981f511ae07b4009864722025224a9c85110e9a1aec0e6801f039e0614bf041cf80561fec6e38d9d00422d0424841cd904619dc31786ba8387042c21e81f9021624d40e141c7830611f20e1c1f9021623a43da91732a66070c19e898b11d21ed48b986770c8e137c3d987ab267e013c0b2810b104608ac3d181c70302060c35d81cd134a004c49c802a839b105cb9041c7805a071c35b852d04ed071e41186bb0c5e007c7af8b24838723a43da81c282cb042c115804f1046059489f41af8a5a555a0d2d5ad0df9042e11b81a50cee208c08581af1035042e33b8ab5021606948d6836e836319dc4d193a90ef5042e0858d7b0cee235c3c580fd1d522c044d18064821735ec33b882303624b4c455881b066a03f408541b1834a19dc0d7cab5235906960d2858d1af5069606882310955068e0d988230cee0c043a59305229a230483a8099212506869388f32832b57e4316800682cb041420b4163823e001a0b0c3ff000d053e3298c0c827f196c76e413d82fe0f9487141258b52377a08fc1250b3a35ec25e93a914ce047c3a0882d0b7504962ce8223046a20b4afa8a671bbd047e2ce87410279046e932922d232647ec94d904f2155044e2ce800682171ed41f640b581b603748ef40699a265c2c003810b00d2180c36c97fb067628ac0898cf3016a334c4d185070ee6087a089c10b0e8e1f0c97f93e8816b01a429180b502161b64bfd82c91386338205ac10b1a261864b6591e10b6101a668980690c325b2c30685b11a425b4c2fe801280d3042c3a387c31a2601a400993e925fe4f2a034d3e90fe225fc4ac88dd19c2126c0858d130166310c16580691a4226f428887270f4a195c20498431a6d01a6670849b021602cc62182cb0fe225fc4ac88dd1a26195c69b811b0a2247846818113016a03e433b80691a85046e39281138e9a0e12085cd13144e28a469e81131a4218342d787cb138225fc4be894712b20bf431a93e90236126c08586c9132a0edc24f8497108a310c1218ce1059649c41c496af0e4d046ea008d3705fa34f40738a2b01f243742908524822728ac69e94011a6e044c95585b08227344c30c87f112fe251cae18b1905f9042eab9849a820f0ffc24d41038b3e4dba07cc823000d018620a80a700c22b3a013c7c909421c2200bc0270122005c04982890e7e1cd207ac02f003a0a22072c0e32a7600dc4c840cb81d22462058c099043d0296a1c84391031026633b88e9068222aa047d44b278d) (ReplayFast.packedGroup 6 0x1fc0438d270002178c0034087809e193c5c5865b1a1101fe027933b1a5e33ec6748087069e30ec5128d2701ce02240278a251a4e01fc6949311033e2614249884b1a82108203fc089009e2854151807f0ea6001a044c04f144a349c50a825b293a34a407396c92f76231424d95550c0e063c9be84cf02b9021e99d804f19f634bc04387cd0f961f246658d171a524df415187bb2ce9021e018804f267634bc3f6898911ea2d64553855319d2283c224844301d2079419686a512310216018834f2c824b8c25c8d49077603a42bc836c8107020c17582ed1fbd020e7e182e91f8901262d487450142068a018c1cf009225fc04187ed0f9218fcbdd80308107073c0418a31009225fc0424083809225fc0e78083010b1f343f640838062073c0438089009e27f4889825b01ce27dc52b4049827a0122018c0310106537c4ad89810135020e0e78085169a022c04187f08117073c30b8afc810b059c4bf80848107059c4bf4031806218fc04d897f12b22374027808b011203cc36787268063026c4bf88dd009e07bc0e78031087e004c0458089010654fcb1e8ff1050209bc89e924d214a46d2041c255039e00c421f80130726020c0458089020e0f0c7f895ad1522121c92641078112490204dc007010b073c3f8818f0c0e020c94c4031839e00c43f681cf0f9218fc01881df010a1fc404d96f5031d026e0ef8a47000d02160e787cd027a29243298a3e8063077c4bf88dd0062021404d804f11ba07bc0e7800111ba2564a6f94e501e5012602788dd204a041c8198048820f237453990332049026e0e787e9151a40cc0d44085810a013c4bf88dd2066073c3f48163022d02160b18a8c8093194c53c403192fe23740ef81cf00620004024818d03e101260e7800112fe2374043809b0092295c4f896fb150101264ac80892c8a18fc3a391b100924b1c46588b7010a041c4ed4085810a0224179409b92fe026c0b3c04f11ba03ca083d2cf13a9026e04d804f0391026e0e7800112fe2374819809b027a29e204dc6530caa1cf457887c302ce26d2018c1cf12fe25640ef809b29be00c40039743009e041a018c97f03be026c46e81f512fe00c446e903314e6001c46e90330ca60762018c97f0136251c01881c99412194c09e8a1281e7126c8198a888063020c043808b010a1f1452d83d907162954beb827104b654a4378863f0d8a1f943df8031237a44240e480f280631f943e2973b091a00c20fac6eb010e021404489df2066275452d83d914aa5f5c38690fb235e574c0e489688137013c4bf81f503f6026c4bf81f512fe23748198221151107ee4ac81cf0112437c5578d470c7d07d646e81f1809e07be81a8a1a83bf07bc4bf88dd03bd07be0e780830fe21fb430387cb15424a640f78aa883bf013c0ef41ef8c2e2a720efca01206629a20edca7b000d073e99d8007039e006459d41cfa676073a0ecc01914f1073e3298b0a839b013c67241cb9f3a3e5c3bf8fa283871d0c9ea41b7a1b60ad4264417588660f7c7d2407982ea1f7c72980790eea1d6a0d8c21d241506ae358971507dd06a60278116831f001c00c80070356063c74795df2aa6183476a418f835606c432981a9000e181c11595cd036e063c28a80b32e52208c32786c300265c8c1e98575069e440c5ac87cb024a3b2a0dbc0072e0e06a20d8c653000e1fa477595df0fed06ae0d480070fd20bdc0d587f72096126cba181b10ca632443a580a70b2e5bdc53f41b19e06183476c41ab800e06ac2e78653161e55ca0d7c3e5010215220d5c6eb0352001c0278823035606bc30996eb003d06be6839743190d06ae17b87e1000e4374411804f0352181c83181ab092655cc3e58d07001a34fa0d5c0a70e964fb4bd98fb90d6632720d4c007027a06ac0d7860d0f96184c0ce81a92ae6124cb7c41ab827a06ac0d7c8871d8906ae09e80070c260674aef830c835357dc76c41a58032066411341a3a2b215120a9c8230d06054c25e41799bbe035440b83330f2d05d606080c70ee601e2064c415019105963d087ec82bf1f340a2c9810fd904f600c8006816b1d7405a41398e7e0c52092d1b10c45046e1f28502804713cc011411780d2352a085c76f2a9103ce3d781aa81c3138413a40cf8fa60512066cd2526ce0a3205ac7d7104e2c5c39c92c281631fb44bf8985116e212c055d2d90d3259e204dc2210935026693895a12ef100eea9e8d6a803319dc4118019077a042c01d8175002500ee00c8c750ef219dc4119481274e235c04c917303fe357401d40998f0a042c04c801918ea19dc4119481274e1f7446b80ab01364bd41808ea502ea35eca1c81ff0c9614c4860409b8f5e026c027810b0cee208c00c948118ea4e9c3ee88d7082e3a940ba8d7b28725c8458240ab8b7a1ebc04d81a901321e14027801918ea1de433b88232902364c3ee810b11ae06143178117030e1ad46ae81ff0c9614c42969721082e038423f83008137026400c87dd11ae4e9c05892db1b26042c33b809b043614c4871409b8032235c96d867718ea1de4411809b29010266027801918ea1de433b88232902235cab480990156192c0ff80b51aba4b6a05ad3e510c659ca055c0191b2605e46bd852d2bce026633b801918ea1de441194811b26235c0bc8d7b0132026e0ed864a813300646c981791af618bc00f817f02fa))) (q (ReplayFast.packedGroup 6 0x39c7204015800e29ec08f8e4118ce013c672803b1c92005472186c72786357c31292fb1c76232480680191c7900ee02785131c81005602780b51c92001c08f8e4119ca00ec00a8013035a25fc133917f18cd00ee05a8e49000e047c7208ce503b6319c133897f26ea1d9482487dd2e02053401d40b5800e02d40278e4519ca4f0c6af837d023e3904b508a7b18cd06be34890a72c1505363f881af031e5eec0da87ed0fe206bc0c787c90f960eb42c780bf1d961864208814d2a1906d63f687f1035e1f243e581b529fe3c2a0dac1b50fe206bc78487f1035e1fa4bff41b5836a1fb43e581af0fe2063c02787c92f7634720dac7f1035e063cbdd87f1035e1fb43e487cb0f421e740da839d119e252c37785cf1d9506d62e88eca835f001c1aa80070fda1f243f886070d2a0064202865315f24a620d6c0070fe2181c0d6867d22c106b60c7875f0e721e3c123858e82b74fbc810843307c21be40ad88d90ae2442c403979f26e6100452f91010e6906a6224844305ea079418c4165a59e04543298d50823b0b9408e824d0fc21b6444987c305020594ad68d4f2aea3fbc06f4165805a224c30f411d84b605944b387290e9a59e4a3587750fc215b436c873b11261f0c137828104421bdc4ec83932e761efc7f7811d0a6a001c0fe821f03a905969a4898102ca0e6a0d3c00713161d34a448419034e39240d4875f035906a6724804f1a2a0b940d48eef023e06b635c8efa83533be43648df70dca1ab20d3cb0d000e0d940278d15000e291c6c7837d13161d34a4484191bee20941728b0d1df21b949eb86cf005645f4b3b41a59a2a1db472441a38f860e8a088c1112ea100c60189394834300c49f84073806201ca0ccc0310bb906360188842831700c441b41678062243a09fc03112ed033601888be81671aac003408784c644ac967406180c2021c0598f350b625bbc79186571db502ce0598163048902ce3a18061010e058c00f8195167a49b441080070b464fac17c821f1396089c25e8bde810f021c05980cd0b8e3d64c0a40cd8166021c2e38f590166021c7bf85c68167021c2d880b3019a3c8c2e18b3922f103360598b390bc502ce0008f290c9e304432d8eda810f013c059801f027e1d0c2cc8087142a33a469392a3036a34a43f0876b262225fc4c488f5019a126ca758312810f20840b3818b2e8606ec043418b9daa196c6054167836a001c3b587e10e861664a0990dd15a6227c0d280d4827f013c6968e091cbe2ce40448edb0cb630440d386170c1a3c8c1c38f048167013c0598d2d1c1216c48d88f2d0f921fb44bf88cb27a6096c074800681671d1c05998270b320854936819923ed02ce08f9302811334b465497431e5101860448061144a02cc04d8e9d0cb22f7208ad2cf05a103a641187c313ee1bb43dd87b30db6478491596128137208c08240618112026c030807f003e001c07488232072096c3a5859701ce504c3f081af07b5041e05f80c1013903a67018b2b1cb24aac76a8eff0cb618340d38c0a80c301fc8d9818d020e03a4a41840d022a096c6d087cd23da1fb4090897f11ba0184029411586c640e459586f91b41041e70180e9a906000204dc09b26763a9cb69800681374cec753808900fe026c730811504b6382c074813305f103a609f8e61022a096c7058121020e0b240b3873f062e029c0748c1282cf2cf41a28369225e36a42c78f250cb2304c0aec06111b643ba083d0831e561cfcbef802b020e40dc2ea8edc827f03a418041078e7e382c59e8945129a251c9df88f512ca041c18892b9068a0da46d484490f0e163c3528f24822b05748418f2b0e3a398417288cf1192252c46993bf2a5200acbdd97311b523c1c70587d3307d026e99d8ea7011201fc799809b1e5604543648edd0cb6304c053813f02bb4f4c705413f919e252c3798841000d045699d8ea7167a096c08a82f913f60cbc0a68006822b4cec12d8acf05f1041e20a82f8813702cc17c40898112026a065d43b25b102c64cc801281374cec03f80b10136032c6558f2b1c163984131837f069e2b2408a95fd1b523cccbdd802a81374cec03f80b1019604fcba18e59069e026c79387dd031610140838f1c8137380c5948e5900fe026c76a413f9946317c09f80e713da14ac003413f994e03ce6448007161e2b5a065d6d704b6032c6558e0b1cc20d3c08a89991e65032e12d80f30196317a079c0f3133237341a780130fc2062c2028007020f3db43f640f384b6032e9e988d113121fb4587800681634cec03f8ea7003e31ec7168ddd069e032c12d81151d4602c40c58404819701fc99d8ea7003e0d3c5638e8101363fc4750409b80620dfc3e493690cae21245538b590ba2107c20e875501964892044c07f26760224c0a864f003d0226044864f013604fc60940e982563b7204dc0892dae096c412877d06c6026c3f093ef086640841ef8221012e06b4939924114be470c21692208137022c4688989044a2c3c3f6408ba7a60d8c6a940898112022c59591791816121432c8f1c81170a2cb4b8f1c811302240008da906fa32ac131882525f657f446788c9005625549df87dd12023ccc04c8e0a811302244f6974316790226810874d22f202246558e0b04c60dfc9e995fd119e00ac4aa96f503410226ba1808796e2196c644407fa676013c6978a1519f6) (q (ReplayFast.packedGroup 6 0x1f7c3e387ed12fe261445b88cb109602ac0d9807d04b603a4056407d80fa4f4c0b240ad8fda262447a897f11ba1c7437580ad0162363464980bb1be902c63f6898911ea26144258041147636046258d6f0c260212020c7ed12fa234c4bf88cb016230dcb948c5d26b2270ca608041057d02c63f6898911ea25f49a58985109625fc46e80bb09724b8c1e98cd91bd637a46ec857f213e09842d984bb271617aa056cd891be202ec64740ab800e016c000913f009e01e420b407d986e02ac08b4079800e026c02d406580320be202dc007104600643ea87ab00b6019483182f880cb1f543ee805b0056001c00c8edd0fc2363c3ef8ed1009e345477786c7201a2324995405b80021f84009800710461f7c3d987ab009e44dc073899b00b6181c28a92a12dd21694191822b03da0354aa882d5082d016e3f0800101ce013c6868d8700761f1c3f79277213e25fc4c488dd11ea37bc27e841b01762fc402d8c8c802b1b1c3678f4c8003000441281050029014e4e7954b2e71005600a8001137e001c41289332cee19f4a44844f2b150056003800100fa014c36b89bf00f21d1c327813d104a047c4998065002a10d4226844f0896357436096f7008e425a00ac001023e01f402986d700f201944df8015104a00a423a407d80f2005400088250866058c09280b1277a490a029c0011ffa0004327874700f2014c00a8007009e068c4df87472cba1f0c41283f7046e02b401680b503120ab403e82b72c760dbc03284350da502d6027824f023102c603c8001027a20940b182910a8501e60008221000227dc000826f00f1014602881b880f300043a386d905b21474449801500f2001c0a180010db21d1c05a82d880f3000403c869b11261704ad640798002224c36c80150f86013c3df8395016201e41fb823300fa0442058c0010db21d1c16c80b1016b000409e801501be1ca4409851d1126001c34184748163005400087c30db2013c3df87472cba093c16c851d11261fa47298ab50c664dca057c10d0325014e0b18000802b001c11b80010e8e1ecc37b8007137e014c1b78001000e02bc4128933137e014c3a387c304da0adc22c84a72b5a13443418014815f00043d98ffc814f209436086810535014e4128435086e20449ad4029903215cc40b4001800e00041188847081e209401480bd01a210dc0d88683097a2c04729881b297e1eac4cd4029800208c409e88250916211c21a8d5d06f6450c04f95f0800302d40b0813d014e014c05780a7000200a409e88250fc210cc14892430a860314314815a815f453c01440a78052453c00080b527de10cc81086430685000609e80a708660002053c825290202bc10286831446029a057c7dd104a205c09e89bf270e00049dc80ae805304f407c813d0002001c21987e1005220942428093018a50f41ff9242805302c405a8485016a02c452393a70052135c0ba40f9a906000205ac13d0003000418640b1827a014c09e80af8fb210cc511933102e9029e09e80538002014a013c12d213d00560a88209021e0622008c04f00220654672818b1c92001c00a903904b609946e580f9004e390c151818b1c9205344bf88cb178e048c46e894727b606f408d83e529c238a491086cb015d005600a8e4701f2062c724814d130a212c4bf88cb0022029c2498d4104b606b2053c011014e105407c818b1c9205344bf88dd128e009c7218a9f0dea570412d8e45159e04e408582c9043e372c97794e0802303e400880b11c82319c7249743039902c607c818b1c9205344bf88cb004e390c6e5804f016a3fc2013c0f901620054723819b18ce009c0278ce50e9a0424720874f1c8a1ca436c80f90fc21f0c54f811d2bb2180c2f687bf000e262cb5480de816300447244027831639243e480151c8e03e40c58e49029a261442587810aea013c67287e1021239043e18a9f004e1b143d286cf1c8a1cec0588c67023a4da437e8007024217b441180190b1e1efc0fe80bf018208bc04f89cb0c8207520c5c01101f1009e0278ce50212390407c83b5002a391c54c8a9f029a009c553897f130a0c74465894f10961c1c3c085750336319c22f8293114a06d412d826105ce5b5c86f8e291c8a4e7c25a8e3b0316001c33e81231046163c360822f178d06d607c814d12fe232c0278ce5035b4f4c6e5419b821206560588e40821303e41da80151c8e1b1c0278ce5021239240a6949d2e8626144258195004e1e0c3c080eb0e360c749994195809e339407c81091c9205344be87c90d8e1d346e59127000e00644c58bc48213013c6728dcb06fe60dc633800700321aa40fe40f980764cec72440b590fa339201dc0e71c8200ec058c0f9020900ee0e680130fd2039c72080151abe02c47148e470076390c1b1825b2bb2124c63387d10fda25fc36c88b7016a2d6455385790e9a1d5c0038729200a262c1648e3d1c7611545e282f1097613ec42886672c3502d600980e71c8200546af80b11c52391c01d8e4306c6096caec8c6704ba1f443f6897f11964d64020837d130a212c46e897d15320d241a882ed05ce02d42bc8007003238f46e584090c72066c3689126816b1b6439e888f0f021d3482b87290a6a14b496f90f70e0a445a01dd33b1c9200ec0e6933b1c9204246af40b18162392405a80070fe61ecc94840b1816202d60ca8e490077) (ReplayFast.packedGroup 6 0x194c6fa8ef706fe4f4cbf3825b0c7258a40a38ef2810b01243a3806500a205344bf88cb0032000403f93db06fe021404b8061194e32244f686190b9a40ec1c381251949025e000814d00920144032874700fe02141bf89851096007c32989eb1922025c6478a710249025e0a6897f12b2051c31b95b4810b25fc46593d304b625644118019002a3b8c00886531cba489cb148e5a80ff208c00c8015084e3b8c06c40658092007c029c7470f86437400c80150db2224c2c780bf045e027c08180650bda014c09b40658cfa208c449850d212501260a6802710460064000801500a20124032865300223bb47718c8c80cb0534000804f1cb202247718ca280a305340138823003200043f48015009e045c028865300b7143c6744051802a013c50180108093009c000814d12fe262447a8985109625f400f8019002a099c21380490022324c64489eb00a23244364805b291219f420c843914da111410583ae80b7321cae587cb224d01464f5801f0b1e1cf408184932f76067c6474049829a25fc465801904ce109c9ed86530baa03cc0cf8ca72f763292013c0150092227c03c878f004d0126533876b21ba005444f801f1afe0354012c76b21ba00640778226803f208c000801f009e009420b8932804b0064186801f004a05344bf804f00321084133888a804b02dc00c80250619009e39e88230ebe16740e1815306ea05e2012c8231266000400f81908043005401d8ee31911007e00f9137004203fc2c7401f803e00940c7401f803e0096012874b227e01441c3401f904604140108823002a1d2c028801f07620f6cb878439067e505cb7c84a31a9d007e02d80210e960144024802721ba208c00a86df003e01fc042868100ca1b040c281c6810b1d2c41180190ef6035495e881480ff00843a580510092007c411801500b6000400c90dd014a5c3c21c96f7067e0194bb787b106160f94161406583561b0c0c0929280b700843a580511046006400a809721ba086c2c6859f1aba3ee421c8129253e239a028cf8b026901269d388230cd21d2c86e80190ea63574050916b025d009e53380210ed6005444f848121ba006402480d4804302dc00c809b061900560138021000e005400c804f0faa5bf200ac007004e008400c87e1009e005407393a0802b1f1c3ea87dd0f661f7c0038823004200543d5899b014e009c08f87ef131223d44c2884b0032013c0008117020a194c6948a0f19d201fc61d865b0109009e00a871d0042001c41180190fc21f743ef87c70f661eac02d80011336009c375811f00ca01440d980a70156096caec84930fd625fc4c2897d13122374485884b11a64d2c47a865300c202b405880b59cb6392c0f484f70cbe0f1a058c0b11b46313c522808481630df484f83c1025a01d4702808518bd02b66548e091b4e02ec72f40ab8fd625fc46586530229029e3038229157212a437693f9050d01460328027002a1cf4003805b00421f743ef87b3014e181c11484a90dda014414340a78fc2001c00c802100b60004013811f00ca1f743e38d8306fa051493b909f0fde23c44b3825b025625f407488d30782269c0a7888b033a02140fe4065800e026c013c00700b600643f087df01ce554c02d87e1000e0064073961f00b6008430687e1000e00543e3801901ce01944e0898911ea25f4469897f11ba1c7493b8027271e01d64e180bb057e5302032c0010032513a02dc007002a016c449882300ca20343b9877500ea029c3604075802a016c03a861528d501d6003801500ca016c41181050e761ecc39682d913ed019602d801520ae1854003802100321f7c3ea806500b600543d995510592001c41181050e76047c3ea802100321f8403a977d06720dbc3298da91e6a32ac73091351c1501d600a805b20ae1474449800700ea029e11195aa80eb005402d90570a3a1eccaa882c9000e208c0828893023e1f5400c87dd0056008434a87e1097a1b0406a865f1022035c053807503d202b203ac927125622dc46588f5109e194c6d48f35195639841be842925b2033c25c8b5f04c251ba02dc0750faa1f7401580b1003e12ec00a8021000e006434a87e10fbe1cf434e805b01560be40d9822b0d3647ecaad84b124220134bda90ab2a723eb48c940ab80324a9c24c957880b702c43ea87df00421f74015801f00ea001c00a873d0d3a016c3d5899b09760c0409590eb22a901d63ea87df000e0064032802080b7182cb4740158faa1f7c3ee87e1000e008400c80792b1e016c055802b002a1f1c058801f2af2126403a837d061102c6003801900421384056c65300c102ae03c8019009e5bf203cc0010025016e003811f00321f540b4800700321f54010804f2dfa001c00c87d500421f84184800700321f543ef802100b601963298f0680b7001c3ea87dd00560064010805b0e9e55b202dc37d0faa1f74015800700321f7cac787c700b6018479984bb0d15016e3298021800e006402787d50fc21f743ef87c700b6047c03c80ab0056563c68a8ed11b1e3bec1be80651df21b3c4b88951004207447464065800e016c08f87d501563bec03c8c95009e34543f08d8f0f661eac39d806525fe00441a78df729c62b22032c7d501560194003407d8fda25fc4c288b71196212c03e40ab809e01e4000800700b6047c3f0803b0faa004c00c86950fba)))) (q (q (ReplayFast.packedGroup 6 0x1060348f67008a3d7201dd309002e003c7b88feb1f9a3fe480580e3006e00b498a84e100e214ec42a95bd1f1100b67b88037001e3fac18f8fc103ca00b42aa852d201d00b67b8800f1fd6038c0d04017801e1f0c3d687ab0ffa200c3e28ff5005a0164013852d055600ec00b81d30e6a0b9416a900b201e3dc47f58fdb00c61554071831d008220647fc8c7d1f82079422080cc80833fd401682ab0f561eb402c80270e2e00043e0802b27ea1f143e1803b002e14b440181d30e6a3dc417f8f891fb6003c7f5831d2016403c2aa88131f0e406c7e081e72c3500ee3fe8ff5005a0aac3d587ad00b2009c38b87c1000200ac9fa85670ef60d0440c80bf20163dc402a801f0b5613b41d4402d80aa007c0f58ff5003e40047b8814b20321eb43d587fd055600b43899537102900b601c81731f4e003c7f58fdb063a038c02e88050ffa200cbcc818522ae248c0058fc11ff2214c08081e3102621e40b3901b12de155c2ec9325201d009e3e184ff285d007618e82970cc9003e0258f71001e009c3d687ab1006010434e8065088e01940078041004e200c265939b264a014497987c5007615042b191f928be00b400e814106d621b403687ab0ffa088c0ab80af00b62052032c00f0082009c401932509964e6c2a0945f005a1ebc02892f305f657441828069003a1f140a084710d3a1c0440287fd0e1e3f6c0058fb108463f8a028c041001e009c401932509964e6c2a0945f012a1f0c3e280f500c901060368041001e007c0f085950a760b4c7c44041801e007c01387c30f5a1eac3e282e5008203d415b955b055258ec26d81ea80830b94020805100963dc4032c00f004e0194a2f801d09ba462407e801f0f8201a40a590190c661aac35b8f8920363f04054859d03ce06cc8e7806680d300e401b8fc680cb012c007801f1f1214ec0f5405180823e24007801f009601442ca405b8d5e41ca028c00f004e200c992939b0a81010602082e500a2025400780271006132c8054051801e007c02d84e700a2400202dc04b1ee101460078eb32ef501067e682eb1fc500ee00787c3100604d2007cff5001e024440187ad01261cd4402808d09c21f0c3e082af05760ad47ed8f711fc63e247e684c90bee0bac04789f3076a0bda009c1c10015003e0138081001e001c06880c101a6164431784c509d64742007c00f0f5a1eac3d88803000e51a43178e31007601040ac949f114e5024a0b80128083001c3fe91f904465ba201dc0070c5e38c4a34800f0ffa1f0401d835b23f2088c9d884e280771eac3fe85288053455c7cc4027805201043d687ab00a2009c2688041004e0dc41b080c30f561ff40e240278082016c013803b10064a8a013c0270082338c0ac8065261e019c439800680cb1eb43d5806480cf056467187ad0f5603f4754976306f1009e02080270ffa016c7f38067040e080c3d587af0bfe07fc0fc85d9100a1ff44018fc11f623e9c0a48ff526520aec0bf88591ee224540054067a2fa47e2013cff500821eb43d587fd055e0ad438b802709aa582c8fc406581a601aa02dc0410f620a8cb3a405189aa1c5a020c04100a20e1c00340518f5a200c0488093018a031c4c987351fc6403c3bd901d0e3e2bfc3298b3480830104025c2bb1fe9012680a8f710092007a020c0410f16012a01dc7ad15de004c01d404ba73a001a024c595288e13c48004041800200ec1ba856923a6200c3fe93eb0f561ebc90481792d5606bc314944701c2007a01dc36b0f861f043e290c5145a3f32014c2af1fe9009e40288030992338a010c12102b9007e99d8001000e3a3432980191d4d00060038001002a006400f80270042105451c803b00924374020804b00a2041c014841908720354340805a8053105451c80411046005440b80290c8601ea02dc3af0416194c58e801080a3437441180190cd24e9c04e4049803e008420a8a39070e007c010882300f20324b0397071fea039c1f98515203100ee00f8021009200ea025c6072532063a024c3e5104617a2020d0dd0032041c2c7403b80320184270801f1046008420a80790e7e03247fa81b7070e3a3c1f990188043007c00c8001002a012401d8b0f00821fb4028802100b6012c03280e7194501960008019161e1fb441197431dc6396202dc8230032013c02d40218002006401d8049161e01043f688230041014641180191ac63b8c627404b8032018430c807900022c3c3f6897f1196022c12d95d909261bac4c488f512fa234c46e871d23da04b40258c5f00ea31aa025c89312fa4d2c4c2890b003201844118ee3070e019c05a4041804e012401d8001009e00640308b0f00f21c740348da701123b6c72f8ca906c64e44375861904c225fc4be89891c12237446988f500e900ee00f96ff0082194c0138001009e1fa4530804900f2006401d8df500963634649815f11be23c405d807c80830144329804b0dd60124000803b0fd2013c03c871d004e007c0d9882300321a5400a87ed00fa25fc4be8ee300fe096c46e88d3189603a4020983e80a301243e587cd0ca63602025c049004e208c0008015009e00ec02587cb00a232347748eec80a30124073404b990e341cba18ec8809305344bf88cb004e0064024805100ca1d1c042804b012e3b6c7048f3127b60dfc9e985cd04b658a40a38f2c812f05344bf88dd1196) (q (ReplayFast.packedGroup 6 0x4c7fa8003100a1ff4401817b00163fd4001801b1006003c4028005062e0c3c0768187005e1ff480c80230d7e4a84004401b8572000a002c0031fea05ec0c3802f003e00043e187c1000a006c65e8c95093200a400e901880531ff47cd8e83000d006e01780031fea05ec4028005008e075c1fb83e50002003c00d8f911f2e3e3c01682e708823e54a998f98803700bc0018ff502f62014002804703ae0fdc1f28187003e00043a687c30f821f147e6802d0036001c00e95cd1dde069477d401b801e3fa401482e72a663f82002c0031fea05ec0b78187005e007c00088050f82077401a801b006e00147d98f771f9606fc47e800c800b20140018ff502f600bc0ee8001000a061c0b78035003e1f043e2826307ca0fdc68a8b9719ea3dcca99801d005100de0078f911f2e0bb48644035803e000c3e187ab0f821f143d78cbd192a166c24c8f9f1f36182c026942f0c02327a017cff50302000a014c00f1fee3fa42208fbc804f000c3e1980080270204001c0030226004a011c7c10c1e1764006401d8c160032009c003001e174a001c007005e009c0b5818502ee00747b88003002647440148001004500a600785931f26072c7c688130051008e00980231ee200bc01381850d2a003c2c9807710b224bc80c85d10c41009e0098023003e001c3fe9426803b003c00182c5001e004c7b88593004e000c0118037006a0c7403b885b118e0d5c000801c806b003c2c98fd51f6a00ec01a803900663e4c7e88f7902fe14d403b8fd71fa62174353854d290d00ee038885b10ba231c48e89750aa23f3c7ec88131fba0c842a9858706b208340394037801e000c16080370026000c7ea802f001e3dc42c980230f8205dc0c280771f263f5c42e800d123a176478d86950b1100de00780131ee2164c0118027063a00dc1ab93ab118500de01380231ee200bc3e187c50f82045c12d801d06c65d0c1f28db8803b1f043e281170f863d3c01b803b0cca0074429808711fe1b340aa403b806a00e484840378f861f047a787c5022e1b1c04383e51b8d00be00780030589008e7b88013202a010c001803a800b1f0c3e081311ddd000e00990150082000c1729043001e3fac7e682e71fc5000e0178041001e004c7b8859300061ff4011843f07be4b7c7f58fcd1fc600dc18d81f71186215c038800509c2165431e9000804700bc001802307ca4b7a011c041001e004c7b8859300063fac7e68fe3004613842ca804927464074457900e8047003c00180411fd63f8c18d8f711f9a00dc00985930f561ff4a5180e510a61c7483888ad0efe008c80e829f078a467a011c00f0f561ff47f58fcd1fc654ec011871d203a0cfc8158196805f010400782c6805b1f0c3e087c5008a39ca001cf71001e004c00180270e0220144019015007a4074387900b0b2a00bc7fa82ab005900f63d687ab0e9a00f43884003804e004c7b880030e1e405480e803d807a3f34020c2ab1fe900f63bf832100461384278900127364a947c44023806e1f043e2877f022e0c843e190710cca098c42e8eed123a195c2c34003801e004c7b88593053a009c38087c30f8a405480594e70b2a00bc2a7874d092640f40018fcd006e19944298855107e226c260900f0a6a008c7f190f501ca2504134402f8b2a142400f402d862e3f3429a80370cca403ca0d93fe804f003c7f540238e5a15f200dc00f01063df47bb82e71ef5005e3d587fd1029004e0038597002e004c7b88fcd2032009c0284013802600b47b88023002e003c7f58fcd1f820b1c80e81730642157c09f8fa68027004c7b88017001e0f142b3801f001e3fac7e682c1005e078429d801b1f1100be387905b005e1362016c0b32035004e0098f70804705b401e4013805a008c00b800f058e06140078feb1ff200dc40287fd10063f040f2844102fe004c037403d8f8203ec98a86b70b5618cc2b18126805b005c7e64023802e3f347b88041201600dc0118041007a40642708701001e1eb43d580551fd63fe438b94e701c60c7c016833f00e2012c07d8853203620fc75a84c1201d0156020850b0079012e0f98054807b010400b801f0096406400f800f00a23d847b28f69063e018c2728f670a5a14ec7b58f570aaa00f406e82ed121207940f98f5b262a3dba028c01f001e13cc2768ffb1fca14ec00d8f8080973d747e484ed1f9501060118017001e1f047b88feb1f9a3fe480c80e3006e009c27084ff099e01c442c885b112a231c2cb84cd2a020b0402582a1150e3f0463e8040804f158c40287fd1006007c0a596c7004e176402b800d0015008e00b800f0046001c7b88feb1f9a3fe480d80e3063e00dc0f98597003e014480c805502964c2480540518b2e003c7f58f71002e3f3418f88030d6e3f04028869d274617d48078fa70aae04fa028cfc11ee2005c7e68037201600b4028405589da156c0394041801e3dc47f58fcd1ff2406c80e80e3006e0c7c0f9855f00e500ee00782c08047008c35980068047003c7f58f71002e3f340718ff9007640040208fc100a2008c42d88c700aa0b02011c07100461384a9b901880ab003c7f58ff912d650d47f182e5208501460f2800f1fd60c7c071900b03c201c4039885b0aba1554463901d201e25ac4ab8fe28097038c3e187c10f8a079422094352962085c00881b30c2e04ec022c26319e9) (ReplayFast.packedGroup 4 0x4372402980020be2013c0011a2900960008d8e8047000464a4021800237da00ec0011df5006e0008b06802f001c00080192b01004e1a58660801f04f41e5400b800e0064005400580320012001c0031cad003600190628017194c002d33b00020012004c021026500160038003002a001459e88230456002479a87430b3a227c9d492ff02a605e405f8227004a02e2004c0031046382c002906319562cf41c3958f1e0e3b740278d2f00c200246d4828f1cc2002c79580531e660494881802a8017126488840098006208c705800520c632ac0278d2f0fa60024730840f0c9e266c79596b71e6500261a7841b202644bcb1784431e660b2479588f32c721ca2002c00126760be2001c00301020024303800500061f0c3d587c10f5e3fd4005804d096250bc0b783d529ce1804159818f27ea00aa005cff50006003c0bd801f001200143d687ab100a1ff4401900100161394006900b0bb2004c26e400f9fea001400187ad0f56003c00b801385661c4a007c01f0012402c27490148013002400181712031002680c8009000a000c00787fd10061e4c00d8013000a003c40187fd000620143e0901d1f4e3fac80a83210aa6017c3bf80eb030605f47e0800b03c604040c689b90331006e07b86ab0a09005e013880327461502004c017000b))) (q (ReplayFast.packedGroup 3 0x5bfc411822b2dd2006c008800d0026008c1a780cb09720bd40d48443059200ac06d803f0066107cbef8031005a00a400f4009804a096c00580110012008c017826307ca000409296d70d3a00b4941400380060072012c003004a0076005801c804b0084007800b0022009420d80a300460d3c89a962f005600d4000402180160082007c04f000b001c0078004806b16e4a2e401f89f2007a014c579003d006600380190051009e13193d3119e23244aa93bf06fe0262001c003000d003e32980268007000c2ce8a670e8626bc00c8821002a227c0a985e702f203c4a1140018002003a017c001034d00b600083ea8057) (q (ReplayFast.packedGroup 1 0x1a000c0190042005400187ff0e7a1d2c3a38017001e0004013800b0045000e027800500124f4c46588ef119e242c45d837f000606cc003800b0d2a) (ReplayFast.packedGroup 0 0xe287c00c800107e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39642 : (runProg 6 (evenMask 217) (s39642,get4 s39642 0) p39642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h76 h84 h93 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39642 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z3203 126),(R (R Z6622 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),Z4263,(R (R Z7484 u52 52) u116 116),(R u71 Z746 71)⟩,⟨Z1464,Z5024,Z1464,Z1464⟩,⟨Z2239,(R Z5559 u93 93),Z2239,Z2239⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3428,Z6833,(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z906 84),(R Z4399 u93 93),(R Z7751 u28 28),(R u84 Z906 84)⟩,⟨(R u65 Z1692 65),Z5253,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2435 127),(R Z5664 u106 106),(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u1 Z389 1),Z3644,(R (R Z6990 u52 52) u116 116),(R u1 Z389 1)⟩,⟨Z1110,(R Z4578 u106 106),Z1110,Z1110⟩,⟨Z1846,Z5359,Z1846,Z1846⟩,⟨Z2613,Z5791,Z2613,Z2613⟩⟩,⟨⟨(R u76 Z589 76),Z3860,(R Z7250 u28 28),(R u76 Z589 76)⟩,⟨(R u57 Z1245 57),(R Z4938 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2052 u38 38),(R Z5464 u106 106),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6074,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u127 (R u126 Z3292 126) 127),Z6715,(R u65 Z26 65)⟩,⟨(R u76 Z790 76),Z4298,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u76 Z790 76)⟩,⟨Z1558,Z5043,Z1558,Z1558⟩,⟨(R Z2268 u12 12),(R Z5578 u93 93),(R Z2268 u12 12),(R Z2268 u12 12)⟩⟩,⟨⟨(R u102 Z289 102),Z3495,(R (R Z6861 u52 52) u116 116),(R u102 Z289 102)⟩,⟨(R u84 Z950 84),Z4435,Z7797,(R u84 Z950 84)⟩,⟨(R Z1734 u38 38),Z5285,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u46 Z2465 46),Z5682,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨Z440,Z3708,(R (R Z7032 u52 52) u116 116),Z440⟩,⟨(R u7 Z1139 7),Z4614,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1903 102),Z5387,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5819,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z621,Z4059,Z7300,Z621⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4958,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u102 Z2072 102),Z5482,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z2941 57),(R (R Z6162 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3325,Z6760,(R u1 Z43 1)⟩,⟨(R u1 Z817 1),(R Z4332 u106 106),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u1 Z817 1)⟩,⟨Z1614,Z5203,Z1614,Z1614⟩,⟨Z2334,(R Z5611 u106 106),Z2334,Z2334⟩⟩,⟨⟨(R u71 Z322 71),Z3546,(R Z6891 u28 28),(R u71 Z322 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4478,(R (R Z7828 u52 52) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1788,Z5305,Z1788,Z1788⟩,⟨(R Z2504 u110 110),Z5703,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R Z491 u106 106),Z3763,(R (R Z7105 u52 52) u116 116),(R Z491 u106 106)⟩,⟨(R u71 Z1175 71),Z4650,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5408,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u126 Z2809 126),Z5845,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u46 Z665 46),Z4094,(R Z7359 u28 28),(R u46 Z665 46)⟩,⟨(R Z1365 u28 28),(R Z4976 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2125 121),Z5501,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6342 u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3373,Z6800,(R u7 (R u1 Z100 1) 7)⟩,⟨Z881,Z4358,Z7708,Z881⟩,⟨Z1650,(R Z5228 u93 93),Z1650,Z1650⟩,⟨Z2402,Z5630,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z339 7),Z3594,Z6934,(R u7 Z339 7)⟩,⟨(R Z1074 u93 93),(R Z4554 u106 106),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1818,(R Z5337 u93 93),Z1818,Z1818⟩,⟨(R u121 Z2547 121),(R Z5769 u106 106),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u76 Z573 76),Z3823,(R (R Z7172 u52 52) u116 116),(R u76 Z573 76)⟩,⟨(R u84 Z1213 84),Z4704,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2007 71),Z5434,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2854,Z5986,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z707 7),(R Z4200 u93 93),(R Z7444 u28 28),(R u7 Z707 7)⟩,⟨(R u76 Z1426 76),Z4996,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2198,(R Z5526 u93 93),Z2198,Z2198⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6478,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6642,(R u1 Z12 1)⟩,⟨Z754,(R Z4275 u106 106),(R (R Z7510 u52 52) u116 116),Z754⟩,⟨(R (R Z1472 u30 30) u61 61),Z5029,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2243,(R Z5563 u93 93),Z2243,Z2243⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3445,(R Z6843 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z915,(R Z4407 u93 93),(R (R (R Z7757 u28 28) u52 52) u116 116),Z915⟩,⟨(R u65 Z1700 65),(R Z5269 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2440,(R Z5668 u106 106),Z2440,Z2440⟩⟩,⟨⟨(R u1 Z398 1),Z3651,(R Z6995 u28 28),(R u1 Z398 1)⟩,⟨Z1119,(R Z4582 u106 106),Z1119,Z1119⟩,⟨(R Z1867 u116 116),(R Z5374 u106 106),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2635 u52 52),Z5796,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u76 Z593 76),Z3864,Z7265,(R u76 Z593 76)⟩,⟨(R u57 Z1254 57),Z4943,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2056 u38 38),(R Z5468 u106 106),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2912,(R (R Z6094 u52 52) u116 116),Z2912,Z2912⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 Z3302 126),(R Z6721 u28 28),(R u65 Z30 65)⟩,⟨(R u76 Z796 76),Z4303,Z7612,(R u76 Z796 76)⟩,⟨(R Z1577 u63 63),Z5049,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u76 Z2277 76),(R Z5588 u106 106),(R u76 Z2277 76),(R u76 Z2277 76)⟩⟩,⟨⟨Z294,Z3503,Z6866,Z294⟩,⟨(R u84 Z997 84),Z4443,Z7804,(R u84 Z997 84)⟩,⟨(R u102 Z1750 102),Z5289,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2479 u64 64),Z5687,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z458,Z3722,(R Z7058 u28 28),Z458⟩,⟨(R u7 Z1146 7),Z4625,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1914,Z5392,Z1914,Z1914⟩,⟨Z2748,Z5825,Z2748,Z2748⟩⟩,⟨⟨(R Z646 u93 93),Z4064,Z7316,(R Z646 u93 93)⟩,⟨Z1331,Z4962,Z1331,Z1331⟩,⟨Z2076,Z5486,Z2076,Z2076⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6234,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3333,Z6772,(R u65 Z63 65)⟩,⟨(R u1 Z827 1),Z4339,(R (R Z7671 u52 52) u116 116),(R u1 Z827 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5210,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5615 u106 106),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z3563,(R (R Z6899 u52 52) u116 116),(R u71 Z327 71)⟩,⟨Z1023,Z4484,(R (R Z7838 u52 52) u116 116),Z1023⟩,⟨Z1794,Z5318,Z1794,Z1794⟩,⟨(R u57 Z2512 57),(R Z5755 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z515 u12 12),Z3778,(R Z7130 u28 28),(R Z515 u12 12)⟩,⟨Z1186,Z4657,Z1186,Z1186⟩,⟨(R (R u102 Z1976 102) u110 110),Z5413,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u126 Z2816 126),Z5855,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z683,Z4100,Z7370,Z683⟩,⟨Z1384,Z4982,Z1384,Z1384⟩,⟨(R u46 Z2137 46),(R Z5509 u93 93),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u57 Z3020 57),Z6374,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3384,Z6811,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z887 u20 20),(R Z4371 u93 93),(R (R Z7725 u52 52) u116 116),(R Z887 u20 20)⟩,⟨Z1655,Z5238,Z1655,Z1655⟩,⟨Z2423,Z5635,Z2423,Z2423⟩⟩,⟨⟨(R u7 Z343 7),Z3611,Z6938,(R u7 Z343 7)⟩,⟨Z1079,(R Z4561 u106 106),Z1079,Z1079⟩,⟨Z1823,Z5344,Z1823,Z1823⟩,⟨Z2556,(R Z5774 u106 106),Z2556,Z2556⟩⟩,⟨⟨(R u76 Z577 76),Z3829,Z7184,(R u76 Z577 76)⟩,⟨(R u84 Z1220 84),(R Z4923 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2016 71),Z5438,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2859 127),Z6002,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4215 u106 106),(R Z7448 u28 28),(R u7 Z716 7)⟩,⟨(R u76 Z1430 76),Z5000,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2210,(R (R Z5542 u93 93) u106 106),Z2210,Z2210⟩,⟨Z3071,Z6518,Z3071,Z3071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u127 Z3256 127),Z6674,(R u1 Z17 1)⟩,⟨(R Z779 u12 12),Z4282,(R (R Z7550 u52 52) u116 116),(R Z779 u12 12)⟩,⟨(R u126 Z1544 126),Z5033,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2248,(R Z5568 u93 93),Z2248,Z2248⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3470,Z6849,(R u71 (R u65 Z232 65) 71)⟩,⟨Z935,(R Z4414 u93 93),(R Z7763 u28 28),Z935⟩,⟨Z1706,(R Z5273 u106 106),Z1706,Z1706⟩,⟨(R u127 Z2446 127),Z5673,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u65 Z421 65),Z3663,Z7005,(R u65 Z421 65)⟩,⟨Z1125,Z4592,Z1125,Z1125⟩,⟨Z1871,(R Z5378 u106 106),Z1871,Z1871⟩,⟨(R Z2660 u116 116),Z5800,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u76 Z597 76),Z3881,Z7274,(R u76 Z597 76)⟩,⟨(R u121 Z1276 121),Z4947,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2061,Z5473,Z2061,Z2061⟩,⟨(R Z2925 u116 116),Z6114,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 Z3306 126),Z6727,(R u65 Z34 65)⟩,⟨Z800,(R Z4315 u93 93),Z7618,Z800⟩,⟨Z1585,Z5193,Z1585,Z1585⟩,⟨(R u76 Z2287 76),Z5592,(R u76 Z2287 76),(R u76 Z2287 76)⟩⟩,⟨⟨(R u7 Z309 7),Z3521,(R (R Z6872 u52 52) u116 116),(R u7 Z309 7)⟩,⟨(R u84 Z1002 84),Z4456,Z7812,(R u84 Z1002 84)⟩,⟨(R Z1762 u106 106),Z5294,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2488,Z5691,Z2488,Z2488⟩⟩,⟨⟨(R Z464 u12 12),Z3738,Z7064,(R Z464 u12 12)⟩,⟨(R u71 Z1161 71),Z4632,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z1954 102),Z5397,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2767 u125 125),Z5832,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z651 u93 93),Z4074,Z7336,(R Z651 u93 93)⟩,⟨Z1339,(R Z4967 u93 93),Z1339,Z1339⟩,⟨(R u57 Z2089 57),Z5491,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2953 121),(R (R Z6286 u52 52) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3341,Z6780,(R u65 Z67 65)⟩,⟨(R u65 Z847 65),Z4343,Z7682,(R u65 Z847 65)⟩,⟨Z1637,Z5215,Z1637,Z1637⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5621,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z3570,Z6917,(R u71 Z331 71)⟩,⟨Z1046,Z4492,(R (R Z7849 u52 52) u116 116),Z1046⟩,⟨Z1803,Z5323,Z1803,Z1803⟩,⟨(R u57 Z2521 57),(R Z5759 u106 106),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u76 Z520 76),Z3786,(R (R Z7150 u52 52) u116 116),(R u76 Z520 76)⟩,⟨Z1198,Z4666,Z1198,Z1198⟩,⟨(R u7 Z1986 7),(R (R Z5421 u93 93) u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2828,Z5864,Z2828,Z2828⟩⟩,⟨⟨Z692,Z4114,Z7384,Z692⟩,⟨Z1390,Z4986,Z1390,Z1390⟩,⟨(R u46 Z2149 46),(R Z5515 u93 93),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3033 57),Z6418,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3412,(R (R Z6816 u52 52) u116 116),(R Z163 u12 12)⟩,⟨Z895,(R (R Z4382 u93 93) u106 106),(R Z7737 u28 28),Z895⟩,⟨Z1659,Z5242,Z1659,Z1659⟩,⟨(R Z2427 u63 63),Z5640,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 Z363 71),Z3616,(R (R Z6944 u52 52) u116 116),(R u71 Z363 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4567 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1831,Z5348,Z1831,Z1831⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5779 u106 106),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u76 Z581 76),Z3835,(R Z7205 u28 28),(R u76 Z581 76)⟩,⟨(R u84 Z1225 84),Z4929,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2022 71),Z5445,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2864,(R (R Z6022 u52 52) u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z723 7),Z4231,(R Z7452 u28 28),(R u7 Z723 7)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5015 u106 106),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2222,(R (R Z5546 u93 93) u106 106),Z2222,Z2222⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6546 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R Z3260 u125 125) 127),(R (R Z6694 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R Z784 u12 12),Z4288,Z7571,(R Z784 u12 12)⟩,⟨Z1553,Z5038,Z1553,Z1553⟩,⟨Z2256,(R Z5573 u93 93),Z2256,Z2256⟩⟩,⟨⟨(R Z269 u38 38),Z3488,Z6857,(R Z269 u38 38)⟩,⟨(R u84 Z944 84),(R Z4429 u106 106),(R (R Z7774 u52 52) u116 116),(R u84 Z944 84)⟩,⟨Z1726,Z5278,Z1726,Z1726⟩,⟨(R u46 Z2458 46),Z5677,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u65 Z428 65),Z3689,Z7018,(R u65 Z428 65)⟩,⟨Z1129,Z4603,Z1129,Z1129⟩,⟨(R u102 Z1898 102),Z5383,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R Z2664 u116 116),Z5812,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z609,Z3947,(R (R Z7288 u52 52) u116 116),Z609⟩,⟨Z1296,Z4953,Z1296,Z1296⟩,⟨(R u102 Z2068 102),Z5477,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R Z2929 u116 116),Z6134,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,Z6733,(R u1 Z39 1)⟩,⟨Z804,Z4324,(R (R Z7630 u52 52) u116 116),Z804⟩,⟨(R u127 Z1597 127),Z5199,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u46 Z2302 46),Z5596,(R u46 Z2302 46),(R u46 Z2302 46)⟩⟩,⟨⟨(R u71 Z318 71),Z3530,(R (R Z6879 u52 52) u116 116),(R u71 Z318 71)⟩,⟨(R u84 Z1010 84),Z4464,Z7819,(R u84 Z1010 84)⟩,⟨Z1771,Z5299,Z1771,Z1771⟩,⟨Z2500,Z5698,Z2500,Z2500⟩⟩,⟨⟨(R u76 Z477 76),Z3754,Z7074,(R u76 Z477 76)⟩,⟨(R u71 Z1169 71),Z4640,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z1962 102),Z5401,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u126 Z2800 126),Z5839,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u46 Z656 46),Z4086,(R Z7353 u28 28),(R u46 Z656 46)⟩,⟨Z1358,(R Z4972 u93 93),Z1358,Z1358⟩,⟨(R u57 Z2102 57),Z5496,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2961 121),Z6326,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3355,Z6788,(R u65 Z71 65)⟩,⟨Z859,Z4348,(R Z7690 u28 28),Z859⟩,⟨Z1643,Z5219,Z1643,Z1643⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5626,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z3579,Z6924,(R u7 Z335 7)⟩,⟨Z1062,Z4502,Z1062,Z1062⟩,⟨Z1814,(R (R Z5330 u93 93) u106 106),Z1814,Z1814⟩,⟨(R u121 Z2538 121),(R Z5764 u106 106),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u76 Z526 76),Z3803,(R (R Z7165 u52 52) u116 116),(R u76 Z526 76)⟩,⟨(R Z1207 u20 20),Z4688,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1993 7),(R Z5427 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2837,Z5962,Z2837,Z2837⟩⟩,⟨⟨(R Z702 u110 110),Z4194,(R (R Z7421 u52 52) u116 116),(R Z702 u110 110)⟩,⟨Z1421,(R Z4992 u106 106),Z1421,Z1421⟩,⟨Z2189,(R (R Z5522 u93 93) u106 106),Z2189,Z2189⟩,⟨(R u121 Z3047 121),Z6438,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3422,Z6825,(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z902 84),(R Z4391 u93 93),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u84 Z902 84)⟩,⟨(R u1 Z1672 1),Z5249,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2431,Z5645,Z2431,Z2431⟩⟩,⟨⟨(R u71 Z368 71),Z3632,(R (R Z6969 u52 52) u116 116),(R u71 Z368 71)⟩,⟨Z1104,(R Z4572 u106 106),Z1104,Z1104⟩,⟨(R Z1841 u52 52),Z5354,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R Z2608 u116 116),(R Z5784 u106 106),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u76 Z585 76),Z3841,(R (R Z7225 u52 52) u116 116),(R u76 Z585 76)⟩,⟨Z1232,Z4933,Z1232,Z1232⟩,⟨Z2036,Z5449,Z2036,Z2036⟩,⟨(R u127 Z2869 127),Z6050,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z739 71),Z4248,Z7469,(R u71 Z739 71)⟩,⟨(R u84 Z1438 84),(R Z5019 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2233,(R Z5551 u93 93),Z2233,Z2233⟩,⟨(R Z3121 u116 116),(R (R Z6594 u52 52) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u126 Z3204 126),Z6630,(R u1 Z6 1)⟩,⟨(R u71 Z748 71),Z4264,(R (R Z7488 u52 52) u116 116),(R u71 Z748 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5025,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2240,(R Z5560 u93 93),Z2240,Z2240⟩⟩,⟨⟨Z194,Z3430,(R (R Z6837 u52 52) u116 116),Z194⟩,⟨Z908,(R Z4402 u93 93),(R (R (R Z7752 u28 28) u52 52) u116 116),Z908⟩,⟨(R u65 Z1694 65),Z5255,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2437 127),(R Z5665 u106 106),(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u1 Z392 1),Z3645,(R Z6992 u28 28),(R u1 Z392 1)⟩,⟨Z1113,(R Z4579 u106 106),Z1113,Z1113⟩,⟨Z1851,Z5360,Z1851,Z1851⟩,⟨Z2629,Z5792,Z2629,Z2629⟩⟩,⟨⟨(R u76 Z590 76),Z3861,(R Z7253 u28 28),(R u76 Z590 76)⟩,⟨(R u57 Z1248 57),Z4939,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2053 u38 38),(R Z5465 u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6078,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 (R u126 Z3293 126) 127),Z6716,(R u65 Z27 65)⟩,⟨(R u76 Z791 76),Z4299,Z7605,(R u76 Z791 76)⟩,⟨Z1559,Z5044,Z1559,Z1559⟩,⟨Z2273,(R Z5579 u93 93),Z2273,Z2273⟩⟩,⟨⟨(R u102 Z291 102),Z3498,Z6863,(R u102 Z291 102)⟩,⟨(R u84 Z952 84),Z4438,Z7798,(R u84 Z952 84)⟩,⟨(R u102 Z1739 102),Z5286,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u46 Z2467 46),Z5683,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨Z446,Z3713,(R (R Z7034 u52 52) u116 116),Z446⟩,⟨(R u7 Z1141 7),Z4616,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1905 102),Z5388,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5820,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z629,Z4061,Z7301,Z629⟩,⟨Z1320,Z4959,Z1320,Z1320⟩,⟨Z2073,Z5483,Z2073,Z2073⟩,⟨(R u57 Z2945 57),Z6166,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3326,(R (R Z6762 u52 52) u116 116),(R u1 Z44 1)⟩,⟨(R u1 Z819 1),Z4334,Z7660,(R u1 Z819 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5205,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2336,(R Z5612 u106 106),Z2336,Z2336⟩⟩,⟨⟨(R u71 Z324 71),Z3547,Z6892,(R u71 Z324 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4479,(R (R Z7830 u52 52) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1791,Z5308,Z1791,Z1791⟩,⟨(R Z2506 u110 110),Z5705,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨Z493,Z3764,Z7114,Z493⟩,⟨Z1177,Z4651,Z1177,Z1177⟩,⟨(R (R u102 Z1972 102) u110 110),Z5409,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z5847,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z679,Z4096,(R (R (R Z7360 u28 28) u52 52) u116 116),Z679⟩,⟨Z1369,(R Z4977 u93 93),Z1369,Z1369⟩,⟨(R u121 Z2126 121),Z5503,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6354,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3375,(R (R Z6804 u52 52) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,Z4360,Z7714,Z882⟩,⟨Z1652,(R Z5229 u93 93),Z1652,Z1652⟩,⟨Z2406,Z5632,Z2406,Z2406⟩⟩,⟨⟨(R u7 Z340 7),Z3596,Z6935,(R u7 Z340 7)⟩,⟨(R Z1075 u93 93),(R Z4556 u106 106),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1819,Z5340,Z1819,Z1819⟩,⟨(R u121 Z2548 121),(R Z5770 u106 106),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u76 Z574 76),Z3826,(R Z7178 u28 28),(R u76 Z574 76)⟩,⟨(R u84 Z1215 84),Z4716,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2010 71),Z5435,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2855,(R Z5990 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z710 7),Z4206,(R Z7445 u28 28),(R u7 Z710 7)⟩,⟨Z1427,Z4997,Z1427,Z1427⟩,⟨Z2200,(R Z5527 u93 93),Z2200,Z2200⟩,⟨(R u121 Z3058 121),(R (R Z6486 u52 52) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u127 Z3245 127),(R (R Z6646 u52 52) u116 116),(R u1 Z13 1)⟩,⟨Z758,(R Z4276 u106 106),(R (R Z7520 u52 52) u116 116),Z758⟩,⟨(R u126 Z1539 126),Z5030,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2244,(R Z5564 u93 93),Z2244,Z2244⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3446,(R Z6844 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z917,(R Z4410 u93 93),(R Z7758 u28 28),Z917⟩,⟨(R u65 Z1701 65),(R Z5270 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2441 127),(R Z5669 u106 106),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u1 Z402 1),Z3656,(R Z6997 u28 28),(R u1 Z402 1)⟩,⟨Z1121,(R Z4583 u106 106),Z1121,Z1121⟩,⟨(R Z1868 u116 116),(R Z5375 u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2637 u52 52),Z5797,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u76 Z594 76),Z3866,Z7268,(R u76 Z594 76)⟩,⟨(R u121 Z1265 121),Z4944,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u102 Z2057 102),(R Z5469 u106 106),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z2914,Z6098,Z2914,Z2914⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z3303 126),Z6723,(R u65 Z31 65)⟩,⟨(R u76 Z797 76),Z4304,Z7614,(R u76 Z797 76)⟩,⟨(R Z1578 u63 63),Z5051,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u76 Z2278 76),Z5589,(R u76 Z2278 76),(R u76 Z2278 76)⟩⟩,⟨⟨(R u7 Z304 7),Z3505,(R (R Z6867 u52 52) u116 116),(R u7 Z304 7)⟩,⟨(R u84 Z998 84),Z4444,(R (R Z7806 u52 52) u116 116),(R u84 Z998 84)⟩,⟨(R u102 Z1751 102),Z5290,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2485,Z5688,Z2485,Z2485⟩⟩,⟨⟨Z459,Z3724,Z7059,Z459⟩,⟨(R u7 Z1148 7),Z4628,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1923,Z5393,Z1923,Z1923⟩,⟨Z2757,Z5826,Z2757,Z2757⟩⟩,⟨⟨Z647,(R Z4065 u93 93),Z7325,Z647⟩,⟨Z1336,Z4963,Z1336,Z1336⟩,⟨Z2081,Z5488,Z2081,Z2081⟩,⟨(R u121 Z2949 121),(R Z6254 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3335,Z6773,(R u65 Z64 65)⟩,⟨(R u65 Z840 65),Z4340,Z7672,(R u65 Z840 65)⟩,⟨Z1633,(R Z5212 u106 106),Z1633,Z1633⟩,⟨(R (R Z2345 u110 110) u125 125),Z5617,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z3564,Z6902,(R u71 Z328 71)⟩,⟨Z1032,Z4486,(R (R Z7840 u52 52) u116 116),Z1032⟩,⟨Z1796,Z5319,Z1796,Z1796⟩,⟨(R u57 Z2515 57),(R Z5756 u106 106),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R Z517 u12 12),Z3780,(R Z7133 u28 28),(R Z517 u12 12)⟩,⟨Z1191,Z4658,Z1191,Z1191⟩,⟨Z1977,Z5415,Z1977,Z1977⟩,⟨(R u126 (R u102 Z2818 102) 126),Z5857,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z684,Z4103,Z7377,Z684⟩,⟨Z1386,Z4983,Z1386,Z1386⟩,⟨(R u46 Z2141 46),(R (R Z5511 u93 93) u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z3021 57),Z6386,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3385,Z6812,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z891 84),(R Z4372 u93 93),Z7727,(R u84 Z891 84)⟩,⟨Z1656,Z5239,Z1656,Z1656⟩,⟨(R Z2424 u63 63),Z5636,(R Z2424 u63 63),(R Z2424 u63 63)⟩⟩,⟨⟨(R u7 Z344 7),Z3613,Z6939,(R u7 Z344 7)⟩,⟨Z1082,(R Z4562 u106 106),Z1082,Z1082⟩,⟨Z1825,Z5345,Z1825,Z1825⟩,⟨Z2560,(R Z5775 u106 106),Z2560,Z2560⟩⟩,⟨⟨(R u76 Z578 76),Z3830,Z7185,(R u76 Z578 76)⟩,⟨(R u84 Z1221 84),Z4925,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2018 71),Z5439,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z2860 127),Z6006,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4216 u106 106),(R Z7449 u28 28),(R u7 Z719 7)⟩,⟨(R u84 Z1431 84),(R Z5012 u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2213,(R (R Z5543 u93 93) u106 106),Z2213,Z2213⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z6526 u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3257 127),Z6678,(R u1 Z18 1)⟩,⟨(R Z780 u12 12),Z4283,(R (R Z7559 u52 52) u116 116),(R Z780 u12 12)⟩,⟨(R u126 Z1545 126),Z5034,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2250,(R Z5569 u93 93),Z2250,Z2250⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3471,Z6852,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z938 u20 20),(R Z4416 u93 93),(R (R (R Z7764 u28 28) u52 52) u116 116),(R Z938 u20 20)⟩,⟨Z1712,(R Z5274 u106 106),Z1712,Z1712⟩,⟨Z2449,Z5674,Z2449,Z2449⟩⟩,⟨⟨(R u65 Z422 65),Z3665,Z7012,(R u65 Z422 65)⟩,⟨Z1126,Z4594,Z1126,Z1126⟩,⟨Z1885,(R Z5379 u106 106),Z1885,Z1885⟩,⟨(R Z2661 u116 116),Z5805,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u76 Z598 76),(R Z3918 u93 93),(R (R Z7276 u52 52) u116 116),(R u76 Z598 76)⟩,⟨(R u121 Z1277 121),Z4948,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2062,Z5474,Z2062,Z2062⟩,⟨(R Z2926 u116 116),Z6118,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,Z6728,(R u1 Z36 1)⟩,⟨(R u76 Z801 76),(R Z4316 u93 93),Z7624,(R u76 Z801 76)⟩,⟨(R u127 Z1586 127),(R Z5194 u93 93),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2289 u106 106),Z5593,(R Z2289 u106 106),(R Z2289 u106 106)⟩⟩,⟨⟨(R u7 Z314 7),Z3522,Z6874,(R u7 Z314 7)⟩,⟨(R u84 Z1004 84),Z4458,(R (R Z7813 u52 52) u116 116),(R u84 Z1004 84)⟩,⟨Z1767,Z5295,Z1767,Z1767⟩,⟨Z2489,Z5694,Z2489,Z2489⟩⟩,⟨⟨(R u76 Z467 76),Z3741,(R (R Z7066 u52 52) u116 116),(R u76 Z467 76)⟩,⟨(R u71 Z1163 71),Z4634,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z1956 102),Z5398,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2769 u125 125),Z5833,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z652,(R Z4082 u106 106),Z7339,Z652⟩,⟨Z1340,(R (R Z4969 u93 93) u106 106),Z1340,Z1340⟩,⟨(R u57 Z2095 57),Z5492,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),Z6294,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3351,(R Z6783 u28 28),(R u65 Z68 65)⟩,⟨(R u65 Z849 65),Z4344,(R (R Z7683 u52 52) u116 116),(R u65 Z849 65)⟩,⟨Z1638,Z5216,Z1638,Z1638⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5622,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z3572,Z6920,(R u71 Z332 71)⟩,⟨Z1047,Z4493,Z7850,Z1047⟩,⟨Z1805,Z5324,Z1805,Z1805⟩,⟨(R u57 Z2524 57),(R Z5761 u106 106),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u76 Z522 76),Z3787,Z7154,(R u76 Z522 76)⟩,⟨Z1202,Z4668,Z1202,Z1202⟩,⟨(R u7 Z1987 7),(R Z5423 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2829,Z5866,Z2829,Z2829⟩⟩,⟨⟨Z695,Z4116,Z7392,Z695⟩,⟨Z1391,Z4987,Z1391,Z1391⟩,⟨Z2151,(R Z5516 u93 93),Z2151,Z2151⟩,⟨(R u57 Z3034 57),Z6426,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3413,Z6818,(R Z164 u20 20)⟩,⟨Z897,(R (R Z4383 u93 93) u106 106),(R (R (R Z7739 u28 28) u52 52) u116 116),Z897⟩,⟨(R u1 Z1663 1),Z5243,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2428,Z5641,Z2428,Z2428⟩⟩,⟨⟨(R u71 Z364 71),Z3617,Z6945,(R u71 Z364 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4568 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1833,Z5349,Z1833,Z1833⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5780 u106 106),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u76 Z582 76),Z3837,Z7208,(R u76 Z582 76)⟩,⟨(R u84 Z1226 84),Z4930,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2023 71),Z5446,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2865 127),Z6038,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z725 7),Z4232,(R (R Z7459 u52 52) u116 116),(R u7 Z725 7)⟩,⟨(R u84 Z1435 84),(R Z5016 u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2223,(R (R Z5547 u93 93) u106 106),Z2223,Z2223⟩,⟨(R Z3118 u116 116),(R Z6554 u28 28),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R Z3261 u125 125) 127),(R (R Z6702 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R u76 Z785 76),Z4291,Z7574,(R u76 Z785 76)⟩,⟨Z1554,Z5039,Z1554,Z1554⟩,⟨Z2259,(R Z5574 u93 93),Z2259,Z2259⟩⟩,⟨⟨(R Z270 u38 38),Z3489,Z6858,(R Z270 u38 38)⟩,⟨(R u84 Z945 84),(R Z4430 u106 106),(R (R Z7780 u52 52) u116 116),(R u84 Z945 84)⟩,⟨Z1727,Z5279,Z1727,Z1727⟩,⟨Z2459,Z5678,Z2459,Z2459⟩⟩,⟨⟨(R u65 Z430 65),Z3691,(R (R Z7020 u52 52) u116 116),(R u65 Z430 65)⟩,⟨(R u7 Z1132 7),Z4604,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1899 102),Z5384,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2665,Z5814,Z2665,Z2665⟩⟩,⟨⟨Z615,Z3955,(R Z7297 u28 28),Z615⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4954,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u102 Z2069 102),Z5478,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R Z2930 u116 116),Z6138,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3321,Z6741,(R u1 Z40 1)⟩,⟨Z808,(R Z4329 u106 106),(R (R Z7641 u52 52) u116 116),Z808⟩,⟨(R u127 Z1598 127),Z5200,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u46 Z2304 46),(R Z5608 u106 106),(R u46 Z2304 46),(R u46 Z2304 46)⟩⟩,⟨⟨(R u71 Z319 71),Z3531,Z6880,(R u71 Z319 71)⟩,⟨(R u84 Z1013 84),(R Z4474 u106 106),(R (R Z7821 u52 52) u116 116),(R u84 Z1013 84)⟩,⟨Z1773,Z5300,Z1773,Z1773⟩,⟨(R Z2501 u110 110),Z5699,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u76 Z478 76),Z3756,Z7075,(R u76 Z478 76)⟩,⟨(R u71 Z1171 71),Z4643,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z1963 102),Z5403,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 Z2803 126),Z5840,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z657,Z4088,(R Z7355 u28 28),Z657⟩,⟨Z1361,(R Z4973 u93 93),Z1361,Z1361⟩,⟨Z2105,Z5497,Z2105,Z2105⟩,⟨(R u121 Z2962 121),Z6330,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨Z88,Z3357,Z6789,Z88⟩,⟨Z864,Z4350,(R Z7693 u28 28),Z864⟩,⟨Z1644,(R Z5223 u93 93),Z1644,Z1644⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5627,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z3589,Z6925,(R u7 Z336 7)⟩,⟨(R Z1070 u93 93),Z4504,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1815,(R Z5332 u93 93),Z1815,Z1815⟩,⟨(R u121 Z2541 121),(R Z5765 u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u76 Z529 76),Z3805,Z7167,(R u76 Z529 76)⟩,⟨(R u84 Z1209 84),Z4695,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1995 7),(R Z5428 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2838,Z5970,Z2838,Z2838⟩⟩,⟨⟨(R Z703 u110 110),Z4195,Z7429,(R Z703 u110 110)⟩,⟨(R u84 Z1422 84),Z4993,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2191,(R Z5523 u93 93),Z2191,Z2191⟩,⟨(R u121 Z3048 121),(R (R Z6442 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3424,(R (R Z6827 u52 52) u116 116),(R u84 Z183 84)⟩,⟨(R u84 Z903 84),(R Z4392 u93 93),(R Z7748 u28 28),(R u84 Z903 84)⟩,⟨(R u1 Z1674 1),Z5250,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2432,Z5647,Z2432,Z2432⟩⟩,⟨⟨(R u71 Z369 71),Z3633,(R Z6972 u28 28),(R u71 Z369 71)⟩,⟨Z1105,(R Z4574 u106 106),Z1105,Z1105⟩,⟨(R Z1842 u52 52),Z5355,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2610 u116 116),(R Z5786 u106 106),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u76 Z586 76),Z3854,Z7231,(R u76 Z586 76)⟩,⟨Z1235,Z4934,Z1235,Z1235⟩,⟨Z2047,Z5450,Z2047,Z2047⟩,⟨Z2874,Z6054,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z740 71),Z4254,(R (R Z7472 u52 52) u116 116),(R u71 Z740 71)⟩,⟨(R u76 Z1439 76),Z5021,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2236,(R Z5552 u93 93),Z2236,Z2236⟩,⟨(R Z3123 u116 116),Z6602,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u126 Z3206 126),Z6634,(R u1 Z7 1)⟩,⟨(R u71 Z749 71),Z4266,(R Z7491 u28 28),(R u71 Z749 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5026,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2241,(R Z5561 u93 93),Z2241,Z2241⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3441,(R Z6840 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z909,(R Z4403 u93 93),(R Z7754 u28 28),Z909⟩,⟨(R u65 Z1695 65),Z5256,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2438,(R Z5666 u106 106),Z2438,Z2438⟩⟩,⟨⟨(R u1 Z395 1),Z3647,(R Z6993 u28 28),(R u1 Z395 1)⟩,⟨Z1114,(R Z4580 u106 106),Z1114,Z1114⟩,⟨Z1862,Z5361,Z1862,Z1862⟩,⟨Z2632,Z5793,Z2632,Z2632⟩⟩,⟨⟨(R u76 Z591 76),Z3862,(R (R (R Z7255 u28 28) u52 52) u116 116),(R u76 Z591 76)⟩,⟨(R u57 Z1250 57),Z4940,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2054 u38 38),(R Z5466 u106 106),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6082,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 (R u126 Z3294 126) 127),Z6718,(R u65 Z28 65)⟩,⟨Z794,Z4300,Z7607,Z794⟩,⟨Z1564,Z5045,Z1564,Z1564⟩,⟨Z2274,(R Z5581 u93 93),Z2274,Z2274⟩⟩,⟨⟨(R u102 Z292 102),Z3500,Z6864,(R u102 Z292 102)⟩,⟨Z958,Z4440,Z7799,Z958⟩,⟨Z1741,Z5287,Z1741,Z1741⟩,⟨(R u46 Z2469 46),Z5684,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨Z450,Z3716,(R (R Z7036 u52 52) u116 116),Z450⟩,⟨(R u7 Z1143 7),Z4622,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1909,Z5390,Z1909,Z1909⟩,⟨(R (R Z2743 u54 54) u61 61),Z5821,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z632,Z4062,Z7303,Z632⟩,⟨Z1322,Z4960,Z1322,Z1322⟩,⟨Z2074,Z5484,Z2074,Z2074⟩,⟨(R u57 Z2946 57),Z6206,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3327,Z6764,(R u1 Z45 1)⟩,⟨(R u1 Z823 1),Z4337,Z7663,(R u1 Z823 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5206,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2339,(R Z5613 u106 106),Z2339,Z2339⟩⟩,⟨⟨(R u71 Z325 71),Z3548,Z6894,(R u71 Z325 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4480,(R (R Z7832 u52 52) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1792,Z5315,Z1792,Z1792⟩,⟨Z2507,(R Z5753 u106 106),Z2507,Z2507⟩⟩,⟨⟨Z512,Z3775,(R (R Z7116 u52 52) u116 116),Z512⟩,⟨Z1182,Z4654,Z1182,Z1182⟩,⟨(R (R u102 Z1974 102) u110 110),Z5410,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u126 Z2813 126),Z5848,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z680,Z4098,Z7366,Z680⟩,⟨Z1372,Z4979,Z1372,Z1372⟩,⟨(R u121 Z2128 121),Z5504,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6358,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3376,Z6807,(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,Z4362,(R (R Z7716 u52 52) u116 116),Z884⟩,⟨Z1653,(R Z5231 u93 93),Z1653,Z1653⟩,⟨Z2408,Z5633,Z2408,Z2408⟩⟩,⟨⟨(R u7 Z341 7),Z3609,(R Z6936 u28 28),(R u7 Z341 7)⟩,⟨Z1076,(R Z4558 u106 106),Z1076,Z1076⟩,⟨Z1820,(R Z5342 u106 106),Z1820,Z1820⟩,⟨(R u121 Z2550 121),(R Z5771 u106 106),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u76 Z575 76),Z3827,Z7179,(R u76 Z575 76)⟩,⟨Z1217,Z4921,Z1217,Z1217⟩,⟨(R u71 Z2012 71),Z5436,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z2856 127),Z5994,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4213 u106 106),(R Z7446 u28 28),(R u7 Z713 7)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z4998,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2207,(R Z5529 u93 93),Z2207,Z2207⟩,⟨(R u121 Z3059 121),Z6506,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3254 127),Z6654,(R u1 Z15 1)⟩,⟨Z768,Z4278,(R Z7522 u28 28),Z768⟩,⟨(R u126 Z1541 126),Z5031,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2245,(R Z5566 u93 93),Z2245,Z2245⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3447,(R Z6845 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z928,(R Z4411 u93 93),(R Z7759 u28 28),Z928⟩,⟨(R u65 Z1703 65),(R Z5271 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2443 127),(R Z5670 u106 106),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u65 Z415 65),Z3658,(R Z6998 u28 28),(R u65 Z415 65)⟩,⟨Z1123,(R Z4584 u106 106),Z1123,Z1123⟩,⟨(R Z1869 u116 116),(R Z5376 u106 106),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2651,Z5798,Z2651,Z2651⟩⟩,⟨⟨(R u76 Z595 76),Z3868,(R (R Z7270 u52 52) u116 116),(R u76 Z595 76)⟩,⟨(R u121 Z1270 121),Z4945,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u102 Z2058 102),(R Z5470 u106 106),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2920,Z6102,Z2920,Z2920⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z3304 126),Z6724,(R u65 Z32 65)⟩,⟨Z798,Z4308,(R (R Z7616 u52 52) u116 116),Z798⟩,⟨(R Z1579 u63 63),Z5052,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2285,Z5590,Z2285,Z2285⟩⟩,⟨⟨(R u7 Z305 7),Z3517,Z6868,(R u7 Z305 7)⟩,⟨(R u84 Z999 84),Z4448,Z7808,(R u84 Z999 84)⟩,⟨Z1754,Z5292,Z1754,Z1754⟩,⟨Z2486,Z5689,Z2486,Z2486⟩⟩,⟨⟨Z460,Z3725,Z7060,Z460⟩,⟨(R u7 Z1149 7),Z4630,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z1951 102),Z5394,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2761,Z5829,Z2761,Z2761⟩⟩,⟨⟨(R Z649 u93 93),(R Z4068 u93 93),Z7328,(R Z649 u93 93)⟩,⟨Z1337,Z4964,Z1337,Z1337⟩,⟨Z2083,Z5489,Z2083,Z2083⟩,⟨(R u121 Z2951 121),Z6266,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3337,Z6775,(R u65 Z65 65)⟩,⟨(R u65 Z843 65),Z4341,(R (R Z7676 u52 52) u116 116),(R u65 Z843 65)⟩,⟨Z1634,Z5213,Z1634,Z1634⟩,⟨(R (R Z2346 u110 110) u125 125),Z5618,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z3566,Z6910,(R u71 Z329 71)⟩,⟨Z1041,Z4488,(R (R Z7844 u52 52) u116 116),Z1041⟩,⟨Z1797,Z5320,Z1797,Z1797⟩,⟨(R u57 Z2516 57),(R Z5757 u106 106),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R Z518 u12 12),Z3783,(R (R (R Z7135 u28 28) u52 52) u116 116),(R Z518 u12 12)⟩,⟨Z1196,Z4659,Z1196,Z1196⟩,⟨(R u7 Z1981 7),(R Z5418 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2825,Z5858,Z2825,Z2825⟩⟩,⟨⟨Z686,Z4107,Z7379,Z686⟩,⟨Z1388,Z4984,Z1388,Z1388⟩,⟨(R u46 Z2143 46),(R Z5513 u93 93),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z3022 57),(R (R Z6394 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨Z141,Z3386,Z6813,Z141⟩,⟨(R u84 Z892 84),(R Z4374 u93 93),(R (R Z7728 u52 52) u116 116),(R u84 Z892 84)⟩,⟨Z1657,Z5240,Z1657,Z1657⟩,⟨(R Z2425 u63 63),Z5638,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 Z361 71),Z3614,Z6942,(R u71 Z361 71)⟩,⟨Z1088,(R Z4563 u106 106),Z1088,Z1088⟩,⟨Z1827,Z5346,Z1827,Z1827⟩,⟨Z2570,(R Z5776 u106 106),Z2570,Z2570⟩⟩,⟨⟨(R u76 Z579 76),Z3832,Z7196,(R u76 Z579 76)⟩,⟨Z1222,(R Z4927 u106 106),Z1222,Z1222⟩,⟨(R u71 Z2019 71),Z5440,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2862 127),Z6014,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4224,(R Z7450 u28 28),(R u7 Z720 7)⟩,⟨(R u76 Z1432 76),(R Z5013 u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2219,(R (R Z5544 u93 93) u106 106),Z2219,Z2219⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6534 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R Z3258 u125 125) 127),(R (R Z6682 u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R Z781 u12 12),Z4284,(R (R Z7562 u52 52) u116 116),(R Z781 u12 12)⟩,⟨(R u126 Z1546 126),Z5036,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2253,(R Z5570 u93 93),Z2253,Z2253⟩⟩,⟨⟨Z247,Z3472,(R (R Z6854 u52 52) u116 116),Z247⟩,⟨(R Z940 u20 20),Z4422,(R (R (R Z7766 u28 28) u52 52) u116 116),(R Z940 u20 20)⟩,⟨Z1715,(R Z5275 u106 106),Z1715,Z1715⟩,⟨Z2454,Z5675,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z424 65),Z3666,(R (R Z7014 u52 52) u116 116),(R u65 Z424 65)⟩,⟨Z1127,Z4596,Z1127,Z1127⟩,⟨(R Z1893 u38 38),(R Z5380 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2662 u116 116),Z5808,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z599,(R Z3934 u106 106),(R (R Z7285 u52 52) u116 116),Z599⟩,⟨(R Z1282 u93 93),Z4949,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2064,Z5475,Z2064,Z2064⟩,⟨(R Z2927 u116 116),Z6122,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,(R (R Z6729 u52 52) u116 116),(R u1 Z37 1)⟩,⟨(R u76 Z802 76),Z4320,(R (R Z7625 u52 52) u116 116),(R u76 Z802 76)⟩,⟨(R u127 Z1588 127),Z5196,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2295,Z5594,Z2295,Z2295⟩⟩,⟨⟨(R u7 Z316 7),Z3524,(R (R Z6876 u52 52) u116 116),(R u7 Z316 7)⟩,⟨(R u84 Z1007 84),Z4460,(R (R Z7815 u52 52) u116 116),(R u84 Z1007 84)⟩,⟨Z1768,Z5296,Z1768,Z1768⟩,⟨Z2497,Z5695,Z2497,Z2497⟩⟩,⟨⟨(R u76 Z469 76),Z3742,(R Z7072 u28 28),(R u76 Z469 76)⟩,⟨(R u71 Z1165 71),Z4636,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z1957 102),Z5399,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2770 u125 125),Z5835,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z653,(R Z4083 u106 106),(R (R Z7341 u52 52) u116 116),Z653⟩,⟨Z1341,(R Z4970 u93 93),Z1341,Z1341⟩,⟨(R u57 Z2097 57),Z5494,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2956 121),Z6298,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3352,Z6786,(R u65 Z69 65)⟩,⟨(R u65 Z854 65),Z4346,(R (R Z7685 u52 52) u116 116),(R u65 Z854 65)⟩,⟨Z1640,Z5217,Z1640,Z1640⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5623,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z3574,(R Z6922 u28 28),(R u71 Z333 71)⟩,⟨Z1053,Z4494,(R (R Z7851 u52 52) u116 116),Z1053⟩,⟨Z1808,(R Z5327 u93 93),Z1808,Z1808⟩,⟨(R u57 Z2525 57),(R Z5762 u106 106),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u76 Z523 76),Z3789,(R (R Z7156 u52 52) u116 116),(R u76 Z523 76)⟩,⟨(R Z1203 u20 20),Z4675,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1990 7),(R Z5424 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2831,Z5869,Z2831,Z2831⟩⟩,⟨⟨(R Z700 u110 110),Z4191,(R (R Z7393 u52 52) u116 116),(R Z700 u110 110)⟩,⟨Z1392,Z4988,Z1392,Z1392⟩,⟨(R u46 Z2154 46),(R Z5517 u93 93),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6430,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3415,Z6822,(R (R Z165 u12 12) u20 20)⟩,⟨Z899,(R (R Z4384 u93 93) u106 106),(R Z7741 u28 28),Z899⟩,⟨(R u1 Z1666 1),Z5244,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2429,Z5643,Z2429,Z2429⟩⟩,⟨⟨(R u71 Z366 71),Z3619,(R (R Z6957 u52 52) u116 116),(R u71 Z366 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4570 u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1836,Z5350,Z1836,Z1836⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5781 u106 106),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u76 Z583 76),Z3839,(R Z7217 u28 28),(R u76 Z583 76)⟩,⟨(R u84 Z1227 84),Z4931,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2030,Z5447,Z2030,Z2030⟩,⟨(R u127 Z2866 127),Z6042,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z733 71),Z4239,Z7464,(R u71 Z733 71)⟩,⟨(R u76 Z1436 76),(R Z5017 u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2224,(R (R Z5548 u93 93) u106 106),Z2224,Z2224⟩,⟨(R Z3119 u116 116),(R (R (R Z6562 u28 28) u52 52) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R Z3263 u125 125) 127),(R (R Z6710 u52 52) u116 116),(R u65 Z23 65)⟩,⟨Z787,Z4292,(R Z7591 u28 28),Z787⟩,⟨Z1555,Z5040,Z1555,Z1555⟩,⟨(R Z2264 u12 12),(R Z5575 u93 93),(R Z2264 u12 12),(R Z2264 u12 12)⟩⟩,⟨⟨Z287,Z3491,Z6859,Z287⟩,⟨(R u84 Z947 84),(R Z4431 u106 106),(R (R Z7789 u52 52) u116 116),(R u84 Z947 84)⟩,⟨Z1728,Z5282,Z1728,Z1728⟩,⟨Z2461,Z5680,Z2461,Z2461⟩⟩,⟨⟨(R u65 Z431 65),Z3696,(R (R Z7029 u52 52) u116 116),(R u65 Z431 65)⟩,⟨(R u7 Z1135 7),Z4610,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1900 102),Z5385,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2719,Z5817,Z2719,Z2719⟩⟩,⟨⟨Z618,Z4056,Z7298,Z618⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4956 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u102 Z2070 102),Z5479,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u57 Z2939 57),Z6150,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3323,(R (R Z6746 u52 52) u116 116),(R u1 Z41 1)⟩,⟨Z811,(R Z4330 u106 106),(R Z7643 u28 28),Z811⟩,⟨(R Z1600 u93 93),Z5201,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2310,(R Z5609 u106 106),Z2310,Z2310⟩⟩,⟨⟨(R u71 Z320 71),Z3534,(R (R Z6881 u52 52) u116 116),(R u71 Z320 71)⟩,⟨(R u84 Z1017 84),(R Z4476 u106 106),Z7823,(R u84 Z1017 84)⟩,⟨Z1782,Z5301,Z1782,Z1782⟩,⟨(R Z2502 u110 110),Z5700,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u76 Z480 76),Z3757,Z7078,(R u76 Z480 76)⟩,⟨(R u71 Z1172 71),Z4644,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z1966 102),Z5405,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z5841,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u46 Z659 46),Z4090,(R Z7356 u28 28),(R u46 Z659 46)⟩,⟨(R Z1363 u28 28),(R Z4974 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2121 121),Z5499,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2963 121),Z6334,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3359,Z6790,(R u7 (R u1 Z89 1) 7)⟩,⟨Z869,Z4354,(R (R (R Z7695 u28 28) u52 52) u116 116),Z869⟩,⟨Z1646,(R (R Z5225 u93 93) u106 106),Z1646,Z1646⟩,⟨(R u46 (R Z2370 u38 38) 46),Z5628,(R u46 (R Z2370 u38 38) 46),(R u46 (R Z2370 u38 38) 46)⟩⟩,⟨⟨(R u7 Z337 7),Z3591,Z6926,(R u7 Z337 7)⟩,⟨Z1072,Z4506,Z1072,Z1072⟩,⟨Z1816,(R Z5333 u93 93),Z1816,Z1816⟩,⟨(R u121 Z2542 121),(R Z5766 u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z535,Z3806,(R (R Z7168 u52 52) u116 116),Z535⟩,⟨Z1210,Z4702,Z1210,Z1210⟩,⟨(R u7 Z1996 7),Z5431,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2852,Z5974,Z2852,Z2852⟩⟩,⟨⟨(R Z704 u110 110),(R Z4198 u93 93),(R (R Z7432 u52 52) u116 116),(R Z704 u110 110)⟩,⟨(R u76 Z1423 76),Z4994,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2194,(R Z5524 u93 93),Z2194,Z2194⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6446,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3425,(R Z6829 u28 28),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z904 84),(R Z4396 u93 93),(R Z7749 u28 28),(R u84 Z904 84)⟩,⟨(R u1 Z1675 1),Z5251,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u127 Z2433 127),Z5648,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u71 Z370 71),Z3641,Z6978,(R u71 Z370 71)⟩,⟨Z1107,(R Z4575 u106 106),Z1107,Z1107⟩,⟨(R Z1843 u52 52),Z5356,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2611,Z5789,Z2611,Z2611⟩⟩,⟨⟨(R u76 Z587 76),Z3858,Z7234,(R u76 Z587 76)⟩,⟨(R u57 Z1239 57),Z4935,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2048,Z5451,Z2048,Z2048⟩,⟨Z2878,Z6058,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z742 71),Z4255,Z7474,(R u71 Z742 71)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5022,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2237,(R Z5553 u93 93),Z2237,Z2237⟩,⟨(R u126 Z3200 126),Z6610,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u126 Z3208 126),Z6638,(R u1 Z11 1)⟩,⟨(R u71 Z751 71),(R Z4274 u106 106),Z7494,(R u71 Z751 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5027,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2242,(R Z5562 u93 93),Z2242,Z2242⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3443,(R Z6841 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z910,(R Z4406 u93 93),(R Z7755 u28 28),Z910⟩,⟨(R u65 Z1698 65),(R Z5268 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2439 127),(R Z5667 u106 106),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u1 Z396 1),Z3649,(R Z6994 u28 28),(R u1 Z396 1)⟩,⟨Z1116,(R Z4581 u106 106),Z1116,Z1116⟩,⟨Z1866,(R Z5373 u106 106),Z1866,Z1866⟩,⟨(R Z2634 u52 52),Z5794,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u76 Z592 76),Z3863,Z7262,(R u76 Z592 76)⟩,⟨(R u57 Z1251 57),(R Z4942 u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2055,(R Z5467 u106 106),Z2055,Z2055⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6090,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 Z3301 126),Z6720,(R u65 Z29 65)⟩,⟨(R u76 Z795 76),Z4301,Z7608,(R u76 Z795 76)⟩,⟨Z1565,Z5048,Z1565,Z1565⟩,⟨(R u76 Z2275 76),(R Z5582 u93 93),(R u76 Z2275 76),(R u76 Z2275 76)⟩⟩,⟨⟨(R u102 Z293 102),Z3501,Z6865,(R u102 Z293 102)⟩,⟨Z969,Z4442,(R (R Z7801 u52 52) u116 116),Z969⟩,⟨(R u102 Z1744 102),Z5288,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2472,Z5685,Z2472,Z2472⟩⟩,⟨⟨Z457,Z3718,(R (R Z7051 u52 52) u116 116),Z457⟩,⟨(R u7 Z1145 7),Z4624,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1911,Z5391,Z1911,Z1911⟩,⟨(R (R Z2744 u54 54) u61 61),Z5823,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z638,Z4063,Z7313,Z638⟩,⟨Z1326,Z4961,Z1326,Z1326⟩,⟨Z2075,Z5485,Z2075,Z2075⟩,⟨(R u57 Z2947 57),(R (R Z6226 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3328,(R Z6769 u28 28),(R u65 Z62 65)⟩,⟨(R u1 Z825 1),Z4338,(R (R Z7665 u52 52) u116 116),(R u1 Z825 1)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5209,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5614 u106 106),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z3550,Z6897,(R u71 Z326 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4481,(R (R Z7835 u52 52) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1793,(R Z5317 u106 106),Z1793,Z1793⟩,⟨(R u57 Z2509 57),(R Z5754 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z514 u12 12),Z3776,(R (R Z7126 u52 52) u116 116),(R Z514 u12 12)⟩,⟨Z1184,Z4655,Z1184,Z1184⟩,⟨(R (R u102 Z1975 102) u110 110),Z5412,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z5850,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z681,Z4099,Z7367,Z681⟩,⟨Z1379,(R Z4981 u106 106),Z1379,Z1379⟩,⟨(R Z2131 u106 106),Z5506,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3018,Z6370,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3382,Z6810,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z885 u20 20),Z4364,Z7719,(R Z885 u20 20)⟩,⟨Z1654,(R Z5237 u106 106),Z1654,Z1654⟩,⟨Z2414,Z5634,Z2414,Z2414⟩⟩,⟨⟨(R u7 Z342 7),Z3610,Z6937,(R u7 Z342 7)⟩,⟨Z1077,(R Z4560 u106 106),Z1077,Z1077⟩,⟨Z1822,Z5343,Z1822,Z1822⟩,⟨(R u121 Z2551 121),(R Z5772 u106 106),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u76 Z576 76),Z3828,Z7181,(R u76 Z576 76)⟩,⟨(R u84 Z1219 84),Z4922,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2013 71),Z5437,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2858,Z5998,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z714 7),(R Z4214 u106 106),(R Z7447 u28 28),(R u7 Z714 7)⟩,⟨(R u84 Z1429 84),Z4999,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2209,(R Z5530 u93 93),Z2209,Z2209⟩,⟨(R u121 Z3060 121),Z6514,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 Z3255 127),(R (R Z6666 u52 52) u116 116),(R u1 Z16 1)⟩,⟨Z774,Z4281,(R (R (R Z7529 u28 28) u52 52) u116 116),Z774⟩,⟨(R u126 Z1542 126),Z5032,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2247,(R Z5567 u93 93),Z2247,Z2247⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3469,(R (R (R Z6846 u28 28) u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z932,(R Z4412 u93 93),(R (R (R Z7761 u28 28) u52 52) u116 116),Z932⟩,⟨(R u65 Z1704 65),(R Z5272 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2444 127),Z5672,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u65 Z418 65),Z3661,(R (R (R Z6999 u28 28) u52 52) u116 116),(R u65 Z418 65)⟩,⟨Z1124,Z4590,Z1124,Z1124⟩,⟨(R Z1870 u116 116),(R Z5377 u106 106),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2658,Z5799,Z2658,Z2658⟩⟩,⟨⟨(R u76 Z596 76),Z3875,Z7273,(R u76 Z596 76)⟩,⟨(R u121 Z1271 121),Z4946,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u102 Z2059 102),(R Z5471 u106 106),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2924,Z6110,Z2924,Z2924⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u126 Z3305 126),Z6725,(R u65 Z33 65)⟩,⟨Z799,(R Z4314 u93 93),Z7617,Z799⟩,⟨Z1584,Z5054,Z1584,Z1584⟩,⟨(R u76 Z2286 76),Z5591,(R u76 Z2286 76),(R u76 Z2286 76)⟩⟩,⟨⟨(R u7 Z306 7),Z3519,Z6871,(R u7 Z306 7)⟩,⟨(R u84 Z1001 84),Z4451,(R (R Z7810 u52 52) u116 116),(R u84 Z1001 84)⟩,⟨(R u102 Z1757 102),Z5293,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2487,Z5690,Z2487,Z2487⟩⟩,⟨⟨(R Z462 u12 12),Z3729,Z7061,(R Z462 u12 12)⟩,⟨(R u71 Z1158 71),Z4631,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z1953 102),Z5395,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2766 u125 125),Z5830,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z650 u93 93),Z4072,(R Z7333 u28 28),(R Z650 u93 93)⟩,⟨Z1338,(R Z4966 u93 93),Z1338,Z1338⟩,⟨(R u57 Z2086 57),Z5490,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2952 121),Z6278,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3339,(R (R Z6777 u52 52) u116 116),(R u65 Z66 65)⟩,⟨(R u65 Z845 65),Z4342,(R (R Z7680 u52 52) u116 116),(R u65 Z845 65)⟩,⟨Z1635,Z5214,Z1635,Z1635⟩,⟨(R Z2347 u125 125),Z5619,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z3568,(R (R Z6915 u52 52) u116 116),(R u71 Z330 71)⟩,⟨Z1044,Z4490,(R (R Z7846 u52 52) u116 116),Z1044⟩,⟨Z1799,Z5321,Z1799,Z1799⟩,⟨(R u57 Z2518 57),(R Z5758 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z519,Z3784,Z7141,Z519⟩,⟨Z1197,Z4662,Z1197,Z1197⟩,⟨(R u7 Z1984 7),(R Z5419 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2826,Z5860,Z2826,Z2826⟩⟩,⟨⟨Z689,Z4108,(R (R Z7381 u52 52) u116 116),Z689⟩,⟨Z1389,Z4985,Z1389,Z1389⟩,⟨(R u46 Z2147 46),(R Z5514 u93 93),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3032 57),Z6414,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3390,Z6814,(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z894 84),(R Z4376 u93 93),(R Z7735 u28 28),(R u84 Z894 84)⟩,⟨Z1658,Z5241,Z1658,Z1658⟩,⟨(R Z2426 u63 63),Z5639,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z362 71),Z3615,Z6943,(R u71 Z362 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4564 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1829,Z5347,Z1829,Z1829⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5777 u106 106),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u76 Z580 76),Z3833,(R (R Z7200 u52 52) u116 116),(R u76 Z580 76)⟩,⟨Z1224,Z4928,Z1224,Z1224⟩,⟨(R u71 Z2021 71),(R Z5444 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2863,Z6018,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z722 7),Z4226,(R (R (R Z7451 u28 28) u52 52) u116 116),(R u7 Z722 7)⟩,⟨Z1433,(R Z5014 u106 106),Z1433,Z1433⟩,⟨Z2220,(R (R Z5545 u93 93) u106 106),Z2220,Z2220⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6542 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R Z3259 u125 125) 127),Z6690,(R u65 Z20 65)⟩,⟨(R Z783 u12 12),Z4286,(R Z7568 u28 28),(R Z783 u12 12)⟩,⟨(R Z1547 u93 93),Z5037,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2254,(R Z5572 u93 93),Z2254,Z2254⟩⟩,⟨⟨Z268,Z3475,Z6856,Z268⟩,⟨(R Z942 u20 20),Z4424,(R (R (R Z7768 u28 28) u52 52) u116 116),(R Z942 u20 20)⟩,⟨Z1720,Z5277,Z1720,Z1720⟩,⟨(R u46 Z2456 46),Z5676,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u65 Z427 65),Z3670,Z7017,(R u65 Z427 65)⟩,⟨Z1128,Z4602,Z1128,Z1128⟩,⟨(R Z1894 u38 38),Z5382,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2663 u116 116),Z5811,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z603,Z3939,Z7287,Z603⟩,⟨Z1288,Z4950,Z1288,Z1288⟩,⟨(R u102 Z2067 102),Z5476,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2928,Z6126,Z2928,Z2928⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,Z6732,(R u1 Z38 1)⟩,⟨(R u76 Z803 76),Z4322,(R (R Z7628 u52 52) u116 116),(R u76 Z803 76)⟩,⟨(R u127 Z1589 127),(R Z5198 u106 106),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u46 Z2300 46),Z5595,(R u46 Z2300 46),(R u46 Z2300 46)⟩⟩,⟨⟨(R u7 Z317 7),Z3528,Z6878,(R u7 Z317 7)⟩,⟨(R u84 Z1008 84),Z4462,(R (R Z7817 u52 52) u116 116),(R u84 Z1008 84)⟩,⟨Z1770,Z5298,Z1770,Z1770⟩,⟨Z2498,Z5696,Z2498,Z2498⟩⟩,⟨⟨Z472,Z3752,Z7073,Z472⟩,⟨(R u71 Z1167 71),Z4638,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z1960 102),Z5400,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2771 u125 125),Z5838,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z654,(R Z4084 u106 106),Z7349,Z654⟩,⟨Z1355,(R Z4971 u93 93),Z1355,Z1355⟩,⟨(R u57 Z2099 57),Z5495,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2957 121),Z6322,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3353,Z6787,(R u65 Z70 65)⟩,⟨(R u65 Z856 65),Z4347,(R Z7689 u28 28),(R u65 Z856 65)⟩,⟨Z1641,Z5218,Z1641,Z1641⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5625,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩⟩,⟨⟨Z334,Z3575,Z6923,Z334⟩,⟨Z1056,Z4498,(R (R Z7852 u52 52) u116 116),Z1056⟩,⟨Z1813,(R Z5328 u93 93),Z1813,Z1813⟩,⟨(R u121 Z2535 121),(R Z5763 u106 106),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u76 Z525 76),Z3801,(R (R Z7161 u52 52) u116 116),(R u76 Z525 76)⟩,⟨(R Z1205 u20 20),Z4678,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1992 7),(R Z5425 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2832,Z5954,Z2832,Z2832⟩⟩,⟨⟨(R Z701 u110 110),Z4192,(R (R Z7409 u52 52) u116 116),(R Z701 u110 110)⟩,⟨Z1393,Z4989,Z1393,Z1393⟩,⟨(R Z2160 u58 58),(R Z5518 u93 93),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3046 121),Z6434,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3417,Z6823,(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z901 84),(R Z4390 u93 93),(R Z7743 u28 28),(R u84 Z901 84)⟩,⟨(R u1 Z1668 1),(R Z5248 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u127 Z2430 127),Z5644,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u71 Z367 71),Z3620,Z6966,(R u71 Z367 71)⟩,⟨Z1103,(R Z4571 u106 106),Z1103,Z1103⟩,⟨(R Z1839 u52 52),(R Z5353 u106 106),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2607 u116 116),(R Z5783 u106 106),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u76 Z584 76),Z3840,Z7220,(R u76 Z584 76)⟩,⟨Z1228,Z4932,Z1228,Z1228⟩,⟨Z2035,Z5448,Z2035,Z2035⟩,⟨(R u127 Z2868 127),Z6046,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z736 71),Z4246,(R (R Z7466 u52 52) u116 116),(R u71 Z736 71)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5018 u106 106),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2225,(R (R Z5549 u93 93) u106 106),Z2225,Z2225⟩,⟨Z3120,Z6586,Z3120,Z3120⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R u126 Z3291 126) 127),Z6713,(R u65 Z25 65)⟩,⟨Z788,Z4297,(R Z7593 u28 28),Z788⟩,⟨Z1556,Z5042,Z1556,Z1556⟩,⟨(R Z2266 u12 12),(R Z5577 u93 93),(R Z2266 u12 12),(R Z2266 u12 12)⟩⟩,⟨⟨(R u102 Z288 102),Z3493,Z6860,(R u102 Z288 102)⟩,⟨(R u84 Z948 84),(R Z4432 u106 106),(R (R Z7792 u52 52) u116 116),(R u84 Z948 84)⟩,⟨Z1732,Z5283,Z1732,Z1732⟩,⟨Z2463,Z5681,Z2463,Z2463⟩⟩,⟨⟨Z436,Z3703,Z7031,Z436⟩,⟨(R u7 Z1137 7),Z4612,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1902 102),Z5386,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2735,Z5818,Z2735,Z2735⟩⟩,⟨⟨Z620,Z4057,Z7299,Z620⟩,⟨(R (R Z1312 u28 28) u58 58),Z4957,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u102 Z2071 102),Z5481,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z2940 57),Z6154,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3324,Z6757,(R u1 Z42 1)⟩,⟨(R u1 Z814 1),(R Z4331 u106 106),(R Z7648 u28 28),(R u1 Z814 1)⟩,⟨Z1606,Z5202,Z1606,Z1606⟩,⟨(R Z2321 u61 61),(R Z5610 u106 106),(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z3545,(R (R Z6883 u52 52) u116 116),(R u71 Z321 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4477,(R (R Z7825 u52 52) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1787,Z5303,Z1787,Z1787⟩,⟨(R Z2503 u110 110),Z5702,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨Z483,Z3762,(R (R Z7080 u52 52) u116 116),Z483⟩,⟨(R u71 Z1174 71),Z4649,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z1969 102),Z5406,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 Z2807 126),Z5843,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z663,Z4092,(R Z7358 u28 28),Z663⟩,⟨(R Z1364 u28 28),(R Z4975 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2123 121),Z5500,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6338,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3372,(R (R Z6791 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,Z4356,Z7705,Z873⟩,⟨Z1649,(R Z5227 u93 93),Z1649,Z1649⟩,⟨Z2401,Z5629,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z338 7),Z3593,Z6928,(R u7 Z338 7)⟩,⟨(R Z1073 u93 93),Z4508,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1817,(R Z5335 u93 93),Z1817,Z1817⟩,⟨(R u121 Z2544 121),(R Z5768 u106 106),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z545,Z3809,(R (R Z7170 u52 52) u116 116),Z545⟩,⟨Z1212,Z4703,Z1212,Z1212⟩,⟨(R u7 Z1997 7),(R Z5433 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2853 127),Z5978,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z705,(R Z4199 u93 93),(R (R Z7442 u52 52) u116 116),Z705⟩,⟨(R u84 Z1425 84),Z4995,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2196,(R Z5525 u93 93),Z2196,Z2196⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6450,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3427,Z6831,(R u84 Z186 84)⟩,⟨(R u84 Z905 84),(R Z4398 u93 93),(R Z7750 u28 28),(R u84 Z905 84)⟩,⟨(R u65 Z1689 65),Z5252,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2434,(R Z5663 u106 106),Z2434,Z2434⟩⟩,⟨⟨Z386,Z3642,(R (R Z6980 u52 52) u116 116),Z386⟩,⟨Z1108,(R Z4576 u106 106),Z1108,Z1108⟩,⟨Z1845,Z5357,Z1845,Z1845⟩,⟨(R Z2612 u116 116),Z5790,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u76 Z588 76),Z3859,Z7244,(R u76 Z588 76)⟩,⟨(R u57 Z1242 57),Z4937,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2049,Z5452,Z2049,Z2049⟩,⟨Z2888,(R Z6062 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z745 71),(R Z4260 u93 93),(R (R Z7481 u52 52) u116 116),(R u71 Z745 71)⟩,⟨Z1461,Z5023,Z1461,Z1461⟩,⟨Z2238,(R Z5556 u93 93),Z2238,Z2238⟩,⟨(R u126 Z3201 126),Z6614,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39642 ok39642)
