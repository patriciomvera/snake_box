import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s39863 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473749) (lf 155653) (lf 155653)) (node (lf 1008894837821505688) (lf 123157383151712) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 57729796874309) (lf 117659959459926) (lf 57729796874309) (lf 57729796874309)) (node (lf 59930162274341) (lf 8412679184486756958292) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 42334217707533) (lf 126452897726475) (lf 42334217707533) (lf 42334217707533)) (node (lf 8633913990596238000266) (lf 774704902646890524) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040730831) (lf 1053967669210726500) (lf 16040730831) (lf 16040730831)) (node (lf 130857656139946) (lf 1044931878828441648) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7748434236364146507923) (lf 12080701512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482930) (lf 1144034162589253660) (lf 1482930) (lf 1482930)) (node (lf 103367511405016791359471638) (lf 1053967669344944228) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 811091) (lf 8560054939110678544396) (lf 811091) (lf 811091))) (node (node (lf 50031738707987) (lf 126450682888203) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094042145) (lf 98967589814316) (lf 4094042145) (lf 4094042145)) (node (lf 1826911) (lf 1080980466318344264) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 8560172046994641551398) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 55528357404707) (lf 17047142552) (lf 55528357404707) (lf 55528357404707)) (node (lf 99740291179273090748661770) (lf 1080966177230815290) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108203214755541699262988326) (lf 8634112170965712289876) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7527046280383705464964) (lf 128653062135914) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96768634470540) (lf 100066027700252) (lf 96768634470540) (lf 96768634470540)) (node (lf 62128917192721) (lf 1053944579600760890) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856929871) (lf 5903651732698609958920) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 117108257235077) (lf 126455917895782) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 116560313516116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 1053944574500208698) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 8191291198819703324692) (lf 17114783959) (lf 17114783959))) (node (node (lf 1286173) (lf 1035944469373550603) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 1008906383632629804) (lf 15235375299) (lf 15235375299)) (node (lf 122610245099679) (lf 1035951066443415624) (lf 122610245099679) (lf 122610245099679)) (node (lf 3522845) (lf 7969885249331675054128) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3457387) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 1008922874964869204) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 1026932877306921036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129454243941) (lf 1144046261109653590) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695919) (lf 1035913683047514123) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 8855274910680699322396) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 1008918478931624012) (lf 6107619411) (lf 6107619411)) (node (lf 140203773485231) (lf 8560172030501967134728) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 87421443301523) (lf 116560447463508) (lf 87421443301523) (lf 87421443301523)) (node (lf 104466155389082) (lf 125356540756068) (lf 104466155389082) (lf 104466155389082)) (node (lf 123709622509721) (lf 8265105217603160948794) (lf 123709622509721) (lf 123709622509721)) (node (lf 893021) (lf 8560172040397571784730) (lf 893021) (lf 893021))) (node (node (lf 86321998758028) (lf 1080989264223535204) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377247941) (lf 1053936877918814252) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600517712) (lf 8265096220299510841420) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359035) (lf 8560181070686570725444) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831894059) (lf 139653413011558) (lf 58827831894059) (lf 58827831894059)) (node (lf 114362968260748) (lf 1035945574119817302) (lf 114362968260748) (lf 114362968260748)) (node (lf 131957033566376) (lf 8855473108646722584676) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 14027071633) (lf 94567328710700) (lf 14027071633) (lf 14027071633)) (node (lf 1080961229026328720) (lf 8486421093999130017820) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12544182333624451366932) (lf 1035945574254035030) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 13577312604388730732592) (lf 7674521151578461880332) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 88520954929289) (lf 102263910105146) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200551866543) (lf 981901278274338900) (lf 140200551866543) (lf 140200551866543)) (node (lf 120410684874907) (lf 1144042960695672890) (lf 120410684874907) (lf 120410684874907)) (node (lf 2089185) (lf 7969930276531855818784) (lf 2089185) (lf 2089185))) (node (node (lf 14966579351) (lf 12080971928) (lf 14966579351) (lf 14966579351)) (node (lf 963883583311200390) (lf 8855401020266358947884) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 6913024067) (lf 1144034165810479180) (lf 6913024067) (lf 6913024067)) (node (lf 3293511) (lf 8560262138778398425162) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 131953476173936) (lf 1335331) (lf 1335331)) (node (lf 57729259970569) (lf 126456052482150) (lf 57729259970569) (lf 57729259970569)) (node (lf 13134568224772871192612) (lf 1144031967324061780) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 81000834017446539126980612) (lf 12080840843) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350187) (lf 98966516072476) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966972615) (lf 1080990366486626406) (lf 14966972615) (lf 14966972615)) (node (lf 7584194667) (lf 1044943973456347206) (lf 7584194667) (lf 7584194667))) (node (node (lf 1243008891726479364) (lf 112162266251275) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015642841255) (lf 8486529180390187106332) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610110881991) (lf 1080990366620844134) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023651) (lf 8560172032700990390284) (lf 2023651) (lf 2023651))) (node (node (lf 120407194837147) (lf 17046790216) (lf 120407194837147) (lf 120407194837147)) (node (lf 4765294659) (lf 981883686356729900) (lf 4765294659) (lf 4765294659)) (node (lf 12913153249393488019486) (lf 1026938369496236104) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293455) (lf 7453277332776530870314) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1089541) (lf 3375461) (lf 1089541) (lf 1089541)) (node (lf 1315106069256880132) (lf 112160387203144) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129206509478091) (lf 117659824472136) (lf 129206509478091) (lf 129206509478091)) (node (lf 135805324288199) (lf 8855419057754612645974) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187975) (lf 98966516588572) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 981884784794615836) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353741) (lf 116560447045704) (lf 132506252353741) (lf 132506252353741)) (node (lf 13503521126143398363182) (lf 7674593206973476683784) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 117110136348821) (lf 128654941151338) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576050203) (lf 125356406538340) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 7896125300132025040954) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 7969786155846221561878) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143888187405) (lf 1035945568885194763) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021443) (lf 1080963977670688812) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202699579551) (lf 1035953265466703944) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162407) (lf 8560289146082511536176) (lf 3162407) (lf 3162407)))) (node (node (node (lf 882786900221427845) (lf 3309935) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 97318121824393) (lf 1008923974476496982) (lf 97318121824393) (lf 97318121824393)) (node (lf 42336231399437) (lf 139651668410444) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243913) (lf 1144037465284935770) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3288473613) (lf 139648446849052) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 981870486714122268) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 1080976072969683020) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017710) (lf 7674755336560062316552) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118208171548823) (lf 123157517230176) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124077) (lf 17047142568) (lf 4094124077) (lf 4094124077)) (node (lf 119311374647448) (lf 8265123232001670463546) (lf 119311374647448) (lf 119311374647448)) (node (lf 17114783983) (lf 936836688792289312) (lf 17114783983) (lf 17114783983))) (node (node (lf 4228112411) (lf 1080990361923141643) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276964839618) (lf 8265060173910305767468) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 12986944727638820388896) (lf 1144030867275546700) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3506491) (lf 8191327254005001420868) (lf 3506491) (lf 3506491)))) (node (node (node (lf 756683911430455428) (lf 3187075) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96218878664867) (lf 98967322066972) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465223) (lf 1008926175378800730) (lf 5436465223) (lf 5436465223)) (node (lf 61030076604459) (lf 1144046262451830890) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812111379) (lf 1008900883859898412) (lf 1812111379) (lf 1812111379)) (node (lf 3959840787) (lf 8043735265026314502172) (lf 3959840787) (lf 3959840787)) (node (lf 117112149942421) (lf 1008926175513018458) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507191877809) (lf 7453178237092054122508) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 119307817394325) (lf 1053944576715079738) (lf 119307817394325) (lf 119307817394325)) (node (lf 860289795624386718) (lf 139652339400790) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 120410617757850) (lf 1008918473160097864) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195139) (lf 972870983906312228) (lf 3195139) (lf 3195139))) (node (node (lf 6509830175) (lf 17047027864) (lf 6509830175) (lf 6509830175)) (node (lf 8486466157489704943750) (lf 8855446056262632734764) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369789635) (lf 8855446073854818779212) (lf 15369789635) (lf 15369789635)) (node (lf 3490121) (lf 8560289168072744091736) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 112162401091660) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 102266661568570) (lf 57730333745161) (lf 57730333745161)) (node (lf 15571132642) (lf 1144034166347350100) (lf 15571132642) (lf 15571132642))) (node (node (lf 112710479126669) (lf 10201653320) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538393350181) (lf 981883685282988060) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712209) (lf 139654084329584) (lf 1712209) (lf 1712209)) (node (lf 7584194661) (lf 999917872787210328) (lf 7584194661) (lf 7584194661))) (node (node (lf 117108257235091) (lf 117659824873558) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505322663) (lf 98967590600748) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441649815) (lf 139654084345968) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 6272586620770541846548) (lf 1859763) (lf 1859763))) (node (node (lf 120407194820755) (lf 1026932874555457612) (lf 120407194820755) (lf 120407194820755)) (node (lf 13356277955) (lf 1053941280394788908) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862875) (lf 139652338729032) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227927) (lf 8560181056392919564330) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409392645) (lf 3506533) (lf 1409392645) (lf 1409392645)) (node (lf 1324114368157466630) (lf 123155503644744) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 120410416439491) (lf 126455917625416) (lf 120410416439491) (lf 120410416439491)) (node (lf 135805189808295) (lf 8855446079352376918102) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302667) (lf 837755301926486044) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 1053942378832674844) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 125356540198984) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507192090831) (lf 7231979435594699227144) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7822230220957885309074) (lf 131953476067440) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 94905178124558541550600218) (lf 17047126184) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288983) (lf 1144026468021010490) (lf 6510288983) (lf 6510288983)) (node (lf 860249) (lf 7674755344256643710998) (lf 860249) (lf 860249))) (node (node (lf 85837127663781805736230924) (lf 1035947770391609434) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 46734143692805) (lf 8264979109117012951084) (lf 46734143692805) (lf 46734143692805)) (node (lf 9371954918371161129118) (lf 1053968763756265544) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162411) (lf 8560172060188781084734) (lf 3162411) (lf 3162411)))) (node (node (node (lf 319495) (lf 3457393) (lf 319495) (lf 319495)) (node (lf 96768366002312) (lf 139652339269718) (lf 96768366002312) (lf 96768366002312)) (node (lf 100344827939107644646129676) (lf 1026937275353432148) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7047258185) (lf 1144040763819868250) (lf 7047258185) (lf 7047258185))) (node (node (lf 9731940489) (lf 11275427912) (lf 9731940489) (lf 9731940489)) (node (lf 97318524526761) (lf 1053928081825792028) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698569923) (lf 1008922876978135124) (lf 14698569923) (lf 14698569923)) (node (lf 9372022478413690945710) (lf 8191327221019652587528) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6715326495144419672198) (lf 126456051843079) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094009373) (lf 123156577386568) (lf 4094009373) (lf 4094009373)) (node (lf 52232909840411) (lf 1144037463137452090) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114718399) (lf 7674638256163890004000) (lf 17114718399) (lf 17114718399))) (node (node (lf 10805829787) (lf 1080992562758418538) (lf 10805829787) (lf 10805829787)) (node (lf 1026937276964839556) (lf 8855355984270085161004) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15101272273) (lf 8634040108973627719756) (lf 15101272273) (lf 15101272273)) (node (lf 3408193) (lf 8781695121958818873412) (lf 3408193) (lf 3408193)))) (node (node (node (lf 221195) (lf 3416479) (lf 221195) (lf 221195)) (node (lf 129204227498147) (lf 918826693429919772) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989323) (lf 1080983769416859738) (lf 6375989323) (lf 6375989323)) (node (lf 109412288176133265261412394) (lf 972859991139221526) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10403094675) (lf 1053936880133685292) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 8855392004271011168284) (lf 12148170915) (lf 12148170915)) (node (lf 972894631594852500) (lf 1080983769551077466) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16174948529) (lf 7969714092754625363980) (lf 16174948529) (lf 16174948529))) (node (node (lf 7969714099905612644488) (lf 116553870278663) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1144019320927797406) (lf 139653278924900) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6241869901) (lf 1080976068271767624) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 1044931877552914468) (lf 3482023) (lf 3482023))) (node (node (lf 123705863954589) (lf 963864888458526764) (lf 123705863954589) (lf 123705863954589)) (node (lf 40136939708425) (lf 1144039661221216300) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007331) (lf 8855464088253328293964) (lf 15504007331) (lf 15504007331)) (lf 3391821)))) (node (node (node (node (lf 1597575) (lf 3277151) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 125356540624996) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 1008908583192756282) (lf 1663051) (lf 1663051)) (node (lf 65428391780423) (lf 8855446078252865290324) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 112711552835717) (lf 123155503964256) (lf 112711552835717) (lf 112711552835717)) (node (lf 90673421238059478307602444) (lf 1053941279321047068) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62128917192781) (lf 963872587053187130) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315693613) (lf 7231754255613330292744) (lf 7315693613) (lf 7315693613))) (node (node (lf 86321931657349) (lf 123157383012448) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107989974220161190) (lf 12215287976) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804116066455) (lf 981886979388538938) (lf 135804116066455) (lf 135804116066455)) (node (lf 974951) (lf 7453205263087864905748) (lf 974951) (lf 974951))) (node (node (lf 8043492070650799079562) (lf 139651668074572) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 100067101442092) (lf 13624729795) (lf 13624729795)) (node (lf 123710025162911) (lf 1053962166686400584) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244315) (lf 7969849220534656024624) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 4630683653) (lf 4630683653)) (node (lf 127005338443943) (lf 17046896712) (lf 127005338443943) (lf 127005338443943)) (node (lf 8043708269824413548682) (lf 954875283268862028) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076843046387410583718) (lf 1144039664039788630) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433735) (lf 954848892238331932) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 7527109337371195686940) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 17047142472) (lf 1728595) (lf 1728595)) (node (lf 140203773485287) (lf 7305793433487435923464) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1237015) (lf 102266796335162) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 116560447733844) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 8412670162993851039802) (lf 5973385289) (lf 5973385289)) (node (lf 1007675) (lf 7453205266386399789082) (lf 1007675) (lf 1007675))) (node (node (lf 88521223348365) (lf 1035951068926492768) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681079912863791333380) (lf 963864884029227052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018385) (lf 139653681070152) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391789) (lf 8560226103384309628990) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 1044931881915957384) (lf 139653010358368) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 112713566560397) (lf 139652205281364) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404841) (lf 1144039664710877280) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10805715081) (lf 98967590363180) (lf 10805715081) (lf 10805715081)) (node (lf 132503030833321) (lf 7896125283639350624284) (lf 132503030833321) (lf 132503030833321)) (node (lf 48933972369477) (lf 1080980471016194132) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577312605488510992464) (lf 7453151215494289850380) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7896026205551422750854) (lf 131953610252400) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1432179320012783646) (lf 17047027784) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 104576584816600607743361050) (lf 1144039662160740410) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204310257855) (lf 7674728328156437577760) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10671579287) (lf 100066028355612) (lf 10671579287) (lf 10671579287)) (node (lf 118211393151171) (lf 8634031084182186917932) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859683) (lf 8412697194487219961932) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 8191327255104513048646) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1269899) (lf 3539325) (lf 1269899) (lf 1269899)) (node (lf 129205167022243) (lf 1035920283741765660) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449862223) (lf 1053965470187470944) (lf 7449862223) (lf 7449862223)) (node (lf 131407411962027) (lf 972865488697360416) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12013723795) (lf 12215287947) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 8412697168098940895260) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 1053965470321688672) (lf 52232775720983) (lf 52232775720983)) (node (lf 974931) (lf 6494019602851450667020) (lf 974931) (lf 974931))) (node (node (lf 972865490711117960) (lf 123154631229512) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 516129) (lf 139653681578090) (lf 516129) (lf 516129)) (node (lf 6510321693) (lf 1008922871206674504) (lf 6510321693) (lf 6510321693)) (node (lf 3293449) (lf 1044953867785797668) (lf 3293449) (lf 3293449))) (node (node (lf 123705863938193) (lf 112162266873932) (lf 123705863938193) (lf 123705863938193)) (node (lf 57730333745223) (lf 102266796671034) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876069) (lf 1144042961903632460) (lf 1876069) (lf 1876069)) (lf 3342673))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 286725) (lf 286725)) (node (lf 1008894837821505680) (lf 125356406407268) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535120437257) (lf 119858982715482) (lf 44535120437257) (lf 44535120437257)) (node (lf 13134568226422340206660) (lf 8486466160781729382484) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 42334217805837) (lf 85772108652572) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913991695749628042) (lf 7527046286976412385308) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893198023) (lf 1080989266974998628) (lf 13893198023) (lf 13893198023)) (node (lf 130857655943338) (lf 972881981371777086) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1220629) (lf 12080185355) (lf 1220629) (lf 1220629)) (node (lf 12148162708) (lf 8412724189696705167388) (lf 12148162708) (lf 12148162708)) (node (lf 122610110882003) (lf 1080989267109216356) (lf 122610110882003) (lf 122610110882003)) (node (lf 811059) (lf 7969786150348663422988) (lf 811059) (lf 811059))) (node (node (lf 85232590831888008332066826) (lf 126453166161992) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 401441) (lf 918833291573428268) (lf 401441) (lf 401441)) (node (lf 53332690034775) (lf 139652204494920) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 7969930279830390702118) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 55528357404677) (lf 102264782520378) (lf 55528357404677) (lf 55528357404677)) (node (lf 99740291233317385788735498) (lf 139650460450874) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108608643271) (lf 1144040763417215060) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7527046286980775231620) (lf 131951597019248) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11611226252) (lf 918834390011314204) (lf 11611226252) (lf 11611226252)) (node (lf 101553310987325458780586000) (lf 1080966177365033018) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856897103) (lf 6493974564656153624584) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 117110136316053) (lf 126455917625355) (lf 117110136316053) (lf 117110136316053)) (node (lf 1531963) (lf 117659825143894) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061472918) (lf 1080966172667084858) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783927) (lf 8560262109091584475156) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143888236565) (lf 1035944471856726100) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 1026920782142144556) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699612367) (lf 1053965465221333064) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178789) (lf 7969930285327948841008) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3506539) (lf 10000375941) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 1026937273474383956) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1679437) (lf 1035940076561678412) (lf 1679437) (lf 1679437)) (node (lf 7047274597) (lf 8486511200076538052698) (lf 7047274597) (lf 7047274597))) (node (node (lf 7600842271574581133446) (lf 1035913685531148316) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 918820090991411228) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 1026932877441138764) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452495) (lf 7674737322161552801800) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 100615582834835) (lf 116560447496276) (lf 100615582834835) (lf 100615582834835)) (node (lf 102816283967642) (lf 126456052383846) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709622493337) (lf 8412679170193105797178) (lf 123709622493337) (lf 123709622493337)) (node (lf 892989) (lf 7969930273233320935450) (lf 892989) (lf 892989))) (node (node (lf 87971467526284) (lf 139653278687332) (lf 87971467526284) (lf 87971467526284)) (node (lf 117111747289221) (lf 1080958476085690412) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517664) (lf 8486457149184428113996) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391803) (lf 8560199085085080240196) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92919001325701) (lf 3449251) (lf 92919001325701) (lf 92919001325701)) (node (lf 58827831861283) (lf 1080992563630833770) (lf 58827831861283) (lf 58827831861283)) (node (lf 112713499443340) (lf 1053959972629332054) (lf 112713499443340) (lf 112713499443340)) (node (lf 1925227) (lf 1144040764490956900) (lf 1925227) (lf 1925227))) (node (node (lf 14027202705) (lf 918828891312324652) (lf 14027202705) (lf 14027202705)) (node (lf 1080961229026295952) (lf 8633995046589074866204) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12544200348022960848916) (lf 1053959972763549782) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16175194345) (lf 7969669056758351577100) (lf 16175194345) (lf 16175194345))) (node (node (lf 119307817394327) (lf 981886982677020730) (lf 119307817394327) (lf 119307817394327)) (node (lf 140200551866527) (lf 1008922876038611028) (lf 140200551866527) (lf 140200551866527)) (node (lf 122060489244874) (lf 954875276826345544) (lf 122060489244874) (lf 122060489244874)) (node (lf 1974497) (lf 8781587015776552484896) (lf 1974497) (lf 1974497))) (node (node (lf 14966841503) (lf 12215189656) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177349128326) (lf 1144031964639707180) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6913024035) (lf 8412724216084984234060) (lf 6913024035) (lf 6913024035)) (node (lf 3375433) (lf 8191327260602071187536) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 17047126168) (lf 2617548835) (lf 2617548835)) (node (lf 57730333810761) (lf 128655075737706) (lf 57730333810761) (lf 57730333810761)) (node (lf 13134568226422339960868) (lf 8265123246295321624660) (lf 13134568226422339960868) (lf 13134568226422339960868))) (node (node (lf 81000834017453136196747268) (lf 12215058567) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055131661) (lf 918833290499686428) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 139653413240934) (lf 16040714439) (lf 16040714439)) (node (lf 7315742821) (lf 972888578441543754) (lf 7315742821) (lf 7315742821))) (node (node (lf 10182981046450943836164) (lf 112162266767436) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642841239) (lf 8855464061865049227292) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653084887) (lf 139653413257318) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023635) (lf 7969930265536739541004) (lf 2023635) (lf 2023635))) (node (node (lf 102814874558611) (lf 954875280517398604) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033730115) (lf 1008905284121002028) (lf 5033730115) (lf 5033730115)) (node (lf 12913148743045081579550) (lf 1035945568885194824) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227925) (lf 7969786166841337839658) (lf 3227925) (lf 3227925)))) (node (node (node (lf 872488965) (lf 3391845) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 116558433779784) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 119858847760456) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108608413863) (lf 1144034166481567830) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1302673) (lf 98966516621340) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 1008906382558887964) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 117659958689864) (lf 123709085556881) (lf 123709085556881)) (node (lf 13503516619794991923246) (lf 7969741112153366380552) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117110136283269) (lf 128654940913675) (lf 117110136283269) (lf 117110136283269)) (node (lf 32439015923739) (lf 126455918166118) (lf 32439015923739) (lf 32439015923739)) (node (lf 48934106603593) (lf 8043699252721969889338) (lf 48934106603593) (lf 48934106603593)) (node (lf 1144050110474928310) (lf 7453367393773962166294) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 85837127663781805736280084) (lf 1008926172627337306) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 46734412161093) (lf 139650191949868) (lf 46734412161093) (lf 46734412161093)) (node (lf 9371954918371161194702) (lf 1053967664244621384) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3211559) (lf 7305793463174249873470) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (node (lf 128104984289447) (lf 1026938372986011734) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388872717) (lf 963886880570130516) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047274569) (lf 8486529214475047567450) (lf 7047274569) (lf 7047274569))) (node (node (lf 5435957261) (lf 12080971911) (lf 5435957261) (lf 5435957261)) (node (lf 7583703087) (lf 1008892084880998428) (lf 7583703087) (lf 7583703087)) (node (lf 14698602707) (lf 139651668426828) (lf 14698602707) (lf 14698602707)) (node (lf 8855513644349823500462) (lf 8560199052099731406856) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118209782161559) (lf 123157517262944) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124061) (lf 139650460352570) (lf 4094124061) (lf 4094124061)) (node (lf 123159866687640) (lf 8412697184591615311930) (lf 123159866687640) (lf 123159866687640)) (node (lf 17114783967) (lf 7453250305681208459296) (lf 17114783967) (lf 17114783967))) (node (node (lf 4228112407) (lf 1080990363735162982) (lf 4228112407) (lf 4228112407)) (node (lf 954875284410613892) (lf 8412634126500250615852) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15101321433) (lf 8043744298613848326220) (lf 15101321433) (lf 15101321433)) (node (lf 3522875) (lf 8560262135479863541828) (lf 3522875) (lf 3522875)))) (node (node (node (lf 756688309476966532) (lf 3219847) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 102816082665643) (lf 100066833694748) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 1026940573888315482) (lf 6376005711) (lf 6376005711)) (node (lf 58830516477995) (lf 972852294557827080) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3422724115) (lf 1026915282369413164) (lf 3422724115) (lf 3422724115)) (node (lf 1378133375235407890) (lf 8265096193911231774748) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 119311307415701) (lf 1026940574022533210) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175145169) (lf 7969687071156861091852) (lf 16175145169) (lf 16175145169))) (node (node (lf 119307280490633) (lf 1080966174479351866) (lf 119307280490633) (lf 119307280490633)) (node (lf 1144019321196298414) (lf 1035953269895905380) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 999919527894007962) (lf 1026932871938015304) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227907) (lf 1044928579017981988) (lf 3227907) (lf 3227907))) (node (node (lf 6509830173) (lf 98967590469676) (lf 6509830173) (lf 6509830173)) (node (lf 44535120453701) (lf 1144037462197927980) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789603) (lf 1144037464345411660) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 8781695132953935151192) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 1138823) (lf 1138823)) (node (lf 6644129827) (lf 116560447602772) (lf 6644129827) (lf 6644129827)) (node (lf 99135754527527676485877828) (lf 918836590645182522) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369781444) (lf 8412724220483030745172) (lf 15369781444) (lf 15369781444))) (node (node (lf 112711552868493) (lf 10201686088) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 1008905283047260188) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192783) (lf 102266795786298) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194637) (lf 1044953869060997208) (lf 7584194637) (lf 7584194637))) (node (node (lf 99516339626131) (lf 117659824906326) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505322647) (lf 100067102228524) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631447) (lf 918836583665827898) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 7453178241490100633620) (lf 1728691) (lf 1728691))) (node (node (lf 120409073901723) (lf 1035940071326973963) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624713411) (lf 1080962878159061036) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195679) (lf 1008926169741606984) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277079) (lf 8560262121186212380714) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3539301) (lf 2483134469) (lf 2483134469)) (node (lf 100616656707747) (lf 125354526933064) (lf 100616656707747) (lf 100616656707747)) (node (lf 129206509461699) (lf 128654940913736) (lf 129206509461699) (lf 129206509461699)) (node (lf 9076870068535266394310) (lf 1144037465016500310) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433739) (lf 85771235688476) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 1080963976596946972) (lf 7449600047) (lf 7449600047)) (node (lf 1080978823360118928) (lf 126456051843144) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507192090799) (lf 7305766411889671651336) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7822230218758660702340) (lf 17047126151) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94905178115550791936065562) (lf 102266796572730) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 5973401673) (lf 7896161328929044070458) (lf 5973401673) (lf 5973401673)) (node (lf 206716105719896) (lf 8560262110191096102934) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 88521223397525) (lf 1053962168901124186) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042086981) (lf 8412553061706957799468) (lf 55531042086981) (lf 55531042086981)) (node (lf 9371954918370892693662) (lf 1080990361923141704) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3309867) (lf 7674737351848366751806) (lf 3309867) (lf 3309867)))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (node (lf 127555161366694) (lf 139652607705178) (lf 127555161366694) (lf 127555161366694)) (node (lf 100344827939109294114897932) (lf 1035944474608189524) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584161865) (lf 1144042962843156570) (lf 7584161865) (lf 7584161865))) (node (node (lf 10805715085) (lf 117659019599958) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849709) (lf 1080949679992668188) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569875) (lf 1026937275487649876) (lf 14698569875) (lf 14698569875)) (node (lf 1974385) (lf 8560262102494514708488) (lf 1974385) (lf 1974385))) (node (node (lf 7895918115861830975622) (lf 126456052113510) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564735) (lf 125355600674888) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961290) (lf 8486529196882861523002) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17114587327) (lf 7969786161343779700768) (lf 17114587327) (lf 17114587327))) (node (node (lf 10805829783) (lf 139653681340522) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 1144026467081486380) (lf 1630279) (lf 1630279)) (node (lf 15101272225) (lf 8855401037858544992332) (lf 15101272225) (lf 15101272225)) (node (lf 3522881) (lf 8560199086184591867974) (lf 3522881) (lf 3522881)))) (node (node (node (lf 352267) (lf 3441021) (lf 352267) (lf 352267)) (node (lf 129205167038635) (lf 954855490448949276) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731147) (lf 139652607934554) (lf 7449731147) (lf 7449731147)) (node (lf 109412288167125515646877738) (lf 909811795379175450) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 12013707411) (lf 1080958477897957420) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 1144030864054321180) (lf 12148170899) (lf 12148170899)) (node (lf 117112082825364) (lf 139652607950938) (lf 117112082825364) (lf 117112082825364)) (node (lf 1085498367650955440) (lf 972854491231846412) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 972865490711134356) (lf 116553870278667) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 516157) (lf 1080990365681320038) (lf 516157) (lf 516157)) (node (lf 6241869853) (lf 139651667558472) (lf 6241869853) (lf 6241869853)) (node (lf 3514795) (lf 936853181466918948) (lf 3514795) (lf 3514795))) (node (node (lf 123705863954585) (lf 12215287960) (lf 123705863954585) (lf 123705863954585)) (node (lf 48933703852103) (lf 1144040760732860460) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772442819) (lf 8855473095452583051340) (lf 15772442819) (lf 15772442819)) (lf 3440973)))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 126456052252774) (lf 12013887651) (lf 12013887651)) (node (lf 50033081294923) (lf 1026922981702271034) (lf 50033081294923) (lf 50033081294923)) (node (lf 61029808136231) (lf 1144037464882282580) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552966797) (lf 123155503997024) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 1080962877085319196) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418129) (lf 981886985562701882) (lf 62127843418129) (lf 62127843418129)) (node (lf 7315497005) (lf 7453115184498247565320) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516339658901) (lf 123157383045216) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107989974220161174) (lf 102266662355002) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061571270) (lf 1008908577555415098) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974935) (lf 7674566191972782178324) (lf 974935) (lf 974935))) (node (node (lf 8043618172539944263818) (lf 963886877818667092) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161600707) (lf 918834391085056044) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862815) (lf 1080983764853276744) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391773) (lf 7674728336952530599984) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3359083) (lf 4630814725) (lf 4630814725)) (node (lf 127005875314855) (lf 954875281389813836) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634004080183119200394) (lf 963882482523619404) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266164902) (lf 1144040763551432790) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695879) (lf 981870490002604060) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 7822257242551085383708) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 954875283403079756) (lf 5839167571) (lf 5839167571)) (node (lf 131407411994831) (lf 7453367386077380771848) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1252017190627065862) (lf 12214919240) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 102816351084699) (lf 117659959361622) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288969) (lf 8634031091878768312378) (lf 6510288969) (lf 6510288969)) (node (lf 1007725) (lf 7969714100451206758426) (lf 1007725) (lf 1007725))) (node (node (lf 720662262378037388) (lf 1035953265466703883) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111747289283) (lf 981879282807144492) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690018337) (lf 139654083772488) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457325) (lf 8560289153779092930622) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 127555161366664) (lf 1053967667331678308) (lf 127555161366664) (lf 127555161366664)) (node (lf 114912724033677) (lf 981902378591273046) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388457) (lf 1144040764222521440) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11879456905) (lf 100067101958188) (lf 11879456905) (lf 11879456905)) (node (lf 132503030833297) (lf 8043699236229295472668) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972254741) (lf 139652205297748) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488510992432) (lf 7969660049559096819724) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 88520954929301) (lf 131953610285168) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911309487) (lf 1008918477992099916) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245066955) (lf 8855473085556978401338) (lf 122610245066955) (lf 122610245066955)) (node (lf 140203773386943) (lf 7969876233336327274528) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12819095707) (lf 85772108103708) (lf 12819095707) (lf 12819095707)) (node (lf 127007486173379) (lf 8855392013067104190508) (lf 127007486173379) (lf 127007486173379)) (node (lf 6913040483) (lf 8486484170782192386124) (lf 6913040483) (lf 6913040483)) (node (lf 3293509) (lf 8560262136579375169606) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1400971) (lf 3383707) (lf 1400971) (lf 1400971)) (node (lf 6862972516324592599178) (lf 810742501396021276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 1080987067951743072) (lf 14027448523) (lf 14027448523)) (node (lf 131407411765419) (lf 1044923082735419424) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161207443) (lf 102266662084666) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 8486484144393913319452) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 1080987068085960800) (lf 52232641372183) (lf 52232641372183)) (node (lf 974899) (lf 7010528436916257636364) (lf 974899) (lf 974899))) (node (node (lf 1269787) (lf 125351037042695) (lf 1269787) (lf 1269787)) (node (lf 4228259873) (lf 139654084231280) (lf 4228259873) (lf 4228259873)) (node (lf 6241820749) (lf 1026937269984591944) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 7969786164642314584102) (lf 3195149) (lf 3195149))) (node (node (lf 123705863905425) (lf 116560313385044) (lf 123705863905425) (lf 123705863905425)) (node (lf 48933166964745) (lf 12215287880) (lf 48933166964745) (lf 48933166964745)) (node (lf 59930162520101) (lf 1144046260438564940) (lf 59930162520101) (lf 59930162520101)) (lf 3375445))))) (node (node (node (node (node (lf 286739) (lf 3359063) (lf 286739) (lf 286739)) (node (lf 1008894837821472912) (lf 126455918035046) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57730333745221) (lf 123157517598816) (lf 57730333745221) (lf 57730333745221)) (node (lf 13134568226422340206628) (lf 8634040113371674230868) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 80999653353768227677749252) (lf 94568201674796) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 100067639001116) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 139653279023204) (lf 14966972619) (lf 14966972619)) (node (lf 129207784521898) (lf 972885279906660420) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 46731190509587) (lf 12080734280) (lf 46731190509587) (lf 46731190509587)) (node (lf 12148162708) (lf 8855446047466539712540) (lf 12148162708) (lf 12148162708)) (node (lf 119311441748167) (lf 139653279039588) (lf 119311441748167) (lf 119311441748167)) (node (lf 679987) (lf 8560081960708442816524) (lf 679987) (lf 679987))) (node (node (lf 87421711769747) (lf 128652189450312) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441185969645944864) (lf 954862088592457772) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 53332690034719) (lf 981902372551442504) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244303) (lf 8560262118987189125158) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 1315075282931302404) (lf 963872585039921210) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 113813212455107) (lf 112162266251336) (lf 113813212455107) (lf 113813212455107)) (node (lf 128108608643239) (lf 1144042962440503380) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81605370723245044590002182) (lf 17046896775) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11812577420) (lf 954863187030343708) (lf 11812577420) (lf 11812577420)) (node (lf 123709085573325) (lf 139650460467258) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856897071) (lf 882780298319003656) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516339626117) (lf 126455917928550) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638710399003) (lf 119858848399450) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798001593970114710) (lf 139650459566138) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 8560036930209727168534) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236557) (lf 1008923973335646294) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 1035927981396901932) (lf 1613893) (lf 1613893)) (node (lf 140202699612319) (lf 1080987063388209224) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195173) (lf 8781587024572645507120) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 1053958871238656084) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388921925) (lf 1053954475071193164) (lf 44535388921925) (lf 44535388921925)) (node (lf 57731273498697) (lf 8634085152666482901082) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187857) (lf 1053928084040663068) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 954848888547246108) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 1035940076695896140) (lf 14698586323) (lf 14698586323)) (node (lf 140203773452463) (lf 7969885227341442498568) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118207768879251) (lf 117659959091286) (lf 118207768879251) (lf 118207768879251)) (node (lf 855786745484361882) (lf 128655075639402) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123159866687700) (lf 8855401027962940342330) (lf 123159866687700) (lf 123159866687700)) (node (lf 761917) (lf 8560226083593100328986) (lf 761917) (lf 761917))) (node (node (lf 2214846487) (lf 1053968763756265483) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311429) (lf 7822338316140471222316) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738600452128) (lf 8634031101774372962380) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3440955) (lf 7969930296323065118788) (lf 3440955) (lf 3440955)))) (node (node (node (lf 92919001391241) (lf 3473785) (lf 92919001391241) (lf 92919001391241)) (node (lf 90067113590792198824411146) (lf 139653681447018) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114362968211596) (lf 1080981570393604182) (lf 114362968211596) (lf 114362968211596)) (node (lf 59930565173323) (lf 8855491123045232099428) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 7674638256168252833928) (lf 954857688331354156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1466419) (lf 8855355975473992138780) (lf 1466419) (lf 1466419)) (node (lf 12544200349672429617172) (lf 1080981570527821910) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 132507192074417) (lf 5903651734897633214476) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 119307280507017) (lf 1026922978950807610) (lf 119307280507017) (lf 119307280507017)) (node (lf 140200551833775) (lf 139652205183060) (lf 140200551833775) (lf 140200551833775)) (node (lf 122060489244826) (lf 963882476215304264) (lf 122060489244826) (lf 122060489244826)) (node (lf 17047617760) (lf 8560262115688654241824) (lf 17047617760) (lf 17047617760))) (node (node (lf 8191210140627843104918) (lf 11275534408) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035945575395639430) (lf 8265123224305089069100) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15504023779) (lf 8486511192379956658252) (lf 15504023779) (lf 15504023779)) (node (lf 3408201) (lf 8560262142076933308496) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 102266796441658) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852041) (lf 131953610621040) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108474425541) (lf 8412697198885266473044) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 112709673787525) (lf 12215058571) (lf 112709673787525) (lf 112709673787525)) (node (lf 33538124898341) (lf 954862087518715932) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040845519) (lf 1080992565509881962) (lf 16040845519) (lf 16040845519)) (node (lf 7315742797) (lf 972891876976427088) (lf 7315742797) (lf 7315742797))) (node (node (lf 86321931657363) (lf 116560313245780) (lf 86321931657363) (lf 86321931657363)) (node (lf 100617327796375) (lf 8855473069064303984668) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881943) (lf 1080992565644099690) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023603) (lf 8560262104693537964044) (lf 2023603) (lf 2023603))) (node (node (lf 120407060603027) (lf 981896878281670732) (lf 120407060603027) (lf 120407060603027)) (node (lf 6644342851) (lf 1026919682630516780) (lf 6644342851) (lf 6644342851)) (node (lf 123710025195735) (lf 1053959967663112264) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277077) (lf 8560081977201117233194) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3424613) (lf 1409359877) (lf 1409359877)) (node (lf 1324083581831888902) (lf 117657945423944) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 129206375243971) (lf 123157382692936) (lf 129206375243971) (lf 129206375243971)) (node (lf 127008828350631) (lf 8412724221582542372950) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433745) (lf 100066028216348) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 1026920781068402716) (lf 7449468971) (lf 7449468971)) (node (lf 132505178579089) (lf 119858981978184) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192090855) (lf 8560054936911655288840) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 6641530511650192507012) (lf 128654941184106) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 94905178124558541550665770) (lf 128654941421674) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973401685) (lf 8265060181606887161914) (lf 5973401685) (lf 5973401685)) (node (lf 7986815065) (lf 7674728322658879438870) (lf 7986815065) (lf 7986815065))) (node (node (lf 85837127663781805736280076) (lf 1026940571136852058) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 55530505183301) (lf 7527109346167288709164) (lf 55530505183301) (lf 55530505183301)) (node (lf 8265145767599913156766) (lf 1080989262411497544) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260711) (lf 7674728344649111994430) (lf 3260711) (lf 3260711)))) (node (node (node (lf 73735) (lf 3408241) (lf 73735) (lf 73735)) (node (lf 128104447402121) (lf 1035945572240769110) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947140) (lf 981901279079645268) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584161893) (lf 8855464095949909688410) (lf 7584161893) (lf 7584161893))) (node (node (lf 2214731785) (lf 12080971915) (lf 2214731785) (lf 2214731785)) (node (lf 7583703085) (lf 1026906483658915868) (lf 7583703085) (lf 7583703085)) (node (lf 14430134467) (lf 963886880704348244) (lf 14430134467) (lf 14430134467)) (node (lf 9372026984762365821102) (lf 7969930263337716285448) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 118209782145171) (lf 125356540485732) (lf 118209782145171) (lf 118209782145171)) (node (lf 499757) (lf 116559507521608) (lf 499757) (lf 499757)) (node (lf 123159866671256) (lf 8634058113476532584506) (lf 123159866671256) (lf 123159866671256)) (node (lf 17114783935) (lf 7231916398394055458848) (lf 17114783935) (lf 17114783935))) (node (node (lf 6375596055) (lf 139653412601867) (lf 6375596055) (lf 6375596055)) (node (lf 1026932878448541828) (lf 8486421102795223040044) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025179297) (lf 8265105227498765598796) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277119) (lf 8781623064364780814404) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 129204361732267) (lf 837761900137103388) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449747535) (lf 1035947773143072858) (lf 7449747535) (lf 7449747535)) (node (lf 109412288176133265261609034) (lf 972854493581082636) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1812127763) (lf 1035922479140667403) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 8412670146501176623132) (lf 12282405043) (lf 12282405043)) (node (lf 118761551708356) (lf 1035947773277290586) (lf 118761551708356) (lf 118761551708356)) (node (lf 16175145137) (lf 6272613637970259607564) (lf 16175145137) (lf 16175145137))) (node (node (lf 119307817394313) (lf 139650460115002) (lf 119307817394313) (lf 119307817394313)) (node (lf 1144019321196298398) (lf 1053967668405420132) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6510321755) (lf 1035940071326974024) (lf 6510321755) (lf 6510321755)) (node (lf 3260675) (lf 936845484885409828) (lf 3260675) (lf 3260675))) (node (node (lf 6509830161) (lf 100067102097452) (lf 6509830161) (lf 6509830161)) (node (lf 48933166964805) (lf 8634103141776224976940) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772475619) (lf 8486529206778466173004) (lf 15772475619) (lf 15772475619)) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 117659959230550) (lf 11476983971) (lf 11476983971)) (node (lf 99135754527523827993837576) (lf 954865387664212026) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15571132612) (lf 8486511196778003169364) (lf 15571132612) (lf 15571132612))) (node (node (lf 95118293049477) (lf 112160387719244) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307651620) (lf 1026919681556774940) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750395977) (lf 918836590779400250) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584194605) (lf 1071975466825269336) (lf 7584194605) (lf 7584194605))) (node (node (lf 117108525670547) (lf 119858848129114) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 1080958479844114476) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 954865381221662778) (lf 118211661586583) (lf 118211661586583)) (node (lf 135255098540210) (lf 7969687075554907602964) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 120409073868947) (lf 1053954472319729740) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161584323) (lf 139650057732140) (lf 14161584323) (lf 14161584323)) (node (lf 123710025162959) (lf 1026940568519524424) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293463) (lf 8781650071668893925418) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630618117) (lf 3359079) (lf 4630618117) (lf 4630618117)) (node (lf 127004935774371) (lf 128653061865544) (lf 127004935774371) (lf 127004935774371)) (node (lf 129207314800843) (lf 131953475846216) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870068535266394278) (lf 8634103164865969160278) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695883) (lf 918820095219302428) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 139650191818780) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898670224) (lf 128655075131464) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140203907735783) (lf 7674701293364533772296) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822230220957683957892) (lf 17047126155) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911276715) (lf 12215189576) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287332425) (lf 8043735281518988918842) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007723) (lf 6272613645666841002010) (lf 1007723) (lf 1007723))) (node (node (lf 88521223397517) (lf 1080983766665396314) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505150469) (lf 8855274919476792344620) (lf 55530505150469) (lf 55530505150469)) (node (lf 9371950412022486253726) (lf 139653412601928) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326251) (lf 7969885257028256448574) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122439) (lf 3506545) (lf 1122439) (lf 1122439)) (node (lf 1044931881915957384) (lf 1026943870544150624) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912724082885) (lf 1053958873117704276) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789404901) (lf 1144046261378089050) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11879456909) (lf 119858042855514) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849705) (lf 139648446300188) (lf 132503030849705) (lf 132503030849705)) (node (lf 8043744303020015894674) (lf 1035944474742407252) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856913489) (lf 8781695088973470040072) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7896026202252887867526) (lf 126456051843083) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228341807) (lf 128654135607368) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961242) (lf 8634103149472806371386) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204310388959) (lf 7674701306558673305632) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12819112095) (lf 774704908015599644) (lf 12819112095) (lf 12819112095)) (node (lf 56630687899719) (lf 8043735273822407524396) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101206689) (lf 1144031966787190860) (lf 15101206689) (lf 15101206689)) (node (lf 3547567) (lf 7969930297422576746566) (lf 3547567) (lf 3547567)))) (node (node (node (lf 614411) (lf 3473789) (lf 614411) (lf 614411)) (node (lf 102816082649251) (lf 981877088213221404) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989319) (lf 1026943872423198816) (lf 6375989319) (lf 6375989319)) (node (lf 109412288176132714901618730) (lf 972862190162477082) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 14161191059) (lf 139649520590892) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 8412679153700431380508) (lf 12550856883) (lf 12550856883)) (node (lf 118761551593620) (lf 1026943872557416544) (lf 118761551593620) (lf 118761551593620)) (node (lf 1007735) (lf 1044912086343516172) (lf 1007735) (lf 1007735))) (node (node (lf 972861642219094152) (lf 116557561364552) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228358193) (lf 139653413142630) (lf 4228358193) (lf 4228358193)) (node (lf 6510321749) (lf 963886874261880904) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 972881979022753828) (lf 3178761) (lf 3178761))) (node (node (lf 88521223381137) (lf 102266662223930) (lf 88521223381137) (lf 88521223381137)) (node (lf 57729796874311) (lf 8855491092258906521644) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772442787) (lf 1144040762880344140) (lf 15772442787) (lf 15772442787)) (lf 3457357)))) (node (node (node (node (lf 1335435) (lf 3342687) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 128655075508330) (lf 15235113123) (lf 15235113123)) (node (lf 58829174317131) (lf 1035930180957028410) (lf 58829174317131) (lf 58829174317131)) (node (lf 108203214782563847118798918) (lf 8855464092651374805076) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 6346382602072256233604) (lf 125354527252580) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96768634470540) (lf 139650057601052) (lf 96768634470540) (lf 96768634470540)) (node (lf 62128917192777) (lf 1008908583326974010) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 7674476113383164837896) (lf 1957999) (lf 1957999))) (node (node (lf 117108525703317) (lf 125356406268004) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107986125593821334) (lf 12080971848) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8191327264458147414166) (lf 1026922976333332538) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798679) (lf 7969714097152671875092) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618171440365453450) (lf 981901276328181844) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235342531) (lf 954863188104085548) (lf 15235342531) (lf 15235342531)) (node (lf 122610245099727) (lf 139652607197256) (lf 122610245099727) (lf 122610245099727)) (node (lf 3440925) (lf 7969876242132420296752) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3391851) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360931) (lf 963882480644571212) (lf 100617059360931) (lf 100617059360931)) (node (lf 8634058124478226456714) (lf 981896881033134156) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9076870067985174806694) (lf 8855491115348650704982) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433759) (lf 1008892087766876188) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 8412553052910864777244) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 963882482657837132) (lf 6107603027) (lf 6107603027)) (node (lf 131407411994799) (lf 7674728314962298044424) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10256777031044682629126) (lf 12214952008) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104466155454634) (lf 119858982617178) (lf 104466155454634) (lf 104466155454634)) (node (lf 123709622509781) (lf 8855392020763685584954) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007709) (lf 8191075029336124031002) (lf 1007709) (lf 1007709))) (node (node (lf 87971467575444) (lf 1035953267949748324) (lf 87971467575444) (lf 87971467575444)) (node (lf 125907840311491) (lf 1026915279751938092) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332689952801) (lf 7896161338824648720460) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522861) (lf 7674737355146901635140) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 1080989265095950436) (lf 1400875) (lf 1400875)) (node (lf 114362968260804) (lf 1008923976355545174) (lf 114362968260804) (lf 114362968260804)) (node (lf 131957033582820) (lf 8855491120846208843872) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 14026940553) (lf 100067101990956) (lf 14026940553) (lf 14026940553)) (node (lf 132503030800529) (lf 8265060165114212745244) (lf 132503030800529) (lf 132503030800529)) (node (lf 12544200349672429731908) (lf 1008923976489762902) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 13577312605488510795824) (lf 7231799293808627335180) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84122774184073) (lf 17047142535) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911309471) (lf 1026932876501614668) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245066907) (lf 1144040761672384570) (lf 122610245066907) (lf 122610245066907)) (node (lf 1148553160883421374) (lf 8191237162221244547104) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14966579355) (lf 963856092365504540) (lf 14966579355) (lf 14966579355)) (node (lf 127008023044291) (lf 1144030865128063020) (lf 127008023044291) (lf 127008023044291)) (node (lf 7181475939) (lf 8634058123372137234508) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 8781695123058330501190) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1663115) (lf 12080701451) (lf 1663115) (lf 1663115)) (node (lf 8633859947400709554314) (lf 819749700650762268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448519) (lf 139653010587744) (lf 14027448519) (lf 14027448519)) (node (lf 129207851638955) (lf 972868787232243750) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013756563) (lf 102266662117434) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 8634058096983858167836) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 139653010604128) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007715) (lf 7453250294686092181516) (lf 1007715) (lf 1007715))) (node (node (lf 50031738724379) (lf 125351037042699) (lf 50031738724379) (lf 50031738724379)) (node (lf 499761) (lf 100067639132204) (lf 499761) (lf 499761)) (node (lf 6241820701) (lf 1035944469373550664) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 7674728331454972461094) (lf 3244301) (lf 3244301))) (node (node (lf 725166411895472272) (lf 117659825012822) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 57729259986953) (lf 112162401321036) (lf 57729259986953) (lf 57729259986953)) (node (lf 55531981545509) (lf 8043744303011894837332) (lf 55531981545509) (lf 55531981545509)) (lf 3391829))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008894837687255184) (lf 128654941290602) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 48933166948361) (lf 125356540854372) (lf 48933166948361) (lf 48933166948361)) (node (lf 13134550210374361710628) (lf 8855401042256591503444) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 81000833945388945089052676) (lf 12080840839) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 837768497206870044) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 1053968768722354278) (lf 16040714443) (lf 16040714443)) (node (lf 1071985919098699946) (lf 972886379418288198) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 46731190509573) (lf 112162266251271) (lf 46731190509573) (lf 46731190509573)) (node (lf 1482900) (lf 1144037461124186140) (lf 1482900) (lf 1482900)) (node (lf 119311441748119) (lf 1053968768856572006) (lf 119311441748119) (lf 119311441748119)) (node (lf 13651140118577370775602) (lf 7969876222341210996748) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 102815008792731) (lf 131950724382792) (lf 102815008792731) (lf 102815008792731)) (node (lf 1597507) (lf 963869287847215148) (lf 1597507) (lf 1597507)) (node (lf 53332690001951) (lf 1008923970718318664) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260687) (lf 7010555475006696325162) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 1053944577587494970) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410416455883) (lf 116560312827976) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407277777095) (lf 1144046260975435860) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187979) (lf 774704907143184412) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 963870386285101084) (lf 3288719399) (lf 3288719399)) (node (lf 132505178595533) (lf 112162400469064) (lf 132505178595533) (lf 132505178595533)) (node (lf 61030076833839) (lf 7231871349203642138632) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 117108525670533) (lf 128654940913671) (lf 117108525670533) (lf 117108525670533)) (node (lf 33539064422427) (lf 123157383282784) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777753) (lf 7822338323837052616762) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 6494019608349008805910) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 1008923973604081750) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505150531) (lf 1053942379906416684) (lf 55530505150531) (lf 55530505150531)) (node (lf 140202699579599) (lf 139653009899592) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227941) (lf 8560262124484747264048) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 139652205051988) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 1080976072835465292) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584161895) (lf 8855446081551400173658) (lf 7584161895) (lf 7584161895))) (node (node (lf 1140957193) (lf 1080949681804935196) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 963856087936204828) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 1053954475205410892) (lf 14295916739) (lf 14295916739)) (node (lf 9372026984762366017742) (lf 8560181037701221892104) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 100615985504407) (lf 119858982379610) (lf 100615985504407) (lf 100615985504407)) (node (lf 499771) (lf 131953610522736) (lf 499771) (lf 499771)) (node (lf 1008925627905638552) (lf 1144031965579231290) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1711434935858593852) (lf 8560262112390119358490) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 2080595991) (lf 1053968765970890854) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 7896125292435443646508) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944728738332016672) (lf 8855392030659290234956) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3473723) (lf 8560226106682844512324) (lf 3473723) (lf 3473723)))) (node (node (node (lf 684626317392527492) (lf 3506553) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 774711505353801756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 139652339499094) (lf 1695823) (lf 1695823)) (node (lf 61030076801099) (lf 1144046262183395430) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1543675923) (lf 981879286095626284) (lf 1543675923) (lf 1543675923)) (node (lf 3959840803) (lf 1144026466007744540) (lf 3959840803) (lf 3959840803)) (node (lf 119311307530437) (lf 139652339515478) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194289) (lf 6272586616372495335436) (lf 16175194289) (lf 16175194289))) (node (node (lf 88520954912905) (lf 1035930175722176523) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200551833759) (lf 1008923975550238806) (lf 140200551833759) (lf 140200551833759)) (node (lf 122060489179290) (lf 981896874993221704) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162371) (lf 8560289137286418513952) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 125355601100900) (lf 1318945) (lf 1318945)) (node (lf 1035945575865442438) (lf 8634085127377715462188) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15772459235) (lf 8634085144969901506636) (lf 15772459235) (lf 15772459235)) (node (lf 3457353) (lf 8560289163674697580624) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 3422855203) (lf 12215058504) (lf 3422855203) (lf 3422855203)) (node (lf 57729796874249) (lf 17047142580) (lf 57729796874249) (lf 57729796874249)) (node (lf 127558718603460) (lf 8855419056655101018196) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 95118293082253) (lf 102264783069242) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741897609229) (lf 963869286773473308) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 139653681676394) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315742765) (lf 1044949471014486096) (lf 7315742765) (lf 7315742765))) (node (node (lf 99516071190675) (lf 116560313278548) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642742935) (lf 1144040759659118620) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415303) (lf 139653681692778) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859795) (lf 5903651739295679725588) (lf 1859795) (lf 1859795))) (node (node (lf 120409073885339) (lf 1008918476045942860) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033746499) (lf 1035926881885274156) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195727) (lf 1080981565829988424) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162391) (lf 8560172049193664806954) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3457381) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 119856968712264) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314784459) (lf 125356405981256) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407143297191) (lf 8634085150467459645526) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695889) (lf 100066028249116) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 1035927980323160092) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898670284) (lf 123157516910664) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 140203907735787) (lf 7969786148149640167432) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822122132367603810436) (lf 131953476034672) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 94905178124558541550665754) (lf 131953476305008) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287348809) (lf 8855355991966666555450) (lf 53332287348809) (lf 53332287348809)) (node (lf 974937) (lf 8560172038198548529174) (lf 974937) (lf 974937))) (node (node (lf 85837127663780156267462668) (lf 1035947767908483083) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55531042054213) (lf 7822257251347178405932) (lf 55531042054213) (lf 55531042054213)) (node (lf 9371954918371161194654) (lf 139653278367816) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3309863) (lf 7969876249829001691198) (lf 3309863) (lf 3309863)))) (node (node (node (lf 188423) (lf 3441009) (lf 188423) (lf 188423)) (node (lf 128104984289417) (lf 1080981568514555990) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344827939109294114947084) (lf 1008922876843917396) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454227529) (lf 1144039664308224090) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5435957257) (lf 12215189639) (lf 5435957257) (lf 5435957257)) (node (lf 7583703057) (lf 1035913683047874588) (lf 7583703057) (lf 7583703057)) (node (lf 14430134419) (lf 981901279213862996) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762097385646) (lf 8560226073697495678984) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 118209782210711) (lf 125356540518500) (lf 118209782210711) (lf 118209782210711)) (node (lf 499741) (lf 117659019165768) (lf 499741) (lf 499741)) (node (lf 1794139) (lf 1144034164602519610) (lf 1794139) (lf 1794139)) (node (lf 17114718431) (lf 7305703374689027883040) (lf 17114718431) (lf 17114718431))) (node (node (lf 6375858207) (lf 139653412905062) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276495052932) (lf 8633995055385167888428) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15101321377) (lf 8412679180088710447180) (lf 15101321377) (lf 15101321377)) (node (lf 3350935) (lf 8560289157077627813956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106507) (lf 3391869) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 92369446305820) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 1053962171652587610) (lf 5302214727) (lf 5302214727)) (node (lf 109412288176133265261609002) (lf 972858891627593748) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 10134659219) (lf 1035922481624170540) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 8634031075386093895708) (lf 12550840499) (lf 12550840499)) (node (lf 118761551708308) (lf 1053962171786805338) (lf 118761551708308) (lf 118761551708308)) (node (lf 132506789224625) (lf 7453205258689818394636) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 720660063086346376) (lf 112159514787912) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1144019321196232862) (lf 1080989266169692260) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6241869909) (lf 1053954470104891464) (lf 6241869909) (lf 6241869909)) (node (lf 3293443) (lf 972874282441244708) (lf 3293443) (lf 3293443))) (node (node (lf 88521357631641) (lf 94568201125932) (lf 88521357631641) (lf 88521357631641)) (node (lf 57729259987013) (lf 8855464070661142249516) (lf 57729259987013) (lf 57729259987013)) (node (lf 15504007363) (lf 8634103159368411021388) (lf 15504007363) (lf 15504007363)) (lf 3375437)))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 123157517369440) (lf 12013854883) (lf 12013854883)) (node (lf 99135754527527676485861384) (lf 981886985428484154) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892455) (lf 8634085149367948017748) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 119856969113690) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238059478307651596) (lf 1035926880811532316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843418185) (lf 954865387798429754) (lf 62127843418185) (lf 62127843418185)) (node (lf 7315693645) (lf 1044957167595880542) (lf 7315693645) (lf 7315693645))) (node (node (lf 117110136283283) (lf 119858848161882) (lf 117110136283283) (lf 117110136283283)) (node (lf 855784546461073558) (lf 139649520828460) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122609976533143) (lf 963872580610621498) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 6272613642368306118676) (lf 2023543) (lf 2023543))) (node (node (lf 6862900449933387776138) (lf 1080976070084001868) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235326147) (lf 837769597792239660) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862871) (lf 1035947767908483144) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326231) (lf 7674701315354766327856) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483200005) (lf 3424615) (lf 2483200005) (lf 2483200005)) (node (lf 100617059377319) (lf 131951596798024) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314768067) (lf 17047126088) (lf 129207314768067) (lf 129207314768067)) (node (lf 8781695141208057757862) (lf 8855464093750886432854) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1302663) (lf 954848891969896476) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 837755297430192156) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898653840) (lf 131953610063944) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507192058031) (lf 7969849198544423469064) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7822230220957885309060) (lf 102266796302394) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015911276699) (lf 112162401222732) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288981) (lf 8265096210403906191418) (lf 6510288981) (lf 6510288981)) (node (lf 1007707) (lf 7010483408616565243930) (lf 1007707) (lf 1007707))) (node (node (lf 86322065875085) (lf 1035951066443415563) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042021381) (lf 918828887084433452) (lf 55531042021381) (lf 55531042021381)) (node (lf 1843297) (lf 1080992560946430024) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 7969930293024530235454) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (node (lf 127554691580040) (lf 1080987066072694880) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912724082829) (lf 1080980470881976404) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608659625) (lf 8855464099248444571744) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14026940557) (lf 125355600994404) (lf 14026940557) (lf 14026940557)) (node (lf 97318390276241) (lf 7822338307344378200092) (lf 97318390276241) (lf 97318390276241)) (node (lf 1744981) (lf 1053958873251922004) (lf 1744981) (lf 1744981)) (node (lf 62129856716849) (lf 6272559594774731063308) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7896026205551489900678) (lf 128655075401834) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228341791) (lf 131952670539848) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357895706) (lf 8855464078357723643962) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204310388927) (lf 7969849211738563002400) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14966595743) (lf 98966516727836) (lf 14966595743) (lf 14966595743)) (node (lf 98531217785703672605851654) (lf 8265096202707324796972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976446263456) (lf 8265123241897275113548) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178821) (lf 8560226107782356140102) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1155211) (lf 3506557) (lf 1155211) (lf 1155211)) (node (lf 129205167055019) (lf 1008898685977493532) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731143) (lf 1035951071677956192) (lf 7449731143) (lf 7449731143)) (node (lf 131407411962059) (lf 936836691678330912) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10403111059) (lf 12215287943) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 8265123215508996046876) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 1035951071812173920) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 7969741114352389636108) (lf 974947) (lf 974947))) (node (node (lf 972865490711134344) (lf 119856096297032) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 516145) (lf 1080992564704575594) (lf 516145) (lf 516145)) (node (lf 6510321741) (lf 981901273039798344) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 972886377069330468) (lf 3227913) (lf 3227913))) (node (node (lf 123705863938201) (lf 12080840776) (lf 123705863938201) (lf 123705863938201)) (node (lf 44535120453641) (lf 1144042959756148780) (lf 44535120453641) (lf 44535120453641)) (node (lf 8634112179769926238370) (lf 8855491109851092566092) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490125)))) (node (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 1017911383730471075) (lf 131953610391664) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 58829979623499) (lf 1053944579466543162) (lf 58829979623499) (lf 58829979623499)) (node (lf 108203214782563847118798886) (lf 1144039663905570900) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7526974222789667537028) (lf 126454038577163) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11812577450) (lf 837769596718497820) (lf 11812577450) (lf 11812577450)) (node (lf 53331750363153) (lf 1026922981836488762) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856929895) (lf 7969624018563054534664) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 99516071190661) (lf 125356406300772) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220062870) (lf 112162267005004) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061571222) (lf 1035930175722291258) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783975) (lf 7969930269934786052116) (lf 17114783975) (lf 17114783975))) (node (node (lf 8043618172539877081226) (lf 1008922874092453972) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161633475) (lf 963870387358842924) (lf 14161633475) (lf 14161633475)) (node (lf 140202699612375) (lf 1026943867054456904) (lf 140202699612375) (lf 140202699612375)) (node (lf 3490077) (lf 8560172052492199690288) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3441003) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 963886878691082324) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058123378647646346) (lf 1008918478797406284) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1908841) (lf 1144042962574721110) (lf 1908841) (lf 1908841))) (node (node (lf 1695903) (lf 1026906486276390940) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 8633913981795782049820) (lf 12819226795) (lf 12819226795)) (node (lf 5704933395) (lf 981896881167351884) (lf 5704933395) (lf 5704933395)) (node (lf 140203773485263) (lf 7969876220142187741192) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1252047977422446598) (lf 112162400985164) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 104466155454618) (lf 123157517500512) (lf 104466155454618) (lf 104466155454618)) (node (lf 119311441764505) (lf 1144030866067587130) (lf 119311441764505) (lf 119311441764505)) (node (lf 1007677) (lf 6494019610548032061466) (lf 1007677) (lf 1007677))) (node (node (lf 87971467575436) (lf 1053967666459263076) (lf 87971467575436) (lf 87971467575436)) (node (lf 125908377182403) (lf 1035922479140896812) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332287299617) (lf 8043735291414593568844) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277107) (lf 7969885260326791331908) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1188959098322862084) (lf 3408249) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 58827831877675) (lf 139653278793828) (lf 58827831877675) (lf 58827831877675)) (node (lf 936861435992506508) (lf 1026938374865059926) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131957033582760) (lf 1144042963245809760) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 11879587985) (lf 837764098019508268) (lf 11879587985) (lf 11879587985)) (node (lf 797232803100295312) (lf 8412634117704157593628) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544200349672429731860) (lf 1026938374999277654) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 13577312605488242360368) (lf 7453160222693544607756) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 119307280507029) (lf 17047142539) (lf 119307280507029) (lf 119307280507029)) (node (lf 140200551866551) (lf 963886879764824148) (lf 140200551866551) (lf 140200551866551)) (node (lf 122610245001371) (lf 8855491099955487916090) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089201) (lf 8560172043696106668064) (lf 2089201) (lf 2089201))) (node (node (lf 12819095703) (lf 1053928084913078300) (lf 12819095703) (lf 12819095703)) (node (lf 127008023109831) (lf 8634040091381441675308) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181492323) (lf 8855419052257054507084) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 8191291228506517274698) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1155085) (lf 12214951943) (lf 1155085) (lf 1155085)) (node (lf 8633913991695816810634) (lf 6862963500321660567580) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966989007) (lf 1035953270701211748) (lf 14966989007) (lf 14966989007)) (node (lf 130857656139978) (lf 972874284790382640) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 14161240211) (lf 12080185351) (lf 14161240211) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 8855419025868775440412) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215151126) (lf 1035953270835429476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007699) (lf 7969759128750899150860) (lf 1007699) (lf 1007699))) (node (node (lf 50031738740763) (lf 125353654517832) (lf 50031738740763) (lf 50031738740763)) (node (lf 499745) (lf 837768498280611884) (lf 499745) (lf 499745)) (node (lf 6241755165) (lf 1053958868151468104) (lf 6241755165) (lf 6241755165)) (node (lf 3326221) (lf 7969876236634862157862) (lf 3326221) (lf 3326221))) (node (node (lf 8264866511433774596240) (lf 119858848268378) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 48933703852101) (lf 116560447832148) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731139018789) (lf 8265105231896812109908) (lf 57731139018789) (lf 57731139018789)) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p39863 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x209c40a480b904e202a401c82710051fde41387f68fd3209c3f4479f904e1e7a420c853108120e642988388feb214c3fa47e790a61f9a417c853105d1c1e43d8706907721ec41d483590f620d23e7c7cf109520763e7881c9037206c42442eb908e0baa40cc84710311e9643587a48e8f21e43a3486f90ee1d1a436c86f0e8d215e43687468f7f21d43a3476d90e61d1a383c8570e0d0bae3df82ea800f1db400347678ece001a3f5c0510fd54286076804f214142c602c90b0a16b1cdc85a505d80f6417282cc07b20b1416e03d905aa033016c80c502181ba408221cc07d0871028e03b80a2814301dc050424380b2090a21dc07d087510fe03e843e848f0164123424580b20912141c07b050509ee03d827a84fb01ec13e427f80f609fa806c07b20190a0603d828087c7016c1f1415180ae05420abc05702ad056602b8158813f01dc04f409d80ee02720aac05702a9054e02b8152a00301e4800419980f206620cbc079032d067603c819c87cb016c1f243e780b60f9a1f0c05b07c140fe1cc903e9ff301647fc50c7807a034484f47ad83a6015c0ad87ac9e3317cc0134eef83ee1d923ddc8530f753b662f3868482c305840d281a31db1058677781a71e31019e02b816101b2019a1f4c05b07d143162d885b30f5f132c2b4476f800e1dbc3d750c380f2077484950c1804600341e7406980aa01a285fc0f1004d42f60a18100a1770524290500f80f6403a80ec04120391e1e16086d0814b1e1c052509381c611fc061476b800e1dac3be478d908e1e323f5c2ab21251f763ee886b0fd5216603d82b5018510f603e843c8f9b0b6c061444180fa11023cac059056e030a3c7c69f1b711e1605782e28eef1ddc220477980560222030c06101491dde00c80c280c31e143bb80608ed7216c3b542a790e2216438340cd8dde0b8a002c04d005e017a001c0cd054e0006026800110361ebc116800500061e3a000c04d0ef21e540004783908e1f323b4c007014a1e0c3b447b390361eca3ecc85b0fb142e637282e2a16f1ddc3be50b58ada13042c18554a1670ae41b7426580e609923fcc1d103851f0e43887c28eff1fe43e7877e8edf206c3b750b1856e090a857c74710be21c443747738ee6200a856c4b70b85203e438880e90c3218c43047898f1202923fec8710ff942ae11b8318a15308ec18c478181a61e02853c4810185428e06890a28f6321a43d8477790b61dda3e0c87b0f8142961c984648ef721ac3bd50118e0e1d1c8088856a1331c1c84c88288277014409d50a380ee00f404e47df8f0a0292117c85b0fbd04ee108822e8003017c000813aa13701f4848c47b01851e463c880a48c5318a405247918f22216c3c246298f0e18a409d478180ee06e4848477580be02943c087748f53426c3d450a1838e04ea84fc05500cd427643487a88f0721ac3c1419b80f2066a3d6c0ef02a11e4e3c988470f591e3e09d805f0f1e426e4348774a13321ec42b509580f6425281ec07d207900de01b8224a12f0b0c18e483d90e220f284ac2bf04fd067e03c819ea1270844116419f81ee067a3c0c8690f014246021809c80d7015403548518db61dc63b88850a03f010480f508f892211721b6c079033d0dae1b680bd06d5423629d849d0ca6414a845c21704321c523b9c77310cd42260a5831ca10f02442325085874a1192841c7190c961cca840c17d035541fe08d9078a0fb0384101507b8e3a0f5427e507985da0c0a836c1e306de03042d945c58e8e1714836886ea0ef1ffc26f5075823641c2839c12909dd41c61778302a0df17043fe906d90e22082835c1f520d304740de5067898614fc832c11d09dd418e177812306051ffe43187fe8ff71fec406c87b1019201643d8804a0c30cfc1a082fb04f9417e04881f9037d417610e82c104f9416e15f827aa0b30af413e50578782117282ac42f08b9414e39985c1096f21844318822895f12bc05784b68a5714ac828c4bb09b9413e0068023079540961cc9024a09b01f42418399088137ce077812c9bdb37b432686431be537b66f886471bd9412e8258ecd07ea3b12825d0491d9e0fe476141ff815e02fc0ff504988160fcc763504780b60f8c39283e08c53211c3c946238c4618a438a504585de0c02821c0b50176009a820c747105a218c439451d8e4a147402d848307c540fe02d848307c140f62428440a0771234061503981ea135281bc7090e1e147a81ac0d900aa05b4033503382d21532103c0a9016e080a100c20701560802818c47f096940be171902d817a080a815c0df05c140a638f865ca04f0aec367502580fa120c21c45238a461c2c28e501b80fa0e4c80d502388fa16be02d839107c516ae2d780bf0b55408623e84b4a03f015406e8068a03b015406e8066a037115423d8438a03311f41f050178e260c02289c5130a0605ca80ac55320271d1c406901190f621b2807c2c104fd403610a827aa017217c415c871105540263a387bb10a621d2803c7130e1608ec18e50058e6e15c420f8558a00715b42aa500181fe06627ffcfff1c3214b47184fff8a6214dc7034ac1868e0d3c5604ffd898e13240134ffb8d2a0b343704ff9842a0af41234ff78ada1cdc2c184c10aa53fd629784951fd93fce349857708993fc67f78cab0a7633727f7c5310a6632ba14ac2cd0d2a0a527f6c3d50825) (ReplayFast.packedGroup 6 0x469e3b984dea34b01dc03c81c0a0ef41dc3b651a3a27e13728d0c73310be20ac3f886fd0c09467e0d38ef0a33b0af410a8244a337011405045af8296130c276851f0a4212242d751998d1e097c42b87c10659465e10d821d0e29465617d8fc98e2a08741a147dd9fee14c42c1880f1042170a211c7dd084517362e685b29ebb047c18345b98b7216227adcf5b0b7216fc7ae4f5b9f9216f47ad519381aa0a6c050519183b60ce40cb518f81be0754061518d83ae030a8c5c48b07cd4626328864d1b65461e348915ca30b191c32586431b59460e3258feb1f0a186c7ed47cf80ae1f3a8c0c4cb0f9141ce29e84c320e518262ee8608a2ff45d40618079068545f63b88864a2f7176c2ef8d008f9f016c29147b58f9e1ed28bcd0b7010945de412886ea2eb01ec15f80c2a2e703f41b64265841a0a3c13251718bde45be3938714a2db024c150516b818202bc122800f00d145a60ec80f702b1459e284914b89120f9a3c8c483229507160e28791027d45960ed8339057e0da28b1c33920b5458604d81c2a2bf2cbc3268b2895770d3c55d515d8bb618128adc4bb0a52137a8acc11b0605455e2658564826f03c40cb4131826e003409851558f3620828a9c3a509b945463a387cb0661453e15f8370a29b1314276514b87320f8a8a4c827107d0f4604d82a487930f2400883d0a28f1efc3b886e0a28b035c0505143808a11641c983caa2831c44309513f900621ba89ec56d0b8544ee26284eea27310bc87a513785de0d0a89ac7fd1056180c38084dca267131427951178136063c0e05111878213ca338c857107619c2739c14b139b1ca429249c985da259a4e2c729063513c626184f093771efc4dbc8410ce526be38786109353130c27747b790761eda039c073139926860c78993885e15a24c0c3c10c25259e394814b063525561398342924716042b248ed8bce19fa460c42f0ac5227e41085c091031ca40a5853f0a3d1f260c785648f8f17ac01347c5857e0dba039c073068e259c822892280e71d7c4e48761136e01d403780730f8e1fd43e287c91326113e24c8693089d1f2673989bb0f8a1d844db80730f921e7c4aa88c10f821d7c4e4888100da01c403a806f1302215c34a868911da271404d889f135e10bc76c84631dd209c41de83c5031a009a44fc761136e01cc3e4879f12aa230440a807100ea441c85a89a11352419c44f498180e201d439b87390e6a26bc4b38981138939ce3e28761136e01cc3e4879f12aa23043e388410fea1f043af89c900e201d4348911710ae44444e287370e72264c4d78967130310bc0c78e728f8b01cc3e2882710c21d7c4e48761136e1d042bb85751326268489983a5078226ec4c0864d0a761ccc37b8602a2671d844db856d135e15d44d084c500e61f243cf8955118213cc0948922a2630e943015127824e13ca887c5eb0bd2009a4aac579221d01ce4aa8073224d448e2f3861280e701c403982e505ea448a897c53709be137408183a5038611940f384910b9144b626285628f9b0b4c3e651078ade441a0fcc1f903e2030a895c129060944a61668296a24f0c04491512584e61a02891c33312cd44862f38610a23f42bc399511d84e60cf288dc7f510254466177833ca22301d40379110a22f01d40399108a22b04a4183511390c220fa888c499089d443e038806f221b0d3c885c1eb035944262ee8672a20f12f42ac51058e421d72881c045013d429621e90a5088144062f6867ea1ff00f404f50fd8b3a43ee2658562a1f3076407b8196a1ef157480047a981b601043d450f5899616342b150f381e207440d98196a1e3065c0cd80ff0ac53c662fa8f18a1df0ae4170439d873a0e6c38a50ed90d60f2a875c47d07c543a626184ec8f53093c0344005841600143d4822ca1cf122c1f150e585da0c02066c0e30199438e02b81df018507860f08150a1c3179c30750df8d5e1a0a86ec0c10961436e0eb8202a1b30dbc86bc37105ea0d0a81dc1e320754356097813701e60c02869c6cf0d9a43462f68684a19f036c84f46b18d62030a866c0ef02b1432e43583cea193003484f504b891a412a850c31306161c5281dc2c72075412e3ad9002810f112c0435049872214241f0502f804a0f32801c2c70d9d1e363c680069fe70cac808487b891616ba43cc38907ad21de077815090eb0b1c3a8836e8f271fac3c990a090e70344034487181ae116c050486d87220f3a435c397072a1c52434c2c70ea20dc2431c0e109610c7e3fb886e862f0c5c386831e90b700fc84f451d8a3a147a429c63f2095212e06f902e80070714001477980de1de2424c40d2091017e026805e8ceb1cd433a46718e6a19c2339c7350ce519be39a866e8cdb1cd433645578e6e155a2a9c7370aa508b6028822c811301bc044408b80de022a133c07304cd060e038818287af014c1eb408580de0212210c075084108c60288230827b013c09e413f809e04fa043c06f010d211e24c8ff2884701d4211432d8e720cb22acc7370ab1155639b8554906f1cdc80143338e720cca198c73906610cbe39c832e852b0d3414a482d90c620da404c8631011209e431882c8fe321c443647d590e21fc23dcc8710f711e6e438879a8f4f216c3d3478b90b61e2a3b3c8690ecd1f4e3ea87d28f971f543e547bd8faa1ef23d0c7d50f4120964138824902b)) (q (ReplayFast.packedGroup 6 0xd0a95ec0ad015e09f4012843aa5770b040615049891241220d6c7470f4206b295cc73310c21fca95bc18f252540268048296a56b0bd418c52b38e361cca958d1ed0f594abe077800d004626a41e752ad8d22180a955c86724194aa63888638a54f1c4c18e52a585de0cfa866c157219a05e233dc487058219ec365422d841608b2951c7210996167c28d519f8b3e455a55dc34715752b6e2b78ada9aa719343238d529e773cec8cf86930d2237ba8cfcf3b1cca1a5c6fb4f3b8d121a343458df095b715f42bd8ada8347068c8cf8f3aa543038c06f85d6a53f1ca439383e4a53b4a74394872722954a762448715073a0f841f1862d0a2d4a6e1fb810a8f1f1e3c6da48538e4e179431942ab8556214a930c0db05c521261558ecf10923b4a155c2ab24c1145e394851706392d4e3298b52a53346146d452979e123b0402fc02b00bd157607f855ca1ff034487f5295807e03bc0ae812ea52713142b2529183ba04da840c57321014a3e38a886b251b17c401351798722406282cc21520b1017e063917900bd4a2e8cb87150cfa0a0a944c4850abe16c2943c5f3085a19fa364c1df06e11b1e36380c10d914a16139829ea5071c24387824b21160adc1224229841608b411492818f4a1eaa3d3c04501391df634b8602844f1df43d38226a4ff12e426e527d8ade12f426e527b90be15bc25e9276a4f31a4436c5177a2ee172293bc7fd09b93bae26a8714834706a40d18eea8397079c2e4410b8216100c2048fd682173ef42078fc08003072c00040318062069c08547998f161e6293ac60f24e71c3c2795271898613ca92ec3f524b902261498088a4df1794307526d80b6015c38787090a491dce3b98732a4a7494c209526b8f2e20742c452698e1a1492933c77309b949961fc84051d713b267648fbf08223f02764c40708123f6a158c3f107fa0fec7e542ab87f60fdc1fe8fe482770aac09d4005856200122d7c7290b5d3a7676383ed1d81112676484491d391fb60c787eca4831c8c92052638ade46ca930d261081a103c7ed52619faa10447eb525f8e0e217292ec3ef1d79496e2ee868b0c0949662f28610a4af1c3c3848520a4ab105c929c7e910cd4946330865f249f1794309463b8bb6180a000c2af000118de31d87090c6d44462619110a49b10bc33f524b81361192924c691239d491e0bb8175248b046c1035243831e06f2920c05900ae0d7c17a8320a0df41bc26e523fa2820c0291ec05900ae0bb418e523ba3f2227a91cc215233a0b6413e52378e1e1c4c10f523585061fb617a833e8fb31f643f65233a0860f8a918c5ed0d0d48be05f80af02c60812916c6bb0bda18ca915c45924530e4c21c418381d2069c0c1455d8aba0db2913d08b04854896266922387421c52910c0a9014e0e4c0238026a43f056c0a9521d808e0f3290dc42721f948661e386128cef121c33b83a10875485e3df88410cd948564208812a4270164122801d0185484650d86431431483e42f882b0c05483638c8732a417130c904c7290e2947f634b91fca40f131c1e65205875e480e2ee8602a403052c39491ff8996158c3c88524a3fb0eb43288602a3f707548ba51f98d2215d429a864f23ef0ebc89a51f5885e118a8f9c44d0fee20c28f8c5e704da1a028f7c7bf0fea114a8f6c7290a3547ae2148460a3d311942e884eca3cf0bcc08b8304863f15dc18f8846a3cb1a7c2ef866ca3c7026c15051e18a8644ea8efc0450145434603e807b21a147760818306a3b701dc03d82a2a3b31cd44b6847112d1475e40284fea3ab01f403b8460a3571a348d551d3892e1b62796c5db20213b8603e80790acd3b767968ee1088a3b72796c44708923cb28e8c5810acd473e8bb85c2a39b1c8428f51c180fa01ec76c8077003e002c8e051cb900613724c8c69b132147260918306a38f0f3427951c590be420a8e1c711060147061e7846291e301f403d86970d1a23ac76c88f0a37f15fc2b9898ca37b14f44d444a980fa01dc2548460a37717743024f1784be3b5a788c07d00f216442b34ed780f63c4476b81a5034e3c5a76bcf1100ee01ec76b81a31dd946e631f8610932301f403d868f0d3226428dac41f0aa546ce25e84dea35f01f403c9198a357177412f841f0ce5466626285689e7b00ac02f4f378f7e1dc436c485190a21efa79ac7bf105e180a788c07700f601e47738f3503523c42787c8410cdd3a8639c834923311b763df87710db9265603e807b0d121a4c3488991932a3b644c8487f80fa01e4265859f0ad51dd646c868f125911c603e807b21bd0d5e1ab89d10d2a23c21abc6890d1e23ca083d1ab1272006c058815102b202cc8d7854102c646cc1b4810700f222bc4a5817d03d63cda083d1b3003602c40a891af02c605940af81590a7e150428691ab127201f403b806d00f2252c457887f128605f40f5835506ae3c3c7728f391e7a3a840838471018e1dd28d9c01b016205648d88946a35f02c400d81592362251c058801b02b246cc4d491ab127246d405880a7040622bc8d7817d00ee01e478a8f3b03523baa8dbc4b508c146ce8d9894b236b1d844af51b3803602c40a887ad02b246c48d5893900f223e409188af1286251c0be853703d63cea8d8c07d00f21eba8d7c9430a6e252a8d6c07700f207dc0df51ab80ee01e48d487ad038146a603b8079037d) (q (ReplayFast.packedGroup 6 0x4d49868026a64f05bc503531386be4c9403e84191816136c47b9313004d4c961a78a84a627301c975c3c50c2506b60bd81ad0ec61d849759312a647195c17153139e923d5420c825d191e4c4c64852eb8ec21d8c97592f5869e2a72975cf55084e10ac12e807d083224cc94484ab0126119497a83a525ae4bbc15292a125d621bc293870123954c7e049931aa6271a243a389bb0f961c0c1998c228a8f074406141ad82f606b42a39313263d4c8616482a4a63f106412e8c1915263d4463c834b263e31ec344874713761f2c3818332a63f1d7c63e5313884e10ac03e931312324bd6137819525ea009c98ec3c508c94c6e16d82a4a627097420c8c75152631e41a784daa62331d45498c7925ae17741a789ba838b013c0e24547835a151a4ddc7351375151e989842725be4c442a353198d121efc42091e519154c5e0f59176a62b136c6424f1b8e8e1efc3e588411e354c4e2a3842700fa4bd40549311896a1bc4152530f80ae4c3602a816f110d4c2e889920ca6131bd43f85307a2921812982d2d309694bd694492d381c60a9294dc3810b913d6e1a78a888a8f151c97092dd25be43e4232856108563d6c97a870925364c0438487650e460a9430887a925a54c0e54c8c8d186607ac24e8f60a6030a9497fc6ed0c214bf67b987fd107a13743808672a5eb465c979c28322bf0ad41524f5ba5c20f3a2a3c465085601f40ca826f1eb609bc0ca8465085601f42a383c525ba009c054929b00ae015497a816f0a99151e2a38465084e10ac03e8419208e0f3c004804125120a9406f82db05ae09748af92f325e2177497dc34f1529457e96b825d0eca198429b915f0e4239dc2a284db109230ba2a3c26f032a1194215807d0a8e3d6e97d83c51eb54bee12e841925f34bbc97bc34f15194bbe62884db18a9151e19d85610e2a09bc0ca8465084e10ac03e92ef078a4b74013805500ae02a4936929b0a8e4bd602b805502e2221a977c33b0ac21c542ec833904ba01f420c83cf00124a2415280df05b64bbc979c74325e219cc41f8827069e2a545448a9b0c9e463a978c34f15314bbe12e87650eba1a7496b85370ce239de54c8c8d186607ac24e8e7722ed06ae0f581aaa5db12748a352eb9eaa4b5c3b687bf104e21043398c81191a30cc3278602a5d30d3c45452e7923a136c49452e583d617248aa81aaa5c7085415e8282a5c3003c0068283017a065a96fc0ad01560a0c0108196a5bb03c409a528b90c21cca2a3c16f0a8d06b62b084270856097403e841908b2115c04c809325b606b448c928925aa184c388870925160b043ae8c7ca5ab306463a8a931ea24b5463c528984d6064c06141ad80fa4b6c2b081ad25124b7430987110e124a2c160875d18b14b7612e841925b14b6e15f919103b6005406152d998a22a3460a8c551ea24b5634585dd069626ea944c07d032a09bc7adc90d004d136e39a868b1eb506b603f84db0c2a184c2f2821d0e121c442ec863f0ac205ec12e807d08324a24013819501ee0644945917505820af43ae8321040603c47a892d5035a19cc4208f490f7d4b5664786891922196c03492d382de27ca944c8a924da24844888529069e442c3ce8f9b90c248327adc5dd13753d6616086cc89b701fc2b0817b04ba106426d8021002a06540c8917505063d441608f5925ae3d6c7a487470f42442c54e41ad953207ac0d64f5b9ea21d743918f4910ae20ec60586730bba301a0d6cf5115323d8c0d64f599ea21d7c7b68f4910ae1f0441d8c8f1e3719cc38185dd0666306a26dc29b00fe01f48c884db1e363d643b28f5502f601f4379863f1eb6009c8cb826f0e2e14dc7b68f979e92447a7b9c85f0e653db6647868b19093d6e454928903d60d3c0d64f598ebe1d7438f872325ae1c5c47b802704de3d2429b8f510fe2217c3998c070c8630227a8c7390e6a307a7a4c34f068e2a1a78dc29b25360b0403e8f1b0d9a1b443718f49004e465c39292d30a8a3d6a7a4c05500b209544654f1b8d3a097403e84190ebe1d2496b9197004e22a4494834f0ce31cd433844db826a0a6c03e8f5925aa136c0e8819704d63e6c06144dba32201f426d8f1b1e923d427b1cc1f06962a627aac735191d3d467a88f5507063e5a7a8c3791cee3d441ba91769e934b647b68f7306f63d2278dc75f0eba1c7c39192d711ee009c1378f1b0e720d1c8bb8f2183d62a1278dca87183a307c61081eb0d3e3d8a26dc4db1e4216ec78d52d98c02321296bd2d719021a2464152d78d221a2c64652d580fa3d64969c2c11f36009c8cb87490da21c9c64292d1875e2fea7cdc91d075e24027acc29b1f363d6494dc1d104053d668c88fad06f63d62944c91d0d1624a22dcc46b0b7116be29f85aea4bb124494d508186964202018c0e9006102260198088a4730af491c520587fa4972764c2b11d91463e3459204a313190c8c440878196021a2e6c2b9231d075e0eb85cca5070774944521f83a6487a304c68b0c11479634491e4a30f19048c3515b8aea456a3bcc0c70ef115760ee855c8c4b189494148f18d3623c28ecc73923b121ce01e8872a1ef077487b505d8cf24172806c2bd20194af695e92c901414b3e21e843b098a4b361c984f2a59710f421d8025073e1f2414052c9801e0044963c27d018210ea962c7010ab14b0e0c78566a583063c95fc5650e26) (ReplayFast.packedGroup 6 0x10649bd8c5725ee1a2433889bb0d3a4df634f85d92702314a9bdd37d069e4dec3918a84a6f74dec243867b088217941cf871505ea2a129bec7350ec2413412e841927062a6c54986890a6e19c43f889bb0d3a1a7c42f85d90dee4df454b5383883209743b093830e421c8c38f8c0503d64e1434486710d3e30229c2cc710fba31929c1c76127061d741af8c050e6a097420c853703d630346018689097a26ec84285d908b2184a9c1c25d08321a74243867b0ce211042f28689073e1c5417a8c0ca6fb1ccc38f937ca7031c7c319863d0eba195c1af8242a6e71d8420c937318f14d5617a8c0aa677204c0d6825d08324cec9aa537f8c9a1b6a9bec63f0c654dde24386cca6eb149c296851b18c54cee3b0825d08324c4496b92f926ea4ddc9bc933b152a14dc2ee864d0ce620fc43087330e2e4dee542835f0eb94cee1a787350ce226ec3f886f710be14dc0f5933aa6f34cb426d8c82a6ef106434e84870e9219c4220839f07421c5417a9324a6eb1064988937398162a641af82f50e4607ac3ae9351090e4dc69128440a6df176c32086911e694db624e9176a6d720f49b4c84d0db14d9e2ef89baa6cb1274619536381c60b8a9b0c35d0635460e97a9314902706b48c188129aeb14c429d8d74a68b009c17e9303899e1c528c1c487084a129c05f80af01761d7c3b19182a46b1a2c2ee9303231d460e9a2904d0832080c8c192349093149428d81450a990aae1558848a6bf12f496ed35f220d460e006820305b209749b080690dda184438787090bca48e462c826b25ba0dc49ae8545268e317463b8c2d0a5a460a96ec2fd001a0cfc96e80f70a4a0c842a2817113e54d86647934b14d14d7e3fd84dca46b0a6c232826f209a01f420c802703320f14023804104d6097464786ed246a0dc49ac936126be0aaa9b0c84926bf15142a6814b02dd4d667ad84db185d4d16137826b209a01f420c86f30ebe1d8c101932708ca026401393590cb621cc9a2837126ba2c9c9a3cc73153a4d1c633534585fa0cfc96e80f726894d76267814d13994d6e1d7913510bd4d6612e9355a5ea4caa993c4590549204e0d6932710254d4e40a8ff6a64f11041c99326902706b422083930742184c40952698a72460a0e9d35504d6030c8fd81d324d20cfa91ac26f04d6097491a9352a6ab12b42324813883206b4220801910260a9403e826b0126030c9aa836306ba323c9abca8504ba4d2a9aac26f04d6097491a875f191e4d4e603932509b54d466378c790fba318a993c29b0de2119298dd2f9264e4c6c34585dd09b619cc7ad883f104e463a9a7c6eb08c9207e406881ea69b1bac307534b869e4c529a4c34f09b631ac63a8c5f268f07ac3ee534582de278298dc16f140526de3af8c8e902706b4220817b07260e8420c861304ba1d7c647932b0e864bdc1a78a91152a441c2ee89b7102506b698d81aca65314dc272531b8856109c04d9329268a06242b0931b2686026c03e82a5056a216414181f909564a84007821d22c211942938103074a465c3b08717079e184431f877309ca31629a2c1c1037e159426982a526860ad406f828310b2003c0f78132a6374c6c9948427031a15840c493450ec943368668176a68b026c1529343056a216414180df01b6003c8cb916102661c8c39091690a8a05da9a1c01701720a0a9a0c4b524954ca604d842700fa063c88b9181037e159407a921f0e161c4c19f932900b20c7447b53298b9a0a9298dc09b084e10ac03e852926524c6a99fcc15068e4bba98dc529013607040df856501ea1d8c99f800f2636046414180bd04094cfe99a813303de19d2994c1890cea4bca989c4b70b91308e1a38c22a60745243394675802e1f341524529813609ac0c79117230206fc2b280f5243e1c2c389931f067e1d7c8fd81d500b24cba0d6c1ad0a5219d2416c69f1c4519d68ab85650e161c3c989882d15764b8c213842b04ba106462a8c570d120f847b1863d18a61a7c33a4f6384ba106434e8670905b1d7c62c46759896314c2ef871d25b219d4308883f0c7e20b46138f5987aa1872294c1ad26261594387870b22ae3d8c2948f58a5ab1a7c3384f59a5c6109c215841925aa3d647a4873507c218f4980d31919214bf6399871b18cd4b567a4825d08324c54871c61308b24c02294d3131e921d8420c842b084e455c2b284b90e161c3c989875f25c6134c12e807d25aa4bac09a9335002e09a43098611074a116431f82a507c215143d485290eba18f42e6865f26060b5c87193290a5a1c6c34492fc8a53097420c869d0cf619c432b868910962a6c6328c7b03d614a40d18f1ca67b1a2497652d589b61cd496b92d5152a317c64186710fe214a438d81eb10be4cee8bb86d50e654ce61d7852aa6073174630853726053d8e0d691570aca4c4c7b1533787c218f299ac283266702e401344ff827213fa981d26724193d8e647870f0e161d846318f6312523d442138c790a521d7c38d9333266a1d74605861306ce115422c9175054a151406f9302a66b31e433d86130c22115422c8657054a15144259302a667323496b8c810fe219347b9508590de45dc4018491210a1372998c80310ce420a997c31d06e14c4e2b28713067e09bc269870f04ba4c4a996c34f15354c4e215931325ea01f420c8933004e4bac995d315191d4ca60b78a08a61b)))) (q (q (ReplayFast.packedGroup 6 0x10647a48c0b09b6301a8afc427085601f420c818f102224cc054805900aa09743af876122be0f0425a8465053618541289250a2bf4ba49734811832a09bc944802701260f0c96984648ff74de464647dd817e05420d6c1ad209a204404d93b1267e42148af836d038206fc0f392d503ee05a40ad85230ff610646278c4d0fba312a96ac133054a003c927c2b50505457e0108023050603042205085817a02fc99d4f6383b60dba44fc80f113d1fee12e84191ea21fec3b08e4b18e612f47b190851922308c34493190fe21db44dd85e510be1ffc37b9391225f14e461b5085a5ae4efa7b1c09b22be4e52725c761191d24a6011801102651fee3b287fb274e18fc7b192e30136413412e8419249e24a472584bd210a31ec60c92d518ed421629b93150e66483437b8c1d19120d1c34489ba9c97305c1a393aa925332346378c79190e12f429b93ac8ff7026c12e841925ae1fec4948c8e8ff74b5c7b192e3209a097420c87fb1c9644bc391875d057e0a0c9ca821d221219cc9b985df18fd392e60b83471c951fee96b8f510136307c6378c79097a14dc3fd81e7068e421296ac689068e4b5299fc1ad27624ed412e8419267e4e9c32d8b20a76b06b440893b101361d8c4db875f18e612f412e8419184631f426d8537262a32149d386550c7e4ece9068c8aa76320440d681ca8ff712f404d9161037e040c0bd84df0ff6441a9bac01927654bbe2668026a2131a2c88452d982f6441a0e5c26f04d6097496c874326ea4ed40e58c8f18e6316404d8419097a4e5433986f7192230dc29c865327761cca0e5c26f26ea4b643a1826b013609749778761039624349d8924b08f611049c0c3a10c25072e20c81cb258a300c82693950ce617642ef938118114dd696c874304d6097420c9375191e31646399395277f19cc2ee8c84a72b12f404d807d083220fc42187ff102a441c0bd81c10206138c1d2924b08f6110400c802300224efa9bad39525b21d0c12e841926ea4f049628c030ec22ffc897c09b097a301c2ee8673107e210c3ff8825225e30129e0c26b013601f4243867b08821c7c00c802300220e7c1d0839324964efc19d8714a77f07040df813301c24ee60f780c2a6eb4e5496c874319023154646864d26ea4b14605537598de12f4646809b209a106434e84870cf6110438f839f07264dd492584910db24ee44265395a5b21d0c12e875f191e4e5462c53bd8ec6313a9cac76301361064494cc73097a321463e85dd0ce620fc42187ff12514df60fa8132a5b309bc12e841925b24df47aa93b5191e4e5462c53bb90be4ee63fe880f09be441c081817b03814ede37b8732a76b026c3b193af077a4ec49d9c0bb08814ebe04d924b269e11ec30783a108814df696c826f04d6026c826825d08321d7c97781cb275e315c344867126fa26ea9d7d2c50ebe1cd43b093af097a303434487f10eda19c44dd88210ffe1a7c2ec912f270231da962c35f25894ec603e83bd078a110401380af017e062c0e081bf021a08129d7c73518d231c434487f10eda26ec41087ff0e0244ba0e5c75f0ec2026c826807d18de315463c8c8d097a14dc0e5924b08f611041d09381190e4eb69cd931590be219c3fe8929904a44ba0e5c929074a0ef41e284dd1866009c3fe849d031620840e581bea5df1d7c3b0809b090e1d2433d84410bca0e7c1c9871524960cec25a80e1037d4b6612e841925de4b6498a841904ba4b6426d8813097a1cdc04d875f25ae1fc43b688210ffe44bc3b08c74a5b34b6464752dd874a492a96cc41904ba204c25e873701361d7c96b87f10eda20843ff912f0ec231e2409cc6f09b631aa408c8131e922042725c4db1c9a1a2433889bb0d3e17649b98e4aa58b1c8c3ae524f8e3e179431e50e3900620c27b1c48705824cea408c813035a097420c8f5125b2438c4088c15189a2a3462a8c5702fa1a2440bc857137620349624811835a204c96c90e31ea210644088c8f18e64c0496e924e90234b6487193a70c7e3d44971904d04ba106440893ab102e2a6c344867113763d8c34f85d926e62a5a40bc4bd04ba205c34487f10eda215c4dd885f0ffe20342ec86f7220e4e440be85370ec2306240bcc2102fa441c40b87cb06620ccc1a982e5181a1c8c18c52dd897a0e9496e8a9b15121a2429c91a2a5bb12f496e86890eda215c3ff880d09ba441c29c817d18214b7625e8c21186a05f429c92dca757097420c8c710d1219c44dd8f630d3e176463693738e3e18f2408cc1f18de2a649b9817d1022205c3b088610f9631e419985370df61cca871d0e3018211049d4c3a12705438e141821d21c54e9e9c68283018211041d083930c1d4e3610e8610a5b3097420c92d9271a4b5c3af932aa71b3d4442b880d26e6136c78d8c1b18d605f454a5373983e31bc54c817d220d4cee14180250881204e0d6881326764dcc97a938ca74b0d3c54b53a3869e2a429d0c5410a354e7e29b85391b4d4e7629b85391b454e6e323920ca73314dc29c8da4a72f1c3c384851aa71b06b4409933b26e6316420c825d102606b499d93731eaa4e349cacc910d121fc44dd885f0dee30dc29c93938ca61cca9c8c73309ba18fc9c7c3a50c1d4e369b98c8ea717179432b8632a7130c6c9c3c1d901ee06629c2c3a50c254e0e1c98612a6f7038425a5373a6e609bc135904d04ba) (q (ReplayFast.packedGroup 6 0x275a1b9c2f522e10ac620c931104ba4c6497c933500fa1bb49348faf08f610ec00c8393251203742a293270a720dcc75b8fb50dd60ac27d7c41904ba3ebc1b9c373265548e691c86709f5f4c4437693351f5d1bb698883390dda159405f839f08754cd61cc848308753ebe20c9311263209747d7531ba47226ea7d7d2f90a8a0f2499385391f6e3ed41f58faea4d31594389833e8ddb09bc13593112632106419c83710aca455c25c870b0e1e134c1cf843b0ec602bc23d8483090e410c10186ec9c5f14dc2968e2f09b638b2376c25d25f21bb4379863f054a010c01e9327263649a499a531b8a72483442f87fd107a137498d83af19014c6e8848c84a4d318f4187931aa4731a3426d8c408ddb09743b192f90dda18cc91c8545264e49a499ad3a51cc6136c6435327a6b230ca98cc18f0aca4afc269839f04de10ec3b180af017e410c04a81c1037e04641025311835a4b04103c207035a0a8c22c829f0dda185286bc19921ad081e3b1875f040e3162986c2f506ba0cf2103c207261a02fc220839f0ebe06b482684192622076c0ef83430e1a149498053118ebe3d5405f84410726106419e834105ea05ec96f8c8f08ca01fc63e8c070d164bd43a3886f0f422054883910b15214c360d6930d06820d0c17a875f06e20b4c14f530d835a081c826819900460bf4220833d01821d7c1b8935d08324c069a38c7ca5c30cf40ed8198840f1d8c10352df88ae1bc415052db8e6a17743458605a0821812969c91925631f3414f4207835a4afc0ca842b00fa4ac400b800900ae081c98652b1835a01f42158427257e06540c9875f25620cf48b6835b181d4ac617d82f511ee4abe3e6802701320a8290bc7350bba1a2c90b516d8f9a45b4061518388aa11ec27684c7098a11028afd2b10a4542fe39087149cef11ec25a4a658ebe097496f46758e4a18f20ffc67525b64dd413781ff0136204c364924b08f611041d086130cea07fc9ba92db04de026c40986c900fa3ff4279811d23d2152c33a81ff26ea4b6c137809b10261b24925847b088201f47fe91e903a612d407081bf067648943908764902701f47fe84ed09de0e4c08a802683a7026c137807d26ea4b6c7fe826b209a4abc364924b08f612b4061818703a606fa364c07d072613ac013818b038107fe137807d0cea4dd496d8ffd083207fc1e084ed0d921d8c3b0854313021794532873525ea4c02364c67504de07fc9ba92db102609bc03e8ffd078213b4364854a936f4794889939a8d9309bc03e8ffd07821b2427948438e6a26ec3b685d90dee2184307863f0e65204e03e937525b63ff41e084f309da413429f92cd01de149438486128d93044496941ff84ba106436490bf0d9207fc137807d0cea4dd496d8ffd04ba10648c1931125c2136c884834f2746210c9a98a8e8ff719343288c348d93392c4db81ff0cea097420c915f262107fe409826f00fa19d49ba92db1ffa09ac826825d08324abc293853f0a7a4b348c1802305fa4d74220847b03fe1b2439087150a4a176407784f3074a39dc96b87fb26b219cc329883f104e480c60352e98c9a194456952db80220f0c04c92d5888211ec23252cd80fa009c09692cca55f01f4276852307860e4c9578026a307204c137826b0cea09743af9223136e460c364854b04d609bc12e918326ea01f496d826b26ea01f420c8393084a13cc0b4815f02d64b540f2835d26ad4b9e08890bca3074dd4826807d083213b427783a508aa0e4c2208027015e04448c1909f25c21a2c26d9109107e209c901863f05563d6a970d34915294b6e2208027017e0bf4088833f0202050c1b852d581861f3404984ad01c91b269ba904d0a7e460c364522380220f0c04c8441094e1192364c12d0d91460e826802305fa4d74220833f017e0dc2364c07d09e60e4c01382fd02024d74364833e93bf07ac4ef50298b8612de25b8732902709bc33a937500fa40a47fe8675205209bc9ba807d25aa19d4970825d08324b9c40990bf8ec2460a409c67525c24b9c96d8339067605ec12e84190eca42fc3ae91050e2e204c9d187fb26224d64846834f0b062a3a85fc4870e92488c220481780fa13b42778393217d204e39a92d7102e204a970c1d125c206642e980f109dd4b9e96d86751c9640a4137937504ba01f420c92e701e2066401380ab017e0e4c25a84ed0a4e39da973c41909de13cc29384551cef4bc496b8e7726214b6e33a902926ea09743af92db25bf4bd496f52e183a2080c0cc80af0046110296fc75f136e106426d934b15294b6e137807d25ab0f0427980f125a74e04013515f953207ac9a85029801a00440cc80bf088119d603e84c50856109c2b2915f268640a478d809b031a06247b6933504d219d415280c301be038c8b0924b09d64a843b25127868e30427b6c3c3224d3c6e262856522be109c96f93431e3606440788859264e13ca78dc4c50aca457c03e92e1205205ec215825d266a08744c08419191e3d247a88f6d1e3540a6262856522be109c215807d25a606340c487610ebe40a41419335015a0f0c9a050298ebe026c9a1821d04d2465c4c082a501861c8c823902901be036c0719161249613ac1558bfaa5a713142b2915f084e10ac12e807d25be4b8496d92d5004203c414184f305820f04969875ca5ab097403e9335043a465c4c092d38e46) (ReplayFast.packedGroup 6 0x1d8c0d641cb8ade15ec6f041ad839606b45ca834d24fd06b60d681ca840f12f48d141ad85624ed41038a9d18e631f425e8537035a31244298c8b186e0eac9339082835b06b49dfc09b05454c661d99134a5b308ec98c41cb83960ac420c93b50e6a2e5441f8c8518e60d3426d8c0f10ae097417a880d25b14ef61a6886ea77715bc2ba8c689baf15bc2bd85751bad4ed62b785751c91072e10382b108322a746428c7318fa15bc25e8537276a31240e591e305b22cc29dac68b0766137440087f510821144884807f04ba0a8a103c207191d4ec629b8cf4a75b0bd41a1930d03314b6696c8342840f1cd42be82070d160d3c9d5c76d104e4a2461b50d785ea303a338c19921ad081e2be81a1056219c41038c850ec60d3c93f53a38d1e2e52338c1a1087a02fc21f8023033215f497a904d18923214607841905ea0d0c12e87630ce1435e86b8340a163003c85842b18ebe0ac29cac57515554df641a885ca63f219441c861c907f1a2c3478b8c8f8f185430883c50f8d0ac61588c588fa714ec61342b1856220fc3e99359263e2a729acd34b084e063c96085650e1e1c4c19f8613057e11641e2827d037e4c6c00b91faa4ff31f42ba927ea63f1d8c98f534985ea4cae393831ca4ff3d545ca8c7d191e30dc347853710de1db4607880310c20bd48418c8b0bca1954393860f0e2a0e9493f531fa63e4cac647533b899647b2995c7d30d1e3d542be834f0eda218463e8537186e420c4298c8aa63f0ac45ca429980fe0a623e9cc8f0fa620fc21382b108324c7c60387630bba1a2c5be834d26564cbe2ba8c04a65726ec12e92c115094c7e98f8b95069a1d8c7aa82f526964cac2ba8a9312324cbc0c792c1067e0afc1ae827d22fe003c048813303ea06fa995c5dd0d161efc4dd882f04ba4a24995532f952624640c792c1037a0cfc0e080d323f54cae9608a88a63f0bd49a58a95123a063c960833f057e0d7413e917f001e4c6e04881bf26fa07023e9c2b10fa54c4626592cb8e52052c28f47d3991e1f4c60752c985ba0b5406152c7a0b24ad2944c651231d210e0f58a008fa73d541a7857d0832321434584db0e8e09743e987a1257e05ec17a825d067a0d4c1a787630afa2e5463e81eb22160a2c1c2483f8ebe20fc960928910862a34944883f2622210e9608842a513316441f92c1153a0ac494484191eaa31145c8869b06a2020c43787f708a20eac61952398d1648e2944c2b1116e1cd45ca835110de1fdc20c8c49010611441d58c36916f1a3c3468b82907f22dc41f4e2fa58e4b2495e905900fa4a2245bc2b1116e4af496492c70af615d42be8e2ea5134b2c0c79181037e030405f8431208615940e0906104361c2c90f932e9c5f2a2c7178c3e916f22dc41fc2b1258e4a2412e84191872315462885dd221220fc4139348a6331c9c95a4def9bde1a6434b8bce9bdf2fb434d8deea4731a3c3468bca9c5f063c0e081bf03ee04ca45bc8b705624b1c94492bd20b2097499a84191eaa48e45c88c4515321a6c1a6818f038221bc2b28e2f0206200c25c84dea47348e41a68b8d170629ec1d99109031e070441f856502061ffc25c84e2a47348e498d84db0d3a176454a933b031e18f43858564916f0ac49639289116d38be20c91570ec638ba45bc41904ba22da963c02100464b1a944d2c9275210ec821821d0a5122de1a7932a8a530f2c30942b18ebe0ac429492bf031e1d8c45b9269989e15e454648b78aea15f49ac4529a632109c158807d04d614a498f9395274615e445b80c3251249a41ae8aa4a74f015c29253a3a72a1d8c70d5395856215f42ba9319084e14a49ac4add95ba4e5456b857715d54e562bc857f1b812b762bd85750afa2b7298cd31905624e464218a8d262315fc61c48438af615f454542b190863154988931910862a34988931910860ac497b873518721a343a393bd1c424e0617a8bfe90871d7c42153798c8648329acc7631525210e3b18842a6a31a343458c409087210c1589367164d210e98885b710864d44158931126324d649b38a68a6b30ac49889358a6cf0b6414f53598a6e07ac1a7873518921a343a39177092a38849a9c2f517f538863d087d303d60d3c1a1833d02f60d4c885838500fe0b24150484385624c4498c8419108631e4549834f0e6a31d461f868b1c41210e4218c8e9c4321bc1d987f71c413ebe06b809e90870ac49889319257e15844218a9c9c43114403f82a29087210c607834f0a6e1cd499a8e210e4e146c9a985249087210c54e8faf181d210e1d088430876003c0579313813e0a8a7d7c2f50e2a1ca429b8735069e38866248c851f5e319a421c3a10bed0ac63af93110562210c3b1825d2632214c9ac8dc515de385c71081eb1afe14ec24a931321054d6697b841918724c9c629484385624c444219350a6af27348f69353829615329a8d319165a196c16c915384b643fc15248538bca214a421c2b126224c6412e84190ec6312497a868d264e26ec42185d910a7195430846718d1a4c9c338869d1086195442948438e6a21bc40189bb0e0231dc29b915310854d2e26981950ac94d268fe8c26a67f01fc15242b18ebe0ac299dcc41190231fc993c68d26cd4be629685391b1944fe89f84e485631d8c1584faf89761bb61d9869723450ac620c93112632097499a82b109964cac1a78a851ce6))) (q (ReplayFast.packedGroup 6 0x1c4c385940b86be0c6aa04c3c1280f0e4c21d540585f617ac38a4bf797ee1a343478bd297ef2fdc34d8df8a807160c44f8ff6979f2f3c346868f0d122f42a00c499092a366a9e4c49927914ffe3878980a7fb1a3c3448ba8a7f71c9c11d85e50cae18d29fcc6eb0c2942a639390a8a7ef18fc30a4be98d121a3c5f453f58c7218d49f9c48b07c14fc605e81e320c14fbe9d184eca64f0f049938612a7db33a42b88cc0a64f1c3c99353eb82f615629f4c2f5258d4f9e39b8e52a7cb040c0f381bca7c70bd41af833ea7c30bd41af833c840f1cdc10353db85ea4f661af8723258d4f2624a8db69c5f4b049ac8e2e9bef1c7c9474bf5804e0bec9474bcf979e37dc34d8bf4a75b0e4c21f4bcf8d261a545e753a38e1e184a732ce650c9a194c6d54e659cca19446db4beda7461a543488beca747399434c8bf4a64f0f0427993750e2217ac1d093d7088203c405f847b27b20662980c719223d4bfe31f860e82a3054429252e58aee15b46ee41ab8af206aa0e9c75f03a6323a96fc57925c94b369d4843ea58f4b1c19e52b18e4e4abe2f88714a2db0dc483050d78086035404e41d38ebe074a132cc3f0ae231a20e9c76304ca074c21f8393073e06b4957826503a610f421f802322da4f4405f80c10ce2097420c90d718924bd44299327191545b613281d3087e0e4c1cf8023004a10f406081ad04fa45b4957c4f3238b0474505516d817e030433841d38ebe074a0ffcff1223d074e13281d30042009422080c1017e07fc13793bf0ce107fe13281ad0ec610640ff93db238a45b2911d059067947163458735172a31cc63e834d10ae20347fb918398ce419c505516da7b61cd46428b9518fa214c347834d191630dc3f8853b2389205e387870b25fd1b262b68c6c83ff09940e98025088202fc0608021035a1d8c20c916d276a4f4c41f8c850bba4ac20e9c1ad04ca1d8c9ba807d102e488c7fe81ff01364e8c40986c908ca13cc96f811d03a6152a0ffc1ad00fa09949ba881724463ff43b1841927a607fc95784ed09e6460c9e4844100464c04966518385ea4eb40788342902f06b41328763102e460c60753df869a2e3a9eec34d17154f6e639856d18f9460e9ba807d05ea460c9eb818b27b23ff404b83c308c94f6603e8f6d004e0e4c23281b709e54f5e1a1833f057e09f28c1c47b2036460c220839f074213cc90593d5823a152a9a3cc6b0ada31d240bc817181d4c0629f93d32601205e20c81ad276a09943b193d30e6a41348b6883f190a136c12e9375102e13249d6481785ea10649a3852709da0f0c40b8342a68f4ed49e9876d10c24de49e98c7d19164d1c3938a0b0a7e146a9e9d3d3152615cc63453d38ada15e454853d1a7a215b42bb8de0a7a337ac2b88e48a79b12542e0500ba0161cca9d7c11d24e94e8e1e093aea69b0bd490552ff847e18f2364c6c910254b4e01082fb251e0cf43938370a56319c412e89ba87f3102c20283f91f794abe22c82a2a43b1c4419e516d87824d349d484650882030405780bf17ae02740068670a2170e9427947b5898a1ed2532c0832215182632d861484cb06b4304826488cf17ac308426584ca1cd4233916d035a0f0478d84c509e6040c2768527256e15940bd8a65276a1d8c3b6886f10c21e7c90e81ab1512420c54b521d98ee420c616516d88ce29943af93a29e37179432a860e94cb06b426292b70aca109c0c9807d1e364d9c46592b088cf29940d692b708cd388638c8df494cb06b4262934b0aca1d8c132817b14ca1cd420c834f10de1e7c3fb916d1c421d7c8858c4901062e528b6c75f18fa0d3c88581ab00fe040c27992cf078e0e4c82182a50bd64bfa532c68d0ebe3122408c53b184909964088264923b1c9438a4811835a182695b84670af218223dac4ed22760e4c90e46a984764d22132c1ad256e0994233c75f15390996408883f035a4adc9da84c50aca0c8c13284670c131d7c3b18c7c88cf1cd4437879f0eda209c43084c50aca05ec9a5807d0356040c27784f30a4e0e941e18467240619443af8c3688cf24746178c0721060bd49e78c7e84cb20fc9da817b0e6a1b4c20c87630eda21bc43088270f3e1fdc710910b03562994081921709b613bc27992cf055a149c1d2846726f2182435487b504c938865c58c3f010611440d783a5020613ca532cc4101062e32408d3cd035a13142b2934b256e2994213842b032601f4710857911522044957916d05f60cf41ad8a849c431d8c0c9891910224ac2532d3cd035a13142b2819326964adc532842700fa388445492b09c43109c3b1807d25a6109c215875f00fa0d3c39a8933190a4abc34582fb1c421d1a56fd3d10aee15e456f53d19bc615fc58153cf8e4e4a3a9e6c1ad256e1d8c3af90d6a6a34d4461f857f15254d462bb85791515435e9a887350832312497a8a9d190a31f42bf84db0e8e097486b8e20a79738442b88dc897af2bdc13e4bd597aa15b45eb4aeba79615b42b98aeaa797382c2bc8ae8a69b11ec80d844107424d321a2c2f506894f2603e80c1017e1094013837105fa0cf29e3c2d9054906b63af8c590ebe06b29e2c6990fe149fe2b7927ea787472c90153c1875e463c8e5d1cb10614ed61a7834d14f50ac62be82b0a4ff0ecc9af52678ade15ec61e47e190361f8257bc5eb0c2506b60d68c8e856315bc2ba8af6835b) (q (ReplayFast.packedGroup 6 0x1f405380b5236d22468d281b30ebe16b49368545078a0ef45f4947f0e9a015402b805b015202ec0ba84b511211d36a109425067a1d34a3e4be98b5a151498685ad03661d7c31f926d1aea2fa41de83c5234a0c4ca10942528fa1c5c38f874b0e9a1d241f2942f067a05ec0c382750e56070c6ff8205015e0384220c44108c137fe0f381f505c2030c5ff93bb1bfe123c24884b70b9137fe1d2841920364d7c7d28c708e5702448a1845b091e030a189c35f0e4651ec95a41b39bfe16ac2d6926d0a8a1d9476881b30b5616b43b281ad24da23dca37872a836706b41e283bd05ea519ca3f8343031606cc099831300aa015c0bb4ed18b5a151476892d3261b015402b80a9016e4c3c0ba8204a5a71d942d6926d078a0ef4a354ed1a4da0ef41e28dff234a51fc2d585ad0eca06b42a282f5261a0d0c768946928a20c4a768c5ad077a0f148d2947f05ea0d0c0c584d5067a0d6c98685ab035a4c3c0e18313284a4b4c22d90c707ca0aac4fb4dff8b5a49b46ba8545077a1d942d581ad0caa1bac32d83e508c231f443994551da23f647f183f7163935d66ff85371ae94ca62ba9328a8ff4e34a24489185562242a3ec02109aa5012a3dc05920b251e6a10833ca8ef005c10f8275018551cea158dffa8e637faa3ac5750ada3842a24d449284937fe6ff85331af151ce29685391b0d1caea1385ab0b5a1d940d6926d078a0ef4a12802109aa1cac3e3547187c218daa37c3c5077a51ac81c872b28e251bca12547180f202c40598371285d51be08683bd003a1f1a395c3c5077a1954375872b08c2501403b9424a8d74694a109425004217ac26a871510a61caaa34c1b5040a12b4230545180ae01540ba4313877a514481c82f528ce0ef408683130f8d519e03c801d27ad0c4e17a83c5077a1bac32d860d08c21c544398781036e0c4c0bb545185ea0f141de91a5284a00842f584d50e2a17ac30886eb0cb61184439817902ea06d4189c313285d421e070908697d351846278c5d18f24f749dd871b17d2447a9d1c56d28d149b6936875f27464fe605493f8a7474e8ca1cc5e90c254e8e96a93a300ee025c386874d25720cf29d1d2d5274601dc04b94052849502638c8d0aa4db16ac9368764a7f302ec9ba84b508b94ae65eb80b904ea5092936c5ad103f06b49fc845c8b5b515c2d69409078e0efc40f926d09861c848339405284e509492089f2a4db16b41e09409103e1d7c1d28bcf257251b4a358bcf27b6516c9369466a57331a462e8c3f18f2099463d8c2d2872107c38d8533092e4ae42265409898a4adc0c78569090a5022a0bc53b13ed207e40f8764a4db50f43299416a0d7126424e8c24903f207c6075013823a41ac8cd81c0903f16b41e383bf05ea207c26190670e524d34a13940527ae50940c380bb24d9207e2d683c118fa51b440f817b27ae0d0c9c688530c7e514240fd46d28aa50c47aa9013186e1254a378c5b18c6107c40f546f8b8251a44108b8928c61a6c3f85013987a30ec2609012a8db14eca20c5311851404ea188c4528ca510445b9012a8d750c46328c4718e2323461a841f092a500aa34d0b50b06227a9f7c41f092a207a2d6d45727de16b426292b70b3e4f5297fc5770e66219c41285c1093230322d6d3ef0b5a4bfc993d06713e54a6e94d86e0a5ff4c9c97f93d4a8cf50c4a308733223e217ca26880f28ba518c7fb841f28cb0d345c15463869a2e22a2ec34d170d4c9e29384f5023a511297fd3ef0ebe4c9c2d692ff180950662ef869f0cdd4bfe389870f0972516c97f943128c22f3c399911f10be511ca269433282e05ec846941928b9518639b873518dd516e38d8c00a64f4fbc2d6875f28b64c9c888811520ce1c84261905708c6024425a80bf0b4e11f40a84fa5971231bc6158c6d059a127434f8fa4a8bf0d345c0481f8ada170440f8556a8bb27f42c189fea8b74ffc9eac4ed27aa13caa2cc6390c6608e4366545785de44aaa2acc730b06319aa0bd431184a30a4a0b8c2aa7df4fbc261906709e604a45055453816e49b62d8926ca8a350c47aa93b310be2fdc3f8944f869a2e52a26c34d1721512e1a68b10a89302e413e5445a88a2802a23c34d1725511629889fca8833114a208c3ca837506c19f944383aa06f2a20d0b5200a30eaa1fcb2f0ca62c72a1ecc8d2877194c6195439985a194c63d53efa872152c9f75439823a50de9d184f2a86b1a6c6225433901e1fc41a68b91170640145c454318aee15b461e542f867e0d0403d9420a85b01e403d8340a85714c429d8a2ca853130c85f5427814e02c410291a8a84b5084013818b27ad508e9f1818b2845292651885331491508e9f19223030e054aa10c2fb05fa009aa0fc5eb043d41868308341015a4af410281be8fbb413421e87dd0a49507624e8ffaa83706f40e080d30409505e24c9416a83304740e093d720d6003c0505417883e500aa0ac7370e6a33baa09c5770ada32fa96ad2d508c5504623d8440a58f118c06b84b48b5b0bd41af872327c60cf40c385ad04fa4b1c8cb45ad86be0bd419e922301820b0496294110b5a1434276541189865042999c71b19b946560c7842b0e961d4c8ca933320c1488e17a835f0e46488c19054118e260cf419f81dd17ae03042d652c78e261c2c1af92c6a0bb0bd4962835f0e460cf482e8714a81f215c4069004a81b) (ReplayFast.packedGroup 6 0x488423253758ffa4dd2a49c80510b9524626085830932107c44f548f831e4a941778fc90eb21f22a46c3b3075e35c2a3dc527100649f288dd11b08994c6e0c784c5263615a47b6947aa917052c80392caa91339242b78e1aa90f025c0e1477780fa1ddaa42c18f085651dca105435840a50d291dc53524751fa63f48830a60f0d345c64291893245da144c5dd0db60a24148930728fd520e03f900897db2fb4344868f0d162fbaa40c57517a951fe2ee866e8f7b1ef48dd547d82b614827e4cfc927ad49b60c787c90ad249b43c048338e6a410490147bd8f7a20caa3dc42b284151de08c8097038140261a682cd201151be2ba856d189948ee24e923aa6d347e49b44f0f8f7e1774787531ba8d6519c9eb8343067e003c00b8021057e465c1b180c3098a4c6aa35c5a3084e159aa34d2150cd9518e322915ca333063c8cc523990d60f326f7d2391bdd51761ce83e8a8a30ecc9e154498a3e148424485b0a873125c2265435837a06fc0218132a86702bc2d953bd8e6a1a3c9de53f9817e12c205dd0450175423e20c908ea7e30d349f246dd859a0d3436e489f8ada227c2a953ef890a10f29f3c4cd0e294f963b693a78ffe4dd697f84dea6bf0b344285359820641e29a7c80d0aa94c3e0928304a5ff040c1814855904a215295ec499092a36028f2d30d229f01140e04dff8756468a3ebc4df27ca473a2d6c41f23c909f61a1914f067d09d616686da835b15ec6f440bb8b5a09f40c780bb1bfe2f3c0d687d7261e467c9f1945b263a2ffc29b82750b02302c39a8c0d17fa126497f92bd0b8218fca2e882109761ff49c784dc84eb063c2b2871304e94c762bb857518711f5e13e818f0fae31f295ec7f11042063c8bb85c103ce16040df92bf257a159a987c0bb0b5a09f43b28dff831e1d7c6ff82750e2615a49d4925f890a10ea13ac275068542be08181bc9c5f1c6c3b9852a9c170eac2954dff831e38bc2b34dd790ca20e430f478d8f1a04223ebd3e318091d9e3b387d707710c4e6eb8e0a84fb02ec2d6827d1bfe141c8578c03286222dc5fe8bfb097a0eac1898207083e5132857c5ad04fa2ffa6ffc8b70a0e30fc1328c2d189e4c7463443138756125426e844d0fea200213ec0bb116e16b4283946105ea37fc9f193e102f61d7c13e8581261e499c189934f28c642bc92f534fa4ce22dca3084bd106e50cc40a882110de17048359446a61f30e46138c4d18aa4fbc6274dff8b5a141c05d930f289e499c45b946105ea21bc3f8881510be497c45b934f040e05ec1d28dfea4bf499c61e8c2b0756420c8d1925f18d922de45b943517214d3e8838c49083e323a189d267187e30b46348313263b0eac9ee8206a61f16b462c4837897a20da13ed2c5058209f213ad3d7001e009413a83cb17ad4c360de81c101a60282969c4bd200909f65eb827d2557003c01283caa5071cdc39a8e44a4bf12e45e4516f9c420eac6da4e0b9c1615dc2b68dbe9c1737042b88e0a97cf1be48d14bc98bca45ba4d7cd630aee35e2285c73527cd0c4e189868d0d1e2f22189cde70d362f9a0d9c59f230102ee18980bb0c7e142a05dc5ad0a0e26bc05d81b30626467c28993e3035a1d7c5f4925f074a0ef496992ab25722c6292fc3131bff06b430949af81760c4c9f1925e91230ef4309431381761d7c5f481b30b5a063c2898891074a0ef46ff89af06264a0c95c850725a646e495552d3897212f485f891528414aae9dd84dd1812200c95552b98cae1842941c31324bf16b45ff431381761d7c5f4818f0a2622441de8312a36f14dc29c8a309bff1c8438787110bd617946ff94490ea60cf24d7c0bb0ebe2fa40c7851311220ef41898b189123063c28980bb0ebe2fa49fc8af72872509240fc7190bbe497c9cd47d38d2a447a395c71919a9183604b931c8a27004404b83c525a9143e70d853b1b0502ee05d88910a1718440d6c7110bd64f5a05dc765103e0ef40c78187031606b428580790b6202ec3e3450b83661d9440f83bd078a06b428588531bfe1c24308450b835a26ba283c5070a6e1f4a283cc2d0a72313a1b8ccd10a7232ba0d6c1b30eca207c1e283bd0c1a1bac32d81ad250611840db81b510e601e40c3818f0b6202eca1083710e2a142c39491b686e3144c50541ad8eca196c0d9881f0dd616b40d6846110e606d40db80910caa1b8c306818700f20f141de850706e237fc3868729067a512413a80170e56143c8dbc17913e5141e43981b5036e141c0bc8a0a8a0f1534283816ea32b27ec7d2c537140137fe0c58079280a48cc9d3942486e3061c03c83370e2a1ca41b880b901820b0ca3b9424903f207c30a934f0dd601dc04b845d27524ae48a08342903f16b40c78187103e16c4941847f08b906ce2d681b3031e3e946ff8753067e0d04389871105fa01ec2b492eb232937fe2d681b31f4a063c93685b3084e46dc1e2856909a602ec05a83bd004e1c4c6ff8342a4db02c49f851b788fe109c22e4fa5a6b24b0a6ffd38d11231d9432d8b308f0312142d9474d859a451a0d9d26d03661d7c5f488910b5a15141e283bd1bfe51fc3a680150f0137fe93683bd078a06cc3af8be9062616b444881031aea15141d2863f0c1a37fc38b8bff27763b463b984e49bff2fa42d6903928fa1c54a1282fd0f03015402b80a901764dd40998177096a1e042304be980ee))))) (q (q (q (ReplayFast.packedGroup 6 0x4b4696892db147f14e451f52db945a4b4629685331b05381697c8d7f0a6638126fecdfd0a7214b46c24dfd9bfa14cc6bb528d875e20ca0f8c4bd0ade07c2941c7250c6949b629081e10a35005e05d8763002d48562ee91fca38b1c6c7204be3a0ce04740fb921522d206f200bd26d17da2f8c00b8473191e1fec2ee91c5135213d497e83a5241d49b605d801717c614f42a1926d2846282a936c0170176150c5f189f2a3af09748eb5249831e15a2911c23304a5485608e8172a3af1064339505f8cba095282ec39107c938a62ee866c97c7515c00b4b578ca219345ab4087897a12ec7144017802e0bbc17a8c0b01761d8c5f1801705ea0bbc82e8473172a021c2b78c02a0bb005c38980bb05ea417c82e40878d16021c6064be3802e0bbc9c04017802e1d8c05d4017860211cc648801708e60c045f68c59191e2e5404387b78ade31ca043c34d0c9a20cc1d78c36802f0c042398c9101760c040c784730f6e0d0c12e8c59034216dc5f680870af61d146478473172a11cc16680171891021e6488c8f0c9a1cd4043944f17c646ee38d911ea3031cd47124e0f9c1e15c46e3505f8b221f227acc69f1eb11ede2c6918083e34d3c42b40178176063c19f834304ba0afc00b859303e24b0c0df841900fe44243db829685d702bc2da400785d6001a00bd4670176063c9eb905f002e030c213858f258545b61b18187067d40161d983af1acd292e25584a5018511ce3b080ba852b485480242238a62292a05dc473052a088c05d8c8520fe297a239c0bb0446341414ac2950176088c17a82ef180d0a569ec82230176301c89582948447088c177847305ea3012239c4730446456e17793548fbb4fbc3ee50618aea3162239c4730446418483382f505de27ca3bfc771283911ce11182f505de2df4239822305ea0bbc601946d0efd418614a822305ea41761778c0e88e7088c389926d04460bbc2398713031e1f242d1856920ba04742d291af05ea1c3447b931b0ea6418282ec4f30382116496750098ae2379a7e4c7350ae2503a5f5c70f098e4fd241bc7250e2a1f5e2f7928c8dbb052c35445bf8be208d431c44a3831e0cfa111c22309461b748958c7d0bfe16fc60245ff98ba14cc6164223894617fc63c8e5f2256088a2ffc5ff094644ac63e93db180919be1dd84f28bff1a2c2ff87370a9e128c14a94891c3631f45f584bd27e117fe33784a30bfe088c0d987d68cdf128c36e866f0faf44ac63446dd89460a542ffd04518f9128e36e853b0bfe128ca36906713ed1b7636e856d0e6e17fc3eb8b91289a1a644378815181620dc7e485bf191d3f266058c63216a05ec9f18c8e906f0a5464747d78fae128c83385ff264e16fc50547d78dba17fc3eb93db0d1615b439b8c67289e1c6c88f8651186d1f5e36e85ff16fa1dfe607945b0d1615b439b949a8dbb1dfc25186dd0bfe1f5a2dfd2410b7d1f5e26187291f92063c83389fe8b7f482c26190670e52519c9f092230b7e417410e850d024e13b443594248f7b475c42e477f8dba17fc251866f27b631ca36ec4a30bfe1dfc60192b7031e06cc36e477f894617fc601866f831e19ba36ec5a104f919be19f84c5256e49b43ac8fc88bff44ac25145bfa446508c26189a90a1a4172251c2950946142ca3a85bf208a513c647868b275516fe62c8cdb20fe291a251c2950946411464744a3852a128c29b8575031e0d0c12e87350d164114a27876d09b61ffc20c8569258612e42c087d68947411462c4473831e0a54389870d05ea0bf493687c90ad246c42ce85a122da02e40569435290a10ec99a8011261a02840df816928f90a663949088852b088c05d829518ea0bbc05d915914a90a56111829501764f6c5d142958176088c14a829927b6301a14cc0bb05324f6c68042998a6e15d405d93db0e6a1a3c1a6876d05de0a648dd8cea85330bbca4784b9274d0a569ed8cd2851b040c8ad4223853241145c58299208a0a34a4a81b325061c841118c792776177434c8c69097a16fc6024223853241141af8c04810f0d3426d86990bba215c41d866f08e61db441392890fe2213432682cd052a402441986e10446032c04383b30efe128a14ac64d0f7a0a522dfd3e327c205ec12e834d277a215c40a883b0aaa527c3374299a92a411414c85bf0e424fa45be45bf86be2df214cc28d292a41142df81b30e42518436e93e90a6e15d41a68c0b0ebe303432682990512492434e85fe8dbb4fa460145bf851a525482281b306be300c29b86990aea0d3496882068b77107c4234299859a1a642ba834d10de20543df87bb0eda1ffc3f8884d097a079c2dd84df0532040c2df8ffa8bff160488245bf837a16f496d45bb83ce15d49de8815097a16ec2df88370aa61b740bd8669290606fa14cc69909be137408185ff0532070a96dc17b106d46ee25e93a685131a6414487f110ae4b6c426883b0db60a1ca3f428da92a5264a4e428985122134415883d23760a34a3f549da93a1c849f48bfea93b0d7c5ff5499a92a1c84a4c949ca93f160434e875ca93b0bbc8ac8a12a9330d7c9f45495a7b6411460280bb29324114a4a93db16fa516ca4e94610a6e15d4a4d549d831e4f8c29b85751816063c9f1873516fa063c9f1945b29370d3488f864d0ebe3032857c17b215d52663af8beca92f1a643458bd8a92b41149ed8bfea443) (q (ReplayFast.packedGroup 6 0x1d8c87680b9002a506c7dd90dc81a31d8c06842d58bca218a068c9e90cb61bc481a951d08ce547c05d86e701a246bca8040d193d2196c378951f08ce547481a82d50bca02ec3739509004e508c08a8527261a03dc07e80d113e6152ca8c94a51389034683380d103ce1fe4431c72704764fd23fcc50b180a513c5fb93d128aa473a068c1c302de028606880a08dcf4be447b42d593d21bc4a8f80bb0dce4be416a4265a862099216ac65b2a3a119c81a9509004e04544318ffd0ff20b5281ac5e9077e183a431c86305ba5462373c6f113d2196c4f9811d29da547c96688f72a3a119c308870f05ab0474277906707ca542416a951704b640d40e142d585ba0b54373551f93d23d5e32d91208de3214c3784a5394a63e641c18f56aa1f15bc2bd898c8de327a432d86f12751522605581f529114ea630a86110bd20f2a3fcd3a9259a52d482146f18ec61bc2103c56f040d1bc64f4865b08ce1824020825b04ae0adc12382dd0c22179c3888047008a0044004800b01761fe4a8786f107ca1c4405d951f055630daa8fc54d2a1e1512431d5170386218c0569518aa3b0f1c304489b913614ec449551b8e221c2418d544d8466087a373c6f10dce5132a8cc0a1261a070c0e88204aa2f02848a29424aa2b15ec3f85513897a138aa88c1e306dd543e0a589c5263605ba3fcc7f9264e070a3fcc0c30ff2070287ec5630ad243f40ee80c2935f26bc2ba857b1ad154363938638a8375084a0d5467878e519aa85c4c509920db2a84d1a5023a509aa0dcffd2836009aa83c0f503811ade35686b7050552160e8836c90c74c9c4319484aa0b011c099550385f20db28d8d1b12a0352d4013413d8bd604f2a7fc027031650baa7ec4cd074553ee17a8298a7cf1ca49f350278e36409aa7ccc4f24fa31a2a7bc2a3054a0b4c14149e996622d2483f89e8a9cf070c0df811329cd53d61a38b7ea9e716348ab54f1989a15c461c51e1823a4782a77cc8b0c9630da6b0c7390e6a3582a01c56d2805353e39b87391a9d53b61df84c709e553aea758d490ae234b2a75c56d0aee34aaa74c6ad0d014c0e3929302a9cf01e401354e580f201ec1a154e382320122a4ac69b092a15dc8bb5425a92a1bca6f5d4251c3615ec6f5548986da06fa7c5c07d29113dbe0f1833e9ed3062c08981c090931c3c38485eb26ae149408388489dff3bfc7c58f03051e3dba77fcf69050e0a4c77f4f699de60a2c7b454e1a91e482223fc47f0b65537e2ba85c885bf029c05982dea9bb17a41de860ea5b7063496d5209899648229d4d3a90875536e15a82bb0d01536615a827aa9af097c19653f981564fe2a6ac1d902a5534e0ed836ca9130e4c01345298a52346c29c8d368a5314dca44413d801e009429440e781ce04f2a68c2bf0505533e3348266a99b0e7c21c54cb8252532627994c78e260c0aa62c31d063252c60ef81528dcb179c372437186e214eca5842eb81560baaa61c14b05322714a60c2c3048952fe16386d0a97b12241f154538a4e148c6ba48498e121c3c4249452a97710ac22e54b985da4822258c6eb08b902e68218027096202e4a4254b787de3b12a29d04328a6009a873d0eb21ce1bcaa5ac4d3031a52d492f8568a96b158c2b2843b031a410aa59c0c30b4316840c48564a837508c08a818b020206f40b1941aa96332a429b8caea95f061c1ae81ef028e0792a56d49b060552ae393948f0e2952a61c89232a8570e44a4d4a49a8562922a44c53b1a2951d6a3a9488a94f0c7407d8714a94b02b4055836ea9471ca498154a1a3861842a4fc6110e2217a42f58305293b044c013549b85e20bcc0135467877e519aa47c2f7291d4be602c80b925f152662b1836c90e301144384171828605c2a4ac0ad015e1b42372c6e50d01523e17c8026a90b1b443795483858a0912a3eca2b0a6e28c2a33c12928694e362bb9466a1bb4e3486e86f2a8cf12542e450dda1ba0a0aa26c02728ce51342475467804e030c0f78185037951362d5818d0ad150d68f3830505e2009aa12c5750aee37227ddc2c105061b8c9c64fa98e52133c17c87149ecf3ea47dd837b1ecd508e7fe8027022a13ba9cfc1c3038207bc1b6450fa73e143aa07c14b2596148c26683e2a7e3070c0fb8a0aa7d3026c23053d982960c5a9e5c11b060d4ee63898318a75715347398544a70707dc2eb5381a8121cca7a9c4971fd9294e1bb83791ea52946529858314a103360668460a6ab06242b4534f829e2732079c0f301ea1c52993c0af017e0812991c1f527714c6e0ea836e948b06fc0b481c08dcb179c30885e70d0a121c14f86e5148903e607c8520948f125452352f980ae02dc1b78316a5b7134c2b252bf8b32053c29251838d26447a813c7191c7529161518611053e023c15d9323204d28e62f382730d0228e40c792bf06820b1c3ad81e321b128e65228a38a14b1274a008d66948f0eac29a8fc4948b09cc9df4a398bce09cc3408685090e4e0c21c4473896a11920e5c1cb2795005e00b8a39148e11cc8528a44a25f31942998c34a14b0bd48954a479472005c2398a47214a44ba523c47318b241fc2398a46a14b0bd41804be38bae11848528425207928e600b8a3928ae02ec2938be313e5291661b8533230528e651c801708e644bc5ff4a3985de005c2399159147128d65228539146928e652385391471) (ReplayFast.packedGroup 6 0x4abe38f92aea6870a8c152934310b156f6328871b201556ee01184d12a9b15a4aa68562a017402c06455b98ca255baadbc29b05720d0c0ed80c2ab6b15e42ba8aec96032c042bc8e48a5cb009c0ca942ea013109c2c785629c8b4b948048e44ab6701ec03e8ed8ab6309cc94295af8546035404f55ad8bd62602ad5c64710a156a631e903f0cfd4dfe126816ea16f1a449bf5003890e400a3bcd0b70ef1569e214867eab4b319424e8c28ab470ebc4fb55a18b02146a84cd0990c05567e22d9102ab3b1a4479ac5db1e69566e34886931b9d20ce3458832ab2f14e4acb55999b3e14dc6bd55978a76384a5a7c539169d296606a81c294a3294452c43218e4e0c82941c661250556562f68680ab2717b4ac8c6b90d01563e16b82a4ab1b023c152547f859251fa913c2c3244d562e079802682a70c6418e81df294e482c0a955899402439450b558786be4b62ac2c4c509de4a462b492910ac5560e89a8f729e6f1a7479b55818d7218caabfc69d0dbd40be007902eaafb0bc4180557b878213b20a0c141004d55e621792c29edf07747b755778e3e1ae431a5575a91e4f3aab9c4cb29993d663248f58aae32e3c60e825f190d4b9e26282f5032a4b9a584c64d1611414e26187d98e52052c29044218e36160c829438b8a8613d2050c38b08421f641dc403d807a0282440c4c3110155be9448539201555b68de853d2ad7011c27651b5898246d2ab4c14b02e955862469560a9d317b4a74556781e203d42b255658d5a44029dcc70b2771558e160828287cf11f41f34f1d8476094a78ac3ad0ef93b6e2be87f096e719344194b6b9db63c540d28f1c844f089c5b7864716d5089e321864d16e502260198293044e0222ab0c2c70d99557e00f83ccaabb465c13d555b83b60ce48785559890a48a2aabc397079955568cb905a87af0e3c23783d6aaa71a543488bbcaaa31c6c655554f815602fc259415981f60562a03c47b280d0af600682bcaa9b07740cb461b8c3636ca15ec0230799090e23d8462842b085415e8242a9ab036c15b82e281ef03dca6a4df3807e37ca864c1a913ad055e0ab815501564322aa5c48307320fa24eec1eb13b918963128612aa93191c31052b98bca4ae2aa3c6430c41551686382509cb316442b24a5f94be387c2a18e58aa87052c0bb513d8b0644f2aa0c6b50c652f365db86510c96194c5e58bcd10a62f42a9ed53b291e0a628e7c579239d54e631f9539179a190ca508bcaaa7354f4a9c553fa936009c0878302aa7b214c5e88653176d54ee2f783dd0c71468632686910c0b468437b86f50c0954e65e58651176d54de23386150c220c141cb8047021e009a1d0c70f0aca15a41d0925eaa6b1c4c386851eaa671c3418055318bda18d2a97d08f136d494e9298732aa5b10dc2b1552b9ff2094aa94c34b0fe151fe420947ea6d74dac33650918b3e43ea070c27704d602ea030c1d100f20384848404d809a0182073c1cd09f2039aa90c07b057a030a9b4c27f04f6087433f50ad8bce1a02497c6af0d01171e24e869126d10a3647b8933051a1d7c497428d9202244438d88990a6224cc92088fb068e549402c8057063a0b94389831706a6221c02a9393093a217c43387c30ffa2094197817b051a42b42e185c71152079ca9050ad8b02160c856428d9222221c44c805700aa1514486828d02e9549e2f69124863f1a4c18f552591ee1c8c4995523883219faa90c11d02dd42d60be90b4a15b159448a49a587e23f1a4a4d0410ef9246629d90ad2105226648c8899134a54844a4551f8e42016c02b84cb2a3d5486394923caa3f167c292551d8afa1392a8cc8650e65545e02c805504ad540602c8057296f1c44384831ca48b0b9438348999132246492294b702d241e44a454b7a48a13dc02b8055294705bc0918544a48b226402b805502ee05d49228918a34f469c399547f95d6097414f54318af6414290fd12504e648720d5c34f0355480e04d84629c531a2c7144aeb8d1651fa158c2b115d5032634592028113032404440ef81de487a314c04f0c514f4616c825aa75f15c43b64e0b8af6382a966c0470795460e2a184eea09b0d341668384a087191c8c1503d884e158a2e1c1eb0af2170a70bd39d1afe14ec70b4fbb808a011c0dd4f1b815a02bc36649e9817a02fc36640d18d02403431e401593d2196ca5089e9002a0344770c09b278d03463b180d097ef01dc03e8462909301e403e85688de33b2475f94b71da51b9e3c890eb08b916ce7b1831a830b053429094bd0a3d03460688a0a8283523ca5140d1802a27a432d80d107824eba068c0d10dce27a400a86f10cb6119c5fb860f0e1e1c442f481850282009c82181b580f201f405890c51dc106164f4865b17ee183c2f487110e1e0344233951f002a1bc496a8077004e0434826810d13d2196c30785e925aa1bc40c280f7036a16cc2a281728b6717a4384870f1e3640f422e84a721d616c44244141821a4b6c0c681010ad205140a084270b652fde49a8bf70e221c3c00a83bd01a227a432d87c7021a3eec826c1010286303a7ddc7090e2203dc7dd8c0ea07b413481e8524a1bb050c18e4fbb863a0c6c11b8f6297ef27a43fcc65b0c211bc61e2860881a327a47ab80ba81730244230401593d2196c23380d105b24d9c42986150c220a9403d87110e1217a42f38045011e))) (q (ReplayFast.packedGroup 6 0x176caa348c3a91e271245fc14f0e52147a45cc7370e72353245ac34713e922ce00883e29163052c2a248a7808604d2451c047026922860208068913b339c2c18cf291270d3c98b48858d5a54c2441c34303b60cf20f9c1f30bad1b362ba857914e516c62d881b5018518a607e81968a9f0d3c1a38ab6883b0d341a78a80870b0fdc1f58ec086af10047ea41c78d1a3f22040c1eb2101004e040875f002618fca5089348347130c48e413386de4f62036c54f1e2615c445a4013826619444688013026619444824013802625ac8ed81330ca202040368737016a007c03d863f113a23844b7896129d21a641a4898510ae097c41d8aeb0d3a24f4176823b0e4e4224a38416182524692099c91f11ae0204009806d0266253c4b5896523b623ac1a4873705da41fc45f857302fa270c2388723137e0c64347825f06a64542099c94f04762272040c0811109041e2f2938e810318fc04089870c8e49644c140818c7e192c3299259139501b603691af026601b48d78357034601b603b807b054605844b5806d23b21b3400980b1014e2f340d888b91106041c164808111ca54e446f88a7038e1fc410188e90fa214dc0f59317070a3b942238f4a8103004c0b086cd00da2f340d88883020e0b2420e862901060202314d0e5115d1076872893e810325ac8ec88b901021efc3dd829712d643944ab825f127106c608d91a4820f041c0e381b111763c4446441c791ce3c4447a41b180da041c45c86cd179a05844b591d9016602c403e807910de1e7c04081c71e220dbc2b487131332020c4b6807700f63bec77c837b25fe06c20e3c06d117205844b591d910de1e7c366898d0106071c0d8810320f2251a0e3c16112d601b403b807b010226cc1c18ef8820f01b4366816112d602c4053807700f6080c040875f036a263447388bb136626ac04181eb1dd90206ad9889280db1b340b0896b016602c4053888523b60b848728369020e256c32981c7083a238403e807700da01ec03c82cd010224fa20ec96b12c1071ead989848103097c7c48f3f1e4e3be47c3841d038e03b404083550c51220e4b5834f11620d2445346cd910604cc3668be89107220c45083568d9b01e403e807b0ad21c3c34286cc9143220c4bb864b11aa4ae44d846cd80f201f42b4870f0e161ebc05a80b3003e18fc78883e10d9a18cc4c4864b0ca6272a44ed5cd12fe192c4de41a3a35e214c0d1489b8162029c10148978aee0a4244ac7390e6a25a2447c88f0a5a14dc4d3488f933614c44cf4885910a194432989c0910b261c326897e910701e403e85670b0215a426584b9235e01dc00f863f095206d423090191aea2214441864b12ea41bc4bc48858e1e1c2caa04883934641bc4dc4357935a19444bb4323893217220d7c23b27b1068e4d8864b12ed0586ae9875f126904be25d852d09bd004e00981612b9e04bcae58133936a194c4bb412f9106476c09983232b660584ae7863f0346191c92c812e8267543c44440139112543c4448013060d04be03b80790376230c4e38f1711dd004e44181610c7e004ca508930802704bcae7801300ee007c00d800b003a194c0998905025222ca097c1030e6e220cad981610036002c0d08573069605f409791db06ae5754437879f035e225404188849107058445141a380ee01e40dd88c711e63b5a0b0d5cf23522224ae781612b9641e44464161ab9e262c0d1888302c2224c4b591d923b62f3444d834f0f7e21044428895113a225c45091ab111d226e45d88b1117e22d446288a7068e177420f825f1375224e03e807b21be53a44e741619106068cae7801b001601ec096891f02c2190ca7489249107068cae7801b001656cc441812d02c1220ead981a323b6225c441888512d6224c447825f1141224e4b5889500fa01dc03d807901063bf4773841f02fa25a20b0c9171156242c496841f02c1068e44984a91136573c3258651113a12a403b801b001601e4aea812f0a9a068c42988c28347068c5b5498b802601dc00f800b003a262c78995d129ce22ec2b8856d1e71574648b95d10ada12a448d498b80ee01e48d795cb037622e645c857d0afe15e44c584a9133d22e645c857b0aea3ce645a84a9117925be2b8856d12de12a44bc4f138af215cc8df84a91355058603e807700f205847898f3903523ba24e7c9cf0c86270a789c07d00ee01e40b08f12abab0f045fb55d39262194c48249638e6e1ce44b1498faba6263c2b6898caba715c42bb89aaaba3245c2b8890a979b26444788bccab9f02c405382050ec6573a451c89d0c9a228aae7c8a30ca6224aa87c96b111d2676a87899d0ae2262aae6c6510c86260aae5d1af002601dc00f801b00160074099c12f29ce04caa34c41f0d1a51a42a95231816a007c1f041b5816a06d2837c57500fa01dc2308bf709220e948374f4b80fa01ec03c8f4b06523ce2772c07700f601e477283291dd9274e03e807b24610ff638687110c65042e31f83fd02150a8617182a092db25b412f89d29367258c12f89b2a62f15e498b55c980ee01ec14e52a98e1a4aa21a2c07b00f20d7c1a254e585ea5392ae3c4eb079d44de12d82a305c125ae03d8079226d23ce47989d104be25aaac0c71f0bda5602ae2c4cb0ad5570e2f286330c7a195c10a55c184760b6432c8252a4e70f049398980ab7f1cd4346857f0fe1) (q (ReplayFast.packedGroup 6 0x1dc438c86930932410c1c086e0805b50ec7258c7918de315429b920d10be1ff42ba932909ba12fc6198867104a21943f3849d082e172401681eb0211162ea1d8e4b18f231bc62a8537241a21943b88c33093a3fec5c8857510ce20942e481eb1532217c38c908d09ee1ff41d58c4522c2040c8d9858aa87b50ec7258c7918de315429b85750dea1bfca308f51234e1ccc0818867104a50f4a8154b385961a9436d543d9c9631e40f381eb24862a62637cc6f0da6392c3b24c6f8da650f47258c7918de318c2618a07296614fc8338a9925e207aca638c450d261264a7094610b8a16049658c0aa9c3167c95193352259531e26186d31c9631e427689b118664b5c29d849d29c21bd48bb43238aee0c8a637ce4b18f214c438d873310ca219c3b888252a622a64a638c450aee1a4c24c8c6f0b921b847a88381223d531e7258c7926ca392c63c85310e361ccc43388252a622a64a63874110ca1dc47fd86e117220b241e854c78e66219c41288650ee2392c63c94c71ff617245c881e722c2047450355319c9631e4298857903d6540aa94c2c909221b82637c71b1c9631e4298873310ce20942bb8499084217046378581256d543e2ed85e30ecd540e9b285c8a9d31c64a73c6430d32447a871d0e320a153861d283c119021944a67d11f0e661bf490754c79c964d9463c54b39c9631e42ba857918aa419c54c4f018d263c02a46c23f043d48ee2ba923aa8fb4b5c3f85471823a05e23dec7bd0e6550ae2a19064a70f4e1c19f53898e464f8c17a835f2711506681f845ca80f17944c04fd587d63f5298cc57b263150061a7876ca08319142ed869720823c529ebc3e51fb54f3e2a08522a1c7438c30153cda5722cb27eac5db0c8a18724e1c9c31fa94eb65c8834906a2307c05d8a98a71f19b47fc833ca6c30f241e7804508c14cf624e8feca63f10ac1de8462925b120449653179dca54fa988c42f261b1a14341870f0e9e158a97fc5a50ace158c0ed870b0eb9457e87e8435296528fe35c9100945b063c986478790a644843c3936694571a1433f82c10d9d1eb63d68533147d1eb6515852d1459147602395c688ab13148d791bd0a7a1634a7990f52ada03c43e7839308aa14742eb87ad21f2457c17a93cf0f214bbe13c821ea533063c9eb48b386360c7416188b28cdb0b0c1234295883e0a54336528d86a61d72915c59f26213b1634083531d8947ce2cf9200883b107483f945ea3b3167c26588c0a36f26243878992a36b0e94ade51ab9e321a128d4d48d1b020eb46e3518d8aee4f328c4c4c5085e4a44279516b8d164a328a0c7352679446e97594e094ff0d341a38a7e9e57016ca154ebb832e06740ee85629d4b3af42238eba806b3b74795402b805600cc01a8ea4a1bf0e741f050b98042009495587c7079d42c602290caa14f1ce4a9442af83be0b0c1b440cf855e033a852c1bf008606f2844c25f135541be3b686fd0c0540c607a92ee9f9316542eb847d0a453ebe29983d5263e420a7c6c123298e13ba7c4d10f0c253e1e0218fae81a7034c7b8c043013d3dae1ce83e49e971a3432883ad0bba47cc78a4f3fa2820c1279cc725047642249ec814b29f61c4c388851f0a42529424481e307ba030ca5582b900c60942793d0a52802377a78bd5a518b9398634282a3090e48aa4b7c96f0ca619443258e609e23009413d828105824a1a787c537223d3c1613982a29e03126436c4efd8d163c3a77dc12520e13be626184c710c51ace0a382f526c11ac635986b09deb1c441824eed87661df2773c3c309e53b96176811f06093b5e26189a920a613b4090811107ba523c6fb4ec584ba0cb26a6c6f90dea15f483b4bcd8bde0f743194aeb85da0a62540ca8115d631ca5b5c53d09d92bae8728cf295031d8467490e518d129063b08d92939f16a49a7489f8ada227c2e086f9096d115e0118011025910f623d845708790a2e03e848523190a1e1458f051dea0a1c78049cb85ea540a4e3c70b0e260c6a4e1c8d108063b124e0c5ed0bce19724dfc1eb1cf2224a4dec5710d1a107c88d91b4937723b4aab867e9373038c81849b58cb654da4d9c75f002926c6261957a935b14fc4d449ab8d1250624d3c69f0c921b623c0c2f50f01267e296899e934704348b0499f89760ecc2bd84dc8f031f249248f6f0f01266e1a693c4933309cc342498d804e17d413c8988931704ac8384989885e1a124c3c12b060926160138ffd0cdd260e06b809c92ef025c1e1846292eb1c443848318852711649d6428b85163e341478f7085170a4c1458f6a8dd30aec37482e092df462494c496d808a3e2a4b4c6c70d9e121c342496580ee025ca7f4961885244024adc459233511a68c888df22c508be1178468928f016c061801f07c522ce845824490f301a48b588b288d311a41f58878926b038c49a493f81fa03fc49c493d8eaa1c5249cc62d0c621c523abd259079919e63ab86790e29205e17b8817256124d615d90a692630ab4a67492d8dd212d248ed197050523d605f80ab0969033e067804c91e70b14365c48b0d9523ae12688ea91df0aec85c48eb8c5645ac1f148e980aa036c06148e7849242c403448e5828e0c6a22ac455280d23863b08a0a91bf023c0e148d589de419409b48d191a23afc1fb8fc491a30fac1f88ecc91731cd445c48c9a8fa46dc29d8a40918f) (ReplayFast.packedGroup 6 0x15d454949bd8d22311a491cc7503d62a5244ec6890059202e265859f233e1c8487c851e9013340c3458d0c900f201c52e868b14c5201e348868914b51fa612592e3053919ae87f8250858b3fe412382c5215914368ff850d21f2455a333c17b124519963868713123916ee60284fd8a762fea244c7110e1a1c4c8cb92e32ac618d20cec0fd033907b602d85430a7e0f849f9848903da003c10b82f709fa33f4388870d07ca4fd431f903f07c21224896852707a6339c1858cf289fb1c3482b875c86171c6c26085830e66524c27e41ed8a7e40fc9f987110cfe0c2c2a1853f00b60f8405a905303da0f8424480c1016a4fcc172871307a6016c2dd8ee72842523ca4d82831816339c293871b180a130439b858309fa201c40782a71fee199c3358f948b771cdc81f83e1091202d480c852705ca0f4c02d85bb0ada1fa4405871b0982160c27e88071012203c15388231fee44f4332837f0fe1202e2b6912d0e2636446ea84f3092a107c7ef8f4b1c720f1ca47889c8fd30f4c71f871b0982160c27e8809104636e48c68df88b77397c6d383e1016a16ec62e82ed19b916ee293871309ae016c27983a518fa56f4a4d83c714bd07b6185805b0a7e0f8405a9053207e122405f80af01820f949f985430a4e1c3438983d30ebe1d7482b8ee7220213cc1d283c7008201142dd81ed1b0e367c6d18da50e36193480541ed8fd207b472b8e2d0ca6125c38d925283db07b424b8e312b7a39723f4cdcd1bc656f46f345bb8a4e16ec3f4871b0982160c27e8d9d1016202443388230e6646343288df08fd326f46e98dd11b9e194c24e80c90fd2104a4dec49503da38dc71a8653083e104c42387d50fc907b632884130fca1f9c415886503d91fde2c18495137916ee29387110e1a1c4c2dd863f0c6a0c249138369066a44da2ddc56d1e7616ec6b78d8d279210822ddc5bb1ad636b4a488d888b77177480586030e3620c46c78d650fee16ea6cec653093a494a185c05b0a7e0f8405a9053207e122489680bf01820f949f990190a861c341e98e5306161d746ce8de10ca2194c72a88531c9d37866ce871321c6378424a8e48a1c7438c38d8e2aa1c7149c88592528617016c29f83e1016a414c02d853f207e40649f983e507c202d406080bf0912394c29f903f07c2122489680bf015e0304389805b09e6415c1e3830aa0af02fc06080b52842523c1b4505382220484013430b8a8613ac1e68041008a414c4e5830b148a080c0b7505386d20bbc6014e53a25a14fc293870d0e26415c880905309e63b9c1d29421291e394c1b4875c9ca736747298e2b2b7a393a847c1432ae9414e275845c84eb1a5413a50438d2e4c621c2c3f507093ef621595ba918f1c6446349278042249a00bc5f9002d392e2bc910c925b038c49642af861e0aba5e6c725179923ce31788f291cf036c47346e981c61ba26f9c75b2ac1323612494d4990f05746f94c818bda55da637c53f20a5318e392953a83730164a9040d38372034a0ecc4c32ad9067e0ec819e988b035cacf4c338e32410a60fc4cb21f92e4617c94a695331a2ca2842898e6a0a22532c68b2785270e1a792de92570d345324927801a52d2468c729257d113e2bb844e903716dca40481985ee4ac21cdc391073613ca3ccd03f22f211820c1c67f0d0a122c95d403183061e6401841e183c244140aa47df825a04c4023914c8f1701141c9845907991e2638592a687f71e2446883fb07e60fb475e47898f121e2c20383ff1d851e2e7de840d1d711e264e18fbe8e9b1c243888f6a8b17176c321852d21c512fe2bb83b30a6e560a20bc12313590e063b6911f104e1bdc8fe42cb8a7646344108823105621840f6d3b723f900b60168c8e83d315d45f38f0e821320ac2bb91fd0d2e1bf43f8402d805a1d7c64641078b82423c2a9402d83da105c01682cb021100b67258c7903d2041c9b2802c820f041c1c044179c9631e42498417005b50f47258c7918de315429b85750da64b5c25f802d06fa0e0c8bb41eda87a392c63c8c6f18aa14dc2ba86d309420b3c0f685c91042041ca3e802d27590b2e7258c790da60b2c20b92d7005a4d9425f402d8da64b5c0168c87287a50ec7258c7918de315429b8575165a281c605823b0b161ccc38d8c6329f6307c1a392ed1865162e36992d7190250ec7258c7918de315429b885f10ca4c643b88c450dc212442c54107805a321ca1d8e4b18f231bc62a85370aea208441187fd10c21ccc37c8b2d09ba195c08343819c9631e46378c550a6e0e02084c92b124e1e2440d81088b171b4c96b8c81287a50ec7258c7918de315429b857528fa44d496e92f0897f50f4a1d8e4b18f231bc62a857517224eb43a64109805a50ec7258c7918de315461981091902105e01693cd190d042635585c6805b392c63c841703ce04240f484bf03da00b225fce4b18f231bc62a853728764834432877105961a949b286de8213392c63c8c6f18aa15d429b943b287a105c0848c4503d62a649068867104a21943b888390e32124c3518ffb0b822e4423a809b0c3a1c0498a4417a876392c63c8c6f18aa14dc9068867104a0e062ba9502805b249c49580a510321f7c3c5943b1c9631e46378c550a6e4834433882510ca1dc42ba802d186612741d58ffb0b9231145c881eb1532162c04d8c6309764c52084d20d10ca)))) (q (q (ReplayFast.packedGroup 6 0x16c02580b70152015c02a85430a7e048c8a4816f0e264f5410140098426012c02d8527111624ec4678059016e02a402b80550032002428e83cf02de150c9e5820280b3016402a93cb04ae22b432b8953247e0c1c84183a52392040c42f89410ffa5472109c2130095016e025805b042748f4391904525f1016e02b8055111605dc02d804b00ae01540ba81f70246084c3e7859712b9084e081805900aa24e449d8945115a250446785330afa095c097863f0ee5016e025805700aa016c923888a80b7016402b87892a0248f417694b90e464524452404b80b6016402b890111ee1e240258213051a5494290421380aa015c443817702ea453c49989110a661c6c44381f71152079c081805700b21e2492090f311f6396448a88cb210218fc945879c809723dc49985271202016c02c805700aa0c5c3c49501110e012c44c828d18de4d5ca8f890d0b021d6c9dd891526e62484841891910be079c3fe91d302dd012e443924111f60d1c39c887d00b2015c391831d05ca0c5c1a987890a4e012c8a785431222243438d84bb119618fc399885f0f861ff4153832f065a084c1c6817b1cb224521c6c4bb0ade1374097838d076205f40c0878c9197545c46551d38206498a8a7c05700b21e2402d94fb1ce6165c97c4dd78bb6375a8a4c0b70152015c02a91590406528c0bb50498d121a7c36c50478d724dca763d24d0e1e23025abc52d20a119062ed86410c052d4e13c8342934b011c8a7434184e625541a0871105ea078c4349124927f1c5419d955c92731c6c4a248e78b464a4a1c2c3851d9e26947eb48358e2613ba3f1c67f0d0a0b04aae4757857e1992318d56508323fda1c2d25d070a3b1a317c62f1a261264691462f892a1274697462da33a4ad2314c3c124e9151e34991d28a3350149a24511819245247144441854a41621f7c54103e50a1e3af8b3084334b8c14f421780f2151a0acd45518f9055e5ab8b5316dd01ae1c8804100aa085c10c8157047608fc034806b014e050c01341578c5201041c8821704321d5c143815707c205740b280bf02b213ba143c8e7042e08641c880410c5201541ef8511050e18bc84f80ab10ed0866020839120ba0f8c28c8515018202bc84f814b2116091a10bc041072218a402a83ef11ce1104316905d07c6439c05a80c1048e085c10c90b9098614fc85f89ad02ce3f243b2462d88820fbc4738041072218a402a8757050e02d40578069046a3ff449c8ffd20a607b4277428787221d5c31883e1098614fc31781230222422c013807b00ee004c14e828711b111061f788e700820e44314805500d6407484f90c7014e02bc82383e307c218b411a93b70c5e4124220462f93521d5a220c39107c60f8401384cf0c5a18bc82387e308821a049a282a520191f8e49f85648eaf49641e7444187220f8c220875687df01041f7909f00aa01041f7806904660e4411d923305f2006c82e824902821764267862921ce0f8ca5e929f074a0f4c115805d25962204293816b0a8243b483c921b26fa1f8c64488350fca1f9c3fe8865298e314c2ba84dd0df24e4aa63ce4324fa385241ac65308291f8e3258719082a188441a87e2a6fb30d4618871927364df4aa443ef8722010402a80a7015e523c1f183e1047e18b40a0435787de0d5a7f1cfcb1fb60fac7f24fd99fb23f8c1fa8fe8a0031d845984f619f460e0c7b04ee9a0020cfa03ac06f00ea3ba2a5ac55b090a5332a53c0b112d60dba92bc7290a42495c389814099cf1c6c67353e79ffa13ca0a0d3e702813b7e3938ede9e63066c0804edf85da0c6a76ec71509a7134c2688026806b3b7401a8edf08963cc25b3c52d0a6e2d9aa49c1d50405524606092ec9b4f179c6d38a2aa8d315c42ef869f28d152064518612a8fb1cdc2b8959c890f26642439124a8a34ed47a48273150a4f8497a544d869e2a2aa1dc06503f603929ffcff904a14f363918714a78717d4138868091d7065443cc4d3020118a612688eb0c56009443c80ad04890cde0ed83370c51444e2f985f520a540de321871920153c969cd9113135537367e88f8f0cd23f0a028cdcd206d013e02780511e494ede02a803f2b1519b6187866ca75b132c28f537198ce14b462c53658be610dc3435329942614b450a53198c52067405b8fbd29354bb607184b4a5bf2cfc29b8b38a5bb1c4c89552bf8e1a1c4431a47a788c21e9c22e52bb81364b52958c48724514a9e34988568c8b19142ed8f14a44f09c42fa944ca3df019412851b384e2087a8bcd0df0c7944de9ff957aa21b08cc12b50bd85f242f2885c27121fb17d410f50e38cbe448260bc7370e72305a327c691214d171e32785c6a12f536c9b1505789321b8280dc68d227d40662b98d929fbf130c4d6853f18de414c1c884ec9f2b16042e14f4b8a6e498a79ec419147d397e11980269cbb06740cd81db12cd395632888328703194434b83809ca7002caaf4e4f87c64d3a0d7c353035d392624e889288f7119423d93709c7f0e948914e39a03619fa45fc599117d38d6163836e9c6309148ce82b70539379e344868d188d37860118011026937464b3829905861d841b74dcda97a495a6d3c6bd220136764e382c30f11298e059948f14c535be82788a294c71ca484b88c294bf02cc1b74535818e3cf20d4cedb10420eac24a8535227e17240d491ee94b7) (q (ReplayFast.packedGroup 6 0x368c2a286c31d2201bc81f8e8709f639c43ef80ef115a39e400c81eb15a101be74887351b1a21542b192c30e262b4486f81eb1d0e00b473c84fb1ce203bc83840538e6a00a419e8d7f0e7a36dc6d88647051a040c3ac8854809b1cd442a873d1cca0a340818758805300a4293822f0bce0cf444388550ec235d426587210b3e4a8c46d87911db257144cc887680531d7c11785e7110e2154014871f0d7223b485688db0b3e156c81f871505ea570a014c0290e9e00242368855110e08bc01487531d06167c8a58e8700a616942d195b30e7223b48568e950abe09dc15984771cea030c03881c9018a02943c18358805311b411785e7110e215401484cb254642fc3c8856b06763b62014c46d11163a0c748822f0bce221c0268e95249a11e4014404d8012221c1178855224611b44458e831d2256cc2f3918b1d0e11d43a48029118226241e2871304f23b72014c887045e21549a5912308da3a440e787612b66179c19e84af25563a3433d8029008a01043088e6d1cd6197c03780c7009a033c1548e7d049639fa236c761045e179c19e888710aa1bd42a2854d09961c842cf90bf280a0bd4162888b220a1a748ff81650c2218fc32f825122460b241d287330e7a1bfc39d885f10ca1ff43b884dd0db63602117c33d0ec2221c236859f1aea08ba236c761067a221c23685271aea132c39092a3119e1e442b1446d91b61d7c238846d0ec20cf440988cb108b047c2a6446d8ec20cf4443846d0a4e23246ba84cb0e42167c8cf922b2546158c1cc848307c61ae4ac991650eb911b644388a50b3e08be3af833d0ec2151444387351196185c2f686b9249a3a541e484af1d0a3a34236888b1d060acc88086ab207e21141178e86914b22943af88138ec20cf4443881311b71c7c467c6b911161d72409c96f0cba232c74b85450a9a1c848ec91ff240212bc0b18e8f1cf616f4602447190aa221c9a58761067a11c4409854511964344ac982790cf5232e4b7865d1d25204e9a584cb10fe23dc33d82fb217d11c69a5847111ee233c33dc00909a654b4013433d8cf621544c5833d13ed19ee33d8812914b41c442a467b80120cf444384c50cf644ec8d78855114a179ca769421217e1d842a548a590aa221c26291af0cf613cc19e913b122a0e4c89685910b3e152a19ec887098a19ec27983a52276149c8d788550e7a204c19e88a5119624044868911122a0eec1c988eb145a44b42b488db159e16040bd8d6d0b864554495491580120f344c98195131923ae42a8887098a46bc33d84f31026232c48688a5067a460c1dd839311d61abc4dd4911977a236c5df490d80121c7c2f686b90e2a0bec17e94211f164d9419d8568920309cc986931111f70e4c1e648cb90aa262c19e88cb185d23ae6b584af12de19746d684991d1d232e42a88871316204c262867b09e60e9489d852711b630c42f688ca91b71cec37e93790c86483a465c855110e262c262871f26a61c52452c67b110e13148c18855114a262c61648a5902619ec44384c5230646bc42a8caf0e460bd497384ff91ee1c5219ec009067a2154443867b098a46bc27983c729da44ec29386f50e6618fc445846725c90cf642a88870cf6418c4548c29001221744028887235e131433d84f3078e2154a769421102644ec29386ff0dea0cf413c8027269623ac2c084fe867b002442a8887235e19eca7684c509e60f1ca10833c902719ec42a87df8e6a1d66838802c8cf71d8400487df0cf6232c44391af098a21542a584ed008e0e4ca1088a5031e4adc3ac8812914b232c33d854b1492080473c88a513b51f7e33d88cb110e46bc26288550e6a44b492485690b2208040ca854b149239e43ef82ef1316236c47b874b0e2923de0048f1891b7277c6d1467b9196221c26288550e42167c8cf912d0326236c4c580430cf622b478295930bda21de13b893e8cf7167c39091ff10ee4b143af867b27c1236e004919f0326167c9a5912d0e4206cc8d784c5025a0bbc41b922523fe009c43b919727c1233e13c892e9197048c44384c5115a232c2b48009110e46bc09188ad2226215426288cb119e1c5419d930c919f221c465874b2259232e0048887235e048442a843720a6508413c833d91160cf2456c73500591d66004942f06861d648cb48a98a7e44ea452c1eb1461226635c95268f933bec3e4488b90aa0d7c8228bfa910f1cdc42a8c2b145e32b41779159271121f683c8c9290ab1ce460890e5192520d639e85c910aa3fea1cfc26f013620d41ca839f08c520d600494ff004e0ce4a8347c980124b043e4826f09a5207ea4281c28f9f1cdc80a479d877613b2169c009024a52720e9c00901360a8c1e882d305b645840e08217094e4fa42148485084e1e34a7b907103a51e36010826f29091dce06f82b505c514769c9865322fa151a25fc0e30f29128e7528e98871b177c7ac428d8dea1bfc8d34213825220d489540b78d3e09d2054c58d23fd016e39b93ae80b31cd440f40578d2e12fa02ac57d16ad012e34b85db1291006617784a28013012c10980190012411449b40198426012c02d8527111624ec4678059129a0e941d78019128100261a38739042624ec025805b0a4e222c4678059129a0154004801912824f2c456857d060e040c272913f10061a64348886711b6256484193d10cb2254a00cc2131116) (ReplayFast.packedGroup 6 0x36dc6d99037063f1d849cc42ad876615ec01484471b620a561a38b72845f25bc6ca8dab1b5a36a425e841f0d3e26dc2ef9469052a4dac29385370b0205f42488d9f14664e0c56641cf9a42347468c8d231a3e107c1d9869f0a21039e073832b0cc208bc65380e70656198411781cf195108be35c85ed0e3e08ec31e90250cfd073e15481cf01ce0cac31f80290af60ab4192822f068e1efc4178eed0dee0c7a117c57b02f600a41174325839e039c154857b055a1ae42f6817b1a320ceca91927e855b05ec0148d951a3a08be1a381f18d7217b442b880d2a46441a073c96f06ea0ca40e7822f055219744b7819f02f60f2419283b31e5e07c41d98d9b1b66039c31d41f1833e0ecc2bd817b005207c42ae80ff1f9e0db4a42954f0ec23d7c7e385bd0559039e4188803105220342bd84bd220e49f42aa84e3083613e40e680e70f2e20742c485b90b6e12bc7e341f180520cf46cb84bd068e468c0f885270a5a16048e68d8a867b00a422343258af60d62117c96f045d073e0e783250d720cac3308a3f0e1e1c2ca669025296a030405f93730eba08ec1b4433b8ec214a2195d581064f409451f432592de0dd40e783250e260c0461343258af6073c4b782a9045e12e41ac83b3068e00a41928f351b650c960148447234614dc211422f9a3a345468f871900ae1d8468d41cf839e40941178d671a2635c46b18d6b0c9a1a4419287191ada329c2f686b926e6560411d8660864b15bc19d422f839e409411785ed0d724dccac086610476564c65686b90bda4dccac08661047632a42b885ed0d724dccac08661049608ec38f82a9083240343b08cb107660c9499f8450864b12f43f987ef0ffe203493e85530a4e56846ba422f839e40944b7822f1b2a35dc6cb8719063f015c520422f865208bc32e896f05520f2401484bd063e348c6d98dad23521c642ed8f411f1e0cac84c431f845e15c432e896f055210641e48029067a0ecc7a08f8f07ae0c9c18f832508471d846d043d7876615c468f84750b16190468b88310e4251ec28d433d8ae20d62117c67d045e0ca665490e5184d08be2b8896f055200a425e822f1b6636b48d4858b0bb61c646c7909905ca42fa117c5710cba25bc15483c906b20ecc2b88029045e1d842578fc709320ab62238da0845f0ecc2b88d1f08da162c8938d172972324a0e7c1cf055a00a419e896f045e359c6898d711ac62edc6b58d6d0d2a15bc25e83490bb61c6480894e71e1e0b94293852d1ad2329c6b28a29117e3742117c33d055a0f24014822f08e10ab62f686b90d0d08be2b882a912de1974211822f184e470c342422f8ae2198c01484bd07663e3c1178f411f86106c23a832906563ec43ad86871fa217642f982ad213252f47e0861908de0f5a23ac3b31a3e1c6402b858b1a36165c68b433d947e1a0c4b7837500520cf468c8d951aee366c6cb90050af6111e1a3936e867b0aa434e865d12de0f240148571067a111c68a8d811afa0d1cad582c9053d111e1d9874f045d0c96014936e839f073c51f8029064a25bc2238d671a2635c46b18bb71ada1c6434a856f06923c3c3b08d68888f073c1928a3f0052111c238cd191b2a35dc6cd8d97177640142bd834926dd111e51f8571201a0f244b7865d0846111c5a68253184e55f4a6c44478766111c117446f8fc21aaa236d47d1a3d111e8068f810ec21d2c3a784af2aba1f8c7e88fc701820ad42f983e31f3e3f0436b861a884725bc15480291a3a35ec5de8da906921c64787838f8ec2367a192ca3f12de0c941bacd671a2635c46b18d6b1ada15bc3488719067700a43b0833b1ad10c9651f865d12de0f2401483751a3236546bb8d9b1b2e40142bd8fb11e820c949b74375947e0aa432e896f079215c41ac857100520dd468a8d8100521d842578d79068e12647dc8377228d0dd62b883b31f623f0c11787610e9e12bc33f8fc70bb2111c7768f09105e0a6c3df83751f3d0d66154833d92de34746bd8da90e3200a43b08d9f06770d1c78741cf839e09741a9833b0052359c6898d711ad615cc0be834b0d22454219dc57f00521d843a987510cfe44044e0896f067a34646ca8d771b36365c1a5833a867b25bc25783c9045e0cf468a8d811af205f424c8f44867b15fc01483b31a3a36b46d48d9f069614dc619433ba00a5672117cfcf1f8615447a041cf857e073c13d9369043619e20e7c27100521d843a883130cfe440438885f312de08bc0e78ac5159a2b0c567854f15a60eccace422f86263094893822e85531a4c34b8dac845f00a42838c35186630c20e7c07b032b0b4c182408d8012264c0ca88c1085e0ce48d58683207612b40468460839309cc90e899881df477c89140cfa9b6031e06a82e0814b4d8482a405380a60ce44c9406f891a4312029c42f13121a0c2f6904a809b2304abc870f009900a60148c37208a2152026c42f1312556c2b34029867a1cd4014804d0ec2385a026c75f0e6a00a419e8d7f110e215402680530e3e029403785910b46151406380cf07a64e2c5aa40c7867a0294443806f0b22151401485a300a61c7c30b88550eb6033c0638e8b0abe4a9445640cf8e6a3a1c8ad90de818f1cd439b838f07ae11bc21140a5910e00a439a833d1afe013402985e510aa132c85f82ef115901be44380290e6a0cf4029871f10aa363444587610eba))) (q (ReplayFast.packedGroup 6 0x2fa40748d8f1b0e1934348857503760d345dc8c2905de11bc6c684750df212f4399900b1b0a0e941c4924b13720f42074c7610772113c6ba832f01d1108e348841b08e2108a197c0e70ade15d46c98da5031e1c6c326946b065e005c6d1809b201606fc1d2908726810cbe1978993134a13441e740e98ec20ee4073844f1aea03a223ad37514ca208442683a52496124494d446f81363bec1398f69223223dc3a8912481d312ec38d80e905de114423740e9986a19340dd873328be03a4616447184e64f8465b43b9889e35d44d7846d0772363c6b28359037511b634b86911ae10ee64d780e707720bbc236846fa2b228da236c71b09761146326873326ea217a227c44701cd1136aa986891b5609cc9f08cb0888f411461744238d161a446db441f897614b49d3441b8d321a445e143d78e3614b401487fb15120d3c88f433b867614b41dc82ef09760cec014871b274e1db41eb81c7069e4ba21ebc02928022b0a1dccc25097600a41d991a306b230d2073c75f01cd0ed681f863c874f1c84286880a867715f42bd8ac2865f10bc963905484c715f42ba8aca835f43c42b340618012026c8b0924b240601840e040e981364c52073c0e90ec2039c19d81ae837719343488029223e1be438d90771956040c83c8c28835f0ca407381bb045e1d841a38263035e15d43b0857d15960cbc616438f885e28fa197d07f146106be32686910052447c37c86fb0e321c6c872832f18522c7461881af13ed098e1318575195d098e32686910052447c37c826317f50e2604d885f262a44d425c83a50ac6492c2139304865f1a44014885720ee1f04081832f20f205ec8cf8c2886eb00a43b6911f104e1bdc7768ca686b319343a283b3038e1bdc37c91cb25590d568bb833d8706451a19dc5271aea23249158370864b193401486910eda209c88f86f70df23bb483b9359194d0c7eac9933485d30e0c19141bb8ebe06ea173c57b0766015c37b86f923961df20e3d0431ee506ee6088d1d1a461a440e38d150052324c3b08d1b0a5215d40dd8ab70a9e3c3c9ac8d4c81cf1d7c07342cf8122522214ac5371b3d099e04d9203038210649f541cf8d321a2c5e040d18bda03420e3cd1d0c9a348a073c329039e08bc073864d196e43943fd417f8ee21a44a3f86da81cf039c074c22d196d039e0e380e701d208bc13380290ade0d1c34887bf108220e425e90e5005a23fc481883307520edc0bf8c31055a447c14a86fb0e3627dc58e8b81185208ec750835327b10ab63b08506852b00a434887470f96447c37d871b13ee2c74614823b27b20a641a98757065e0a8c0be809b1511099e1a38bfb0ade12f401482638d221d841b88261a3ba41da117ccb121ca30ba0e3c0e91a32348c69084bd0ade1a2401481c681d303a40e7ccad21ca30aa074c0e701d2073c3488cb70d2208b68728c34839f039c07481cf0c7e055c4b78c81047607c63268cb6839f039c07481cf045e0d1c11682610ec207c4283856f00521d1c3e5911f0df61c6c4fb8b1d185230c411d814b0bda3b1418b41f18ade00a417682630a6e23246d0907f03e205f456542638ade12f49f242618d724394618422d839e08bc1a3856f00521efc417863b076e45742ed87f110be4de4004856f097a00a438c901105ce0b94787822d250e1d844bc8507119235d45a890791dca0a640878e5e845b1c6401487bf10721a7430f831f0f7e1dc4a59935f045a4a04112422f8ade12f4117834700521d1c3e58cb30e3e17b451f86b90d02106412e87cf0b021d843ae837106a6447c37d832c845f15bc01483470e323c3c3b08cae839f00a468c8d23097a15bc34881c78676324c0e39077020641e460841c7a24e153c0ddd07f144503a66ca8d1d1b5a0d1c65880e91b5206ec0e3955300121ae49e18a3f085a25fc5199317185d071e0048a3f0852106435c85ed0d021c8c2b784bd005207c43e79077040e05ec0be858102060e94566875d06ce45d484381bc81d3365468e83471b5a15bc25e897d12f6198c2218029230a1c640dd91a70e66447c081885f2aa61a543fe880f01d249f43518039014215640bd817d159a026c0e040e98e320d1c2b784bd234e1ccc42f88650f861ff441c927d0072071c38185e30bc20ee4a8787db01d21ecc197833306aa099a0e3c2a70c3a0ba417383890ecd039e3af80e6837714dc1c74181a57a35e2073c0e7194e4394612417f8bba193434f87191e5a187c4d582e905ce1dbc3f540e781ce3cec01481bb1aee34544b98d7f1b0225c46bd8571083e073c6be871f0c9a107c2b88347254e2dcc26d9217101a1f041d383b504c6098434e86a1045e05fc0e385570e0a1604946832e82ff05fc0c08768845f126c1679146839f360434f8347242d06ee0738f3b005208bc0dd81cf1b3636dc2ee841f097a0ecc2bd8347234620cc0e384db0e5a3fca0e7c0e7045e06ec1d9857b1e76073c14a8d98839f039c0e7822f03763cec25e83b30af600a41a392a70f7e468c41d882f0fea0ab4732841f1c521b5422642ad8a4e0ecc064939d1c0a28d42cb8cb529162d520ddcf3b1b5636b46ca841f097a15ec0148347038e1efc3b6886f02f605f43fa87ff104a2b343b08d9f0a6e3d2c191844f0206079c03f81ba845f15ec6908d1d1a32348c25e864d06762a620e7cf3b12de073c11783b3055a) (q (ReplayFast.packedGroup 6 0x216633e85ae8fb715cc2bf8d66888f111c3ed8527073e039c3fd88370a7e150c8318bfb186a08b61a7864d045920de82289f68ff72a2483189da8feb15c456144478fb6039c2238a328fb7039c0dd853f0ec2149c0f8c0e7073e153c41b885503e208b440e87fa845b08b43ed8579103a30b23edc6910052447c38d881d185107c62a780290fb655440f887f5223d2156550881d151120de073881f996230bc40ec12320f106ee0dd89f68feb2a842bc8cae89831ae426047979dce009a1d3c59f074d169e16882d70185130694383e12b01128e056902c88db1c7c35c875c83fb02bc05f81fc8897169c0614449a27613bc2648420888b128c224844508963a6a210c81f0381106e89d84ef09ea132426383cd10aa011440f439f88da039c014879720ce0e7c3b080bb0842204c3fa8dad1786363c6d28d9b08360d34298871b0ada13042c194e70f9e3cf46d947f5873e11b407387970ec2108405d88130fea1934aa980e70ec2419c3f7945f10391fd622380e68843039c2368797023a10848388c348843039c3cb8761023a419c210852720ca1c4c18287f288430e7caa980e708da1e5c3b09067023a108441b945f0c9a1fd241bc46d0f2e1fbe83180e6884341c4617439f8f2e11b41cf80e720c630d21cfc0e708da1e5c3b0811d234a419c2109117088e41c43f7852720ca13d41e1839f277d1fbe8b081e70c9a30b461487ef18561c6c2c19028888f418c617442181ce11b43cb8761023a419c1a084210a4e419427a84c7079a3bec3f9442181ce419c3b08447023a19348388c2d18521f84835842118550d060c792b72332239c1a092ce902710bc8cc47cdaa52492a3cbc46d01ce515c4fb446d81ce11b40b0890488db1e5c23687fb185d11b63cb876101ce20dc3e688130ec2449c0739067098a0474264846d103921564d283cc88db106c3ef846c9027419c08e90650a4e13cc1d29127186a1a443fa8f6d0cde2fec391881290773db42af48378f2e30ba414c56d084120760148c290fde1fcc8dd4813889a1c542ec8603105e21949598c28867b126419e88968feb00a461487e123751fcea208c2c8f6b1ed489647ef985a15b461547e1985a15dc61247df81364e7a3edc691196d1f5e17082b905761d723e6c79713ed1f2e12b90cf04a51f1e14f82a301aa0b8a3d9c25704a601048674797a22a039a3c1c70f1df11df611980268edf094c47482568ecf1c3c38991788eb3076ca21400980124f9a10bc009042d1d2e00492568e5b002476e44d38012134a0a0c00902811c1600491128a33002428c470380123f7a36ec00920a51b560048a628d63002484741838012060a355c00922bd1a8600493168d0f0024964467d80123b5a33cc009295918760048f888c3700244da428b80120a2a30cc0092171178e00490308bc300243eb45cd801220da2dec0091e7116e6004953c8b6f002488d45b180121ac22c8c00912c9162e004909a8b1300244b6456b801224d22afc0091309156e00488c28aaf0024adb4555801252aa2a9c009221d154600485b08a530024a3c4511801254da286c009236113ee00494fe89f30024991449b8012307a23dc009293d11e6004941a88ef00247c544758012508a238c009293511be004946688a30024525444f801250d2226c009291d108e0049420883f00246fb441d80122fd21ebc0090f8d0ee6004928e871300248fd43758012216219dc00922e90cbe004917e865300242e6432580121f320fcc00903f10aa6004903a84cf002486142638012424a061c0090185009e0048026836700247fe40e78ebe039c19440e981ee0c6a073c0e901ce06cc61a8cb706be272451b41b3845e06cc3b0826301d2039c154826700521a443b6886126f2411419d42a983660d3c54490e515410a5604c82a284cf2324283837106be27220d9c0e901ce06cc3b082670ade15d46c9429185ea0d7c4b342678ec2099c464837120fe141a133c2670ec20a445f480e9052a369461a82a901ce06cc6cd8721065e0c9400b432f897a00a4237841b10de1db41038815104a21841d28cb7020e4de42c0832f1b650aa607381b30e420d3461a82a917850a5607380290c9a1a4414a911f0e3241146188bfb2b0e2c7214ac0e703661c8414a801701360c946168c2b097a4c549bc833b97f62c744fb86dd18610c961778efb2196480c91292ba852b0a54a2f827327c22fea14ac34d08de2e6420e89ee84cf1d84073829117d203a40d98dad052a3654192844d097a367c073802910de1db41039077102a209443083a50206041c9cd82670b0236a465880bb065f1ae4962432581ce06cc390834d185e2ef4154c2ef1df6026c23790cb08f6118a148c76101d20a4407382a90a0e41d446442a988da039c1548d711b4a0b9c65b81572b0e25ba154c2a906b23094653907f14510aa6326837505ea0d7c192896713ed0a4661793cb0377439450740e981ce1d846ba80e904c60a440dd84230976039c07482910ec2098c6ba80290e360f5c177841f0eda11441a78ad285230a443b080e904c635d407380291b5a36246cf8acd185e12ec0f5834f05de4e9c411876d227a554c3448d951b5609cc98842918ec203a41318d7501ce0a44236833b0377363c563834f03750a460148dad1b3e2b346b581eb069e0aa414840e98ec235d4073844f0772) (ReplayFast.packedGroup 6 0x3b0a5dfc53f09861e7436e89ac977b15fc2b98cbe9777045c1814bb5868e0d345da4bb98e721cd46af4bb78e6a06a25d9cbb31b6e1a3c5e14bb38d121a545e04a339466194a5d8d27d18e12e4637f84dc96e715f42ba8a7696e315f42ba8b0696cf15f49ca4b59868e0d345d94aeb82ae2fea329caeb01ce194c32881571a061d7c5754b5785b20a945aad0c704b52d46822936709120c02581c6510fdd2be611c825295d7055c3f786511a09290e29c8a4294c7178431a4157a1ca055a40dc03d0385110640d8bd50ade2f920abc15708821d7c5314ae98e32380a569c2d700ca096a472c36711c92b468568ed90d7e10e2122d19d0489055e5198156959f379c0164acd89f2070a480c90124d12b2e38888b29593167c8ff4ac782964f3a562c4cf030928c61df8a30958748242f5850c956f50ac9ea4a7f821a21e2532c4d30ac50e761ce8de50af638520d6c1ad1c3215dc6e341ad8aea06b2525c7351cd11106220815714964ae45328a7f1ccd2a661c8874a94c7298c3238653186129fe3258dba94cb191c3298db494c730d43258c8894bb06cc5174a5ba4fa137452bc57b1bbd292e8728441287d29060ae8788946f17a42f58116848b091415b829e926b2d9c49a487d877a21f2519c5e523710c361868174946317941e3893a88831d8c220444f822e113a517c6dd230528b62b9857f1bb528a62d886f29447179c7d449df988a277a4f2d19d29061a024efd10301aa50924edc14706ba0c5a4dac7391a7d144669985311a6d05c60868170895b1a34016444182ae1104256863f08ce004c17686150c220c142f48117259906163948184895b26d4a774485a7f241f222dc71108b511060ab863f294211044da8a050c9627da22dc70913c90f5e30a83bd07ad11060ab84ad078a0ef4009863f13be119c0138143089a144424289db0a8a26d400a86110e12546c46d8a2300ca0924220949302e5110631f912120ba276c6ba85450026110437982a92ace30dc31f864b1fb2394471d85831cb511066ba854508b6110414e8eff17e6192c5c04a2384b605dc4f7c2dd2925277e0098157095a0ef41e2844d136a277a4f3d0a114a5277e009863f0c220f5c387870913bd279618e831b08ce53024efc1431165276e009863f0c5340d41e086290c1e17ac36e448582ae1214343c53f136112160ab89b502960054009863f090a146430783bd078a1a1c23389e50e951a1e009844d13b6055a28cc5e900a112160ab89b50e520054009863f095a0ef41e2844d13be119c14c8027046e259c26789e5275654440f184a7090a1234a5f85e70a311216009863f0de60b7434382d9090a1e9a4f2c7912046439c16e82d90f4d277e0098157095a0ef41e2844d136a276e31f8467298512b69fb8156894f12b425380c2936b214c0ab49ab815e02fc101498d868e306a4c5c34721ca30721cec5750aee370a0abc39d0ebe055a4bfc53114990e764bf839c930b0b64942439d873a192c6d7439d92fe0e74731497f873a190c3288db4914b1ce4452497d898614924bdd293090a25c22d0c4cb0b4125e69b4868292e70e6c0f64971898a4a424b6c70f0ac525960a781e492bb02aca194959808a070a4a9c4c50e2924ee0d98554926f058c18e493596be14c45b14903868e305235ac147062d1a861a68bb08c6f1c4c1868524873b240c1ce81570d6a24da1cec93b126a0bb4393863f0c6e08fc35085ef073a18ca350c0130d4118de1768727002618fc31b8635073a17c435041178256045a4a6c945129313bc27683bb0db9251626381b30dba0f0c27a433f8be21c3c2f786dd09dd03a617a80e9067d250622e90b108c124fe1a78a7e926b240c49a4937926e2d6249dc903163a1944594493989f204640b749378ca22dc241fc83f005924d64f3865113c924ceadf805b15d124860ec8920925f55ac2774921879a43a2488c6f3203a095241dc11d1075240e0ab875f04761c9c31f890305da411418c831d03be24368598252920730dc3288c84920315f452d48ff83ee51c22a7c7612389055e0ab86510a9d20de39c883691d7295c2988a4e91d3163499d4117822e009a473c57d0ade2be246dc2f921b9233e349805a91970d7c3f64879831a21e2362c6c50d86030a461c693112d229639a8d5482af055c329854e82af004c31f815712de1c9c11d8c8314ba0bb47728aeb063a050c2f0950d073a218a445c143004d221e5c894c490fb11340a047f5ab6a15f458147db80522a8465487c9869e3b6a2e6c4cd0b9909f63ed87f5159106060c08d628033063c17780190f92078c13e48778a863e3242cc53d21d121562c693ac906f0d249e2481f883243d240ac4370cfd1fee04d81be889344e422a441b8836026c22447f381ce30da3f7c0e71971153e0738daf0c9a36ea223c1f7037a067c0b9439f8d761af4061422d8d7648b424191008377465c14040e78ebe153c61a87ef073e153c22381bb01ce2fec17a835f12ce1d845fd87f304591fbe2a78c2e873f0e7c0dd87fb01cd153e22387ef0375111e41b81ba83e3130c2e641bb8376039c0f88c35103a32da0f8c0e7073e111c0dd8855103e1d842a78691102a2fec482885903761d843f981f0902b048c89d8877102a15e480c4815824644ec014886f102a20746578cad216a26a46554877824621f240fc81f1465)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36946908b070fdd07fe0d381e10ebe0d446d283890246105c5f68ce703fe1f3c8d781611e2622ec2b688bc8f9f1f3c96e866f19251f3e3e784c51f7a36c41824ca39a0a1a645d54bed8712069c0f0875f082e339c6d28def03fe4f2c5194a4399a615ec6614a35871228d452185390bba3c5451d4bbb875e32ea5dcc3af075a349a580c09700911f062f88bba83c3069c3af8a20834f069c58081e11b1a1f043b08bb897ab14cc8da4bb9a0fe207452d47c183c22c040d38d8d2b0e2ee4176823b05322fb41c487c10a9e21dc88f8d690712039c702916b0a66381a3e0cd8d2b0e2ee4176872704760c641a982990712215c3e0881d1ffe447c37d871b17c23514a6b8e3c834f2c040f081a717aa33642be8ca297ab21dc5ea8ca3a7962aca5eac57919f5069e0f08bd5034d2c3629c87ee834f36a40f08b01208a2ee45f6838910ae1efc3e087bb06020b94586885b1a1a2ea465193cb1d42097c1998ab306ee069c14b4da9a3922c0687281e1143d216e3b6911f0ffe1be426f8cd883c30784580885b1b1b0bb4393823b06320c740ef904520f242cc0ae825099fb02cca53485b9602078442d4cf387ba18f242dd04505da1c9c11d8319063a077c85994a520f2216c1284b0183c21fbc6798b0119ce36346828cfd10ee336cadc8d0e99fb0e2439988650ee233f4a0e8baa9b1b14cc29c8ff110ee3822679c7ef03c22fb46d48b011b5641141c48d051b1a0ebc6878ca51756081c6794dab8a7236366c68cda99e7097c679881f246936a60f087649b473584583c3890a1e447c37c8d0f19b64f046824b0183c228823e7cb010ada15cc58341e1a1ca41143b081e08427084c2be856f1551084e66785731549078610981e101ce2fb47f887cf1a42048c9e58a33115e25f618287130cde36c23e7c38912fa217c9c9871b26662e7c3e78ce292fb20ac1c4897d0fe2048c37e88a5117244c48994d17955a15cc675421397da07843b080e70712152c1098d971b46345c1c48d971b4634ec6d48575142536a6999956f19a134ee669857519e9084e6d483891b2e252c1098d9883c341143b08bed03c2105c073837112fa34869e58b6292fb0abc9e582888f9f0b348a042af87121ce437a8735114a1ccc9ad8d3a85130e2488f86f91b5636bc9e08cd11c922a920f0d04503c22fb43b0871f01ce23242a68289284e0c0464983dd194d0a265b18d970eda209c50c8a13251236ba0f0c4c303c225ac17781a3255e17bc69041e181ce2fb488a87611b52365c6d7888d0ec20e246cb8d990ec236a4261871f0fe2447c42686f91b5639541c08289074a1a746d6871105e636dc6d883dd29fa3ef431e841903c225f42c087cf1552392467441e1855e07826dbcaa31c9233026d9ccc30aee33d26d8c2f1022e3b9c2384daf99f239245584ba1822e0c1a144c6d9051212745d04dad8986068c95783050bde045a6d5ccf51c922ab26d4c53b2b110cbe1b18361065d252e4a5911e9b4b1ce439a8ca09b471fc442f947312961cca6d0c76d104e1fc442f87330dee28645098eed1421367e2b9857f1bb9366e3b08d609b3327642bc8a1692971c6c50a48af915e15e44a54d978e721cd45134d95869a2e126abc0bb16fd2a1e6ad86431aad08d611a8a86957b0d1c1a78abc94ab0d1c6104223844629526c9cc770aea314a6c7cc430af6314a52bc56f14ad363609191bc842f0704993821682a316340a84b0b88e20c02584cb0b0c8e2c2268ad0f70e292a1e137821e869734540d94349869629ec1a48a869b17285c29b8a129abf362c6af8cd09b1714dc2988ccc961b33ec29b8cd896172c343218b0a9b0f15cc6df4d85954a14b45534d7f980a14dc5ff4d7d82ae340c6bdc6431a112bbe6bd8aef0af62b8a6bdc57d0afe37126bcc5370a5a31726b8ccf50af22ab26b6ccc30afe2ab257acaed025e2bd252dca5b15e215e470c4a5b8aea15f45824087810e296a6b4ce1d0a5a38da6b3c71b19c934561378d1490d3076c4344d6598ea14dc6284d5f8a5a33726aac095278d064e0c982550ace1c4c7b74255832615a210cc21904a91bb637c87190e5633143768cfe98231c646084d3f82ae33dc3218cf49a67055c9084d21822e41c2533c34f069a299a68fccd50f922aba68eccf70a6e335268dc4cb22ae158c87c93350a450cde19b81db026e0c0a68cd31d189e15ec61f4cb1996233042bd8cd09a2f33e42ba8cd69a2b08d491b4cb18aee15d465d4cafa65e2ffa0a8c5a109964b6c0a84ca78e260bcc9364c9386020c1c0928470983f49f48288e2a832b11c40ca4b97869a0d1c5cb4b7f869a53d2519ca330af215fc6604b7396e62bcc2bd8ae696e715f42bf8dc896cf284c2be89d896c72d9c6688579154929c62bc857714e10d461a88ba30d162e9a1a8c68f0d3234021a5c35106962dfa519caa30aee2aaa3fac7f5197615fc55247f58afa15ec55146cdab6a1fd4709465396e61b345b1438994660e243294c1d996a1a3c5cc4c118e3633821c4c63f29410d0e0c584fb03820d0c0de8101011e174c917838897eb15c42bb8e4293bf0b6430482a50ebe277a5f2c3d1054a02549d44aeb85b254ac9b34a3395d6192c519815718112a26612857f15112b965f28ae50ae22bfa5f2c57f0ae6377a5eac7611a212f0e1838bc186020efc17881168217042c9028eb90802) (q (ReplayFast.packedGroup 6 0x179428c48298a8623fa31bc70d0c6d0b9e29b82e6861714c418542cb8ca20b2a30cc01d0c312026298882888df11bca6546418d2219021f7c59907dd0ae615c902a8eaf1cd4a1e40758046249a038c07100e90cd619a87568cdf131c33741078ada041a403c575262907a629b81e88fd3398434045b98e5216e2325c64b1f5d1f762ba8f0e8aaf01dc2ab46ab89961aaa3e7c7351df91ec634489a68c33003c30c47a3aa1623523bbc5332b791c762bc892a8c3b476c30e4529a85a14a21c6c71d07191cfe65e857719b91b5e9df91d72405148609d89f2852b125c7fd41958ae630f209dc13b032a0a5495c90e5279641148e48b0d15750a560ca813b07124ae487293cb208a472414a8abb157a1fbc26fc745084b55bc37c93c087fb0d341a38bae855f195c93741958276411487283471419055637c84df1549044e09d8195022605540ca80bb07f906560aa8a490276055495c90e5208a14841c481950e66217c3fe8745068e0abc69c8d4323ba04ba157c389032a1ccc42e885f0e8a1cfc15786d71426177421246d7868e289a290c4e90252152c20d44e9869e0d1c54f4155827605548228113927e2e5c39382ed047641e418c831d022652c2237c16108dd109625d924526e90ff609d834d069e2752144c34d069e2a0a0cac71b068e32620aac761208a439495c8155265207c4673813b0712065414481c7068e3252144c347192d086680583471771055688a8154832b0d1c6ac4155a1ca339c82292b902760e2455e829502aa2aecab787ee82ab411410c828921ca479c0aa81948433196410c428982764ae482290e505121fbc29982af868e289214ac34f068e2afa144d0e519ce04ec8228ac125722af418081a70fde1c4438683890e6621943b8885f0faa1d143a183ad0a8e125c92984530d3a0f4c03f863d0fd20ff20d3c34f068e2ae209dc1a721ca13a495c86c3034e04ec9e590e5239213a414a8761208a2d8c183810325720a2214ac13b034e0c1c08f82af23b62c2c0a884e906021c34389904523924f2c87292b9052a0f742908b630d86109233acd110d223412290c541274214842cc8595252a08e40614295834e4394673813b09d241146b091c925720e2433a82950d87202434886891a0119d60d390e5027641149e582af060e047c8ed8b0b1f7a4724109441f90da506211cc23905a20942157c1a7027613a420f92b91e760c1c081904523924f2c87286750ec20a263f7837107120abc144885a8ceb1d8456e44e98cb22d4220fd2b9027647241808711083e0f2487290451e761c343898307023e4f2c3fa842509d2257c58544e987ba53f49d0858d27dd10966d187ee883f439467392b91e7604ec8228d6123924f2c1c487f5052b447c3f785390a66333209dd04502750546049958e8277069c0a8813b03e107fe392871119e611c20f8c30706020bc40f890d50132079615281e5054507c69df83d103cb0b44141413b834e05448ed92b921ca04ec32c838923ce079426181ff0ec2107ca659271025617840f88db11f7a0f7445c829506d60b2412586750d3a287c403885086d70a7c97186d6852b43946cc41ff8986476c32c83011b620eec5b5876483cb05440d391db03ca1d8420f854b202e13b20f2c1a723ce43940aa8151027619640cad0e506d6476c1838301222a04ac3898db126320eec7de876523d213b404985d10ba6172c22e81e5084a1ddc11c82d10dad054695c90e5027619641c48f3b060e0c0438682f10d860a540a884e9194e0f743b088c91b2e06546d04151852a4ae409d86c307920c1c08183010cb23cec87287ef071235840a8876d104e28d488f86f920ee336a0a8c2f30e221c343898b6703fe324c1ee8ca7074615340a887dc852b1b0c95c813b0cb23cec87287ef07121eb414a82af12950a5635b86c321ca0a52361c1a7060e04ac88a830102761b0c36b82d705a23dc433282a28daf0c0412890c7213e0a7405686648d874b8c125829e82a343d499a815089133f147ce86d71f9910ee6cf8ae2826f25c421d80bf026e25ea14ac76119610836168825283ff21244ce413b83fe069c09d91db060e0c04244820d277e004486a420d89120a54238413b834e086487292b90fde07fc142861707120f2479d83011b4a1c34244820d0d6e13a4653933502761d8446446b7a1ca28820cacb67024a0654286899c841b0f243d685491f96252c52183af075a28ea09dcfcb1ef23e4c7f0803b041a08943d187b1213a24c409d8feb11e63e12274c7610a9907fe0d3821921ca4ae43f7838903fe476c183830102561c4c24484710f960a7c1dd8c8d09da13a42a583dd179a24b41c244e98a7a174422e903f0709107e8f383bb078611c420f84e90cf1086616c8219218e0a920ffc1a70d86069c95c902f03fe4d9c16c92e30d6e24420ffc1a7257240bc72981ff21ca1fbc18383010f662e84275870d0e2212241c887cf28b20ff46468481055507fe0d381ff0d87532c1838301025612243e782d7262507fe0d392b90e3e43943f781ff09124ae438f81ff205e394c3af83070f662e84275839107fa1b0c3e782d7191a12cc15547cf96aa0a720ffc9872471069e95c81a683c31c5443584e92599069e0f081a705da1c9c11d8319063a077c3af90450cb20dbc8598af883c341140d3876303fe069c0f0875f06a2) (ReplayFast.packedGroup 6 0x645cc8aa3060e040c1b8886f10060e2488f81550dda353409d8b38955700648e48a3695472a8c83184e895470d3c5558aa3155a0b9c5524b9ba79600625ccc019279628da5cbc0bb172d2dde64b8c9d193e0b9c64a4b6da762334a51bc73516d628dc9928b76946f0e2451b8c0517fa301c1738bfe946f2dac39a80190712419c08e8a3716da0d043b688611802516c7f7873286830d1c6078c01180a2ff46068bf9068212644048c02946f2dac39a8a3716ef1efc4178bfd180e48545fd4b6d8ebe303a5b5c68b0d1a330a5b3c4991ff52d5642f8861105641ba150c07b00ee029c05982a096a314dca6f4b0d875600a2583c52d038d201e25d880695f31baca5d461da3b619e408f810f0c3a0ef45854679860a19e438888908cf3476c18286790e224baa575c689223d2b9e1d2805895c7127443287712091287650e93be95ab07d446f4abf8ec2303a55cc53f21d1235658c92b911a924ce34689328b1b16348228d1a95671d8497a46a1868e1a82192d1db064a56340614aa993661d9254fc12311e52a4e180871105e60bc430983bd078a009a4c7d1af131d05860b081230cde216c8ac4a83950614e42998c4a950730a42968c2694fb30ec2998c2494871a3c5c949dfa572196c4ef4a3b90e61ea41524a358cb635549d44a27951615c45484667a266040c0d5c5c30cce06aa317cd2d1a5e2eb43178ffa944b35e46258531189d287612e8f24942730542ba8c18941f029c05982e08bbf177c32549b18c361824005801f09520f2a30dc61b0e221fe2479d1db11e60c14a7683c708e1269e1c98562926307dc0e1809522c250ac2a1892ba40e13d2446c85b0605207e2c1810680330064507853b142e1d8451047db869a27aa3e6c34f15251b0e5b6869116ed006600c89e28ccb494430a44b18a9a49b223dc3d10ee64efa22ad2f30545112669384991a6d0d461df847085b749cc4c08115824e04542a94219a49611dc9f441f1815a0b6c332829e8033006450e40598f9a0f4200cc05907121cd400c81f1089212c49fe835113e604ec10c884308f6218422a8b66889312c451a8389096227cc09d805906a2086442f81f100321cd42248d1f13b20d3c3e4847b19b2207c1094449a3b621640ec8a2486a312c44f9813b03e2006402c83890d861cd410c885f10560d4423d8b6710b20e940648d6d0892345a258c76303e1115629e88591362115449541f180320e240f889f302760864421893110bd07c600c8735071227cc09d81f10962289c5b189d9069e28d423d44b183e227cc09d80190e6a0e2436183511b3211ea1a8c34f13b107c64f9813b00320e2446a821903e22d8c1a8885f10561cd43f8834f154a2ab494489a68433483450d41f1803227cc09d88d50712217c10c81f106a31a2c50c41f190be1cd40f887f0843320f4415936704ba28cc6b880c922122bac1d28419096107c61a783511559006610c81f113e6006409d83890fb61d849c047dba08a217c41e87611a2232945d590891a1507c610c805913e60064839813b0e6a0e243b09409208a336c50683471a221a2488f857b03e2332a10cc763003327cc09d83891476006410c80bb172e4ff439a847b142615d450b447ba23e1c6450d4219947627cc02c83890fb6411450981f11432285c1738a10803327cc00c865b0ff21c44446847a8033006405d8b97147627cc09d8735142627b450c8a17143615d4a744019947627cc09d87350712235416c875f23b60f44a048cb10032286434587ef0432447a00cd38110be1ff4a04801920e2040c66d926319d233ac02b8cbe947744544f94a37869a2df24dbc08312bd207e40f89b6946b1a2450f4a27a3b62f0c4794a25877e2c2a4afc49708a51f6e8ed846f0a9a48fc649830107221c346534549868e0d345d6444b8d3e3c021a8c85f107a4d9c12e910908322bac41580c9074a532c1a789a7242a1d7c2588ae6825712746f141138b52112a02cca1d02560e242a489f302263044399886510721dc41a880590fb625ec4ea8a1f071a286a3edc38918221ccc42f87fd0cb618541d2905d1fb626cc3ed8a2512be1d043479051173d289666683d519a91f6e60e87da80b30d444f981130256235402c8a1291ab196c5754351871227cc0898c110e66219441c885f10562184095873511aa28541a887ef14264a245d1834d0eda1d8c69d48d598221fbc46a95b91425285616c82ee93ab32cc5cc80b7196d269e0738ad4933b039c6c149878d1a33224bdcce519c202dc5cf4059943e0c0450a8a1b05ca12ec02c495f90861cd43e487dd0ec62aaa4a5c68f0d1a2e6a15bc2b7048d05fe34f817e88f74c3c23d49318e6a36643f8868f13d924ae5de8aa300b62aa2421c34f069a29f2290c84313ad13ce0d9826f246d04ae50789f30256148460883890e66219441c885f10564b74094846f09e613bc1d2854b117a03243b188d486d71a7c2a342ef853e0a947fc95448257148460883890e66219441c885f141e04ac4ec834f142a287450d89ed071a1cd43478a1f0fe21d8c6cc412b93e60c1c09589f306020bbc5078a15143a286c1c68a1f05b20daa493c9812baa28dc939491187aa0c2a47fcab3154e0e3455748f3a3ce18743098711130d23566818cff1a020e3466f48bd8ec2343a45cc69f1faa1ec242dc7131b6121466ab93b48a33))) (q (ReplayFast.packedGroup 6 0x177a040c71b0a62447a00cc081117a02042378ab1069e255c00c838919f215e426c813b013e18745a28ba70c36411465a8d0d19420b3424e86950e72451a09dc08119f200642378ab10af207ac26c809f067a335c29b895707122d14183813b208a0c04081811f1a0e0b94238828d0e3248348bd8fbd10ba1c1c25e8cee867b33e41c48417067a338c38d8cb50e66219c68788250b9212743af8d0c89b302042378ab119f207ac1a7895700320e2466384d9013e138c5d3869b09be335c29b8b450c3634349e48835112d137e2bc81eb09c62e9c34d834f0712048c2748ce30e36137a274c8a9196a505429d949489c70e2454f8cd70a6e138c9068d0725722d12271c867104a4e3465a44d98032020468084d9013d137e2989063223e1ce465044d98712331c67c82e72392335a237c08100324f2c60542978e6621944338771104a098637081618706172204fcc0b0103020427e809f04c21d841a0409f88de020400c81610e6a0e2414b8261013e1d8430e884327fa1fc4426885f09b211bc27e838909be04ec59a85391671137e26f84e30a722752271cb9d016e335226fccd90a7232da04fc46f09be098414b80810032027c2a084fd02c21cd491f858d208a0c1c1d284e902061d843b687ff19b644fc2718539097a32b226cc4d9270111be3b18080883b1d8400a409f89fa0e2414b809f083a0984479846f0afa36145358aa10e6604ec432883911fd11be14b88f3003209840b084fd013e10742378cd9173a1b5c59c8ca9272604ec822885f19aa325c41e908888df18743fa441d813e0a5c27e8161010200644d889b314d615f459c409f852e13f40b0873500320e2413088f3013e210c20e873f0fe2447c426846f0dad1cfe00c8161052e027c20e8261108623cc27e8081071226c459d8b350a661cd488f409f852e23cc13084fd02c21cd400c83890c3a48fc1838301208a0e94955904f0206047c38984e908ee553404f84df10de447c4018dfd2a261b5e66685331951027e0f8809f29ed13f6040801910ee0a5a26fc689130d0d0626f8cda82c302040b082610ec20d0426fc57d15690d0614b8019010221dc66d426197360a5a0b0c08102c21d84682416181020a5c0b083890682098226cc13b169109863b088330d161cd442b85dd06020b9466d826109b21cbc383434186820a5a237c52d167604ec4bd4341909e006214bcabf01010586040801910ee301c00c808102c24c943458735071220cc3f883a510be2164600871b0e6614cc5fd41618a86419c08e8c0109ea2f545fd408180320a5c0408161055e2d8c9e58cae855f57549398981022204842a94161855e020400c8d21055e020414b8019024619bc0b088af11190cf620b8ff0855f020400c8caf180a301c2bc856d150a300c833811d17f630045ea913281030a5c1578081124e0dc419e8019052e0abc040861d109e1cd41c4841d223e0d0438c8b3f027633da20ec68f27fa237430d8b1286831cd40f4911f074a1be483b81031e7d0cf600c8297055e020430e884f124e1cd41c48b9d06e21a3c5b5911e81030cf415782970e6a00641c4884f0682020467a868b0bba20cc130885709b21cbc92283008103006414b82af067a0e2442783410a6e09844a78aa3060e4f2c822830110be040c08f8aad193e1e6c04084711f7a33aa130c7350d16447c37c826086831cd44a18cd119a61a2c437830727964114180879f0206047c5528c97010211c47de8cce867b0abc8e48018855f1cd41c4833d068230146bf8bff083a11bc157868f16f90abe58c911f03d21c641d282af181111be58c873511aa4ae46068c090d124c0220ecb19180a214446a92b9181a2fec604939b093a45f43d84341867a0e246038bff068245ac5fd4341867a2ffc6bf8c070712137c5fd433d852e1cd400c8389067a1a1c1a08c0518021c6c298911f0d1e1a2460688d516f90d061e08a3710a20474901924b29da44cca08433d980a13f4603868b0e6a00641c4833d1066447c1d2871b1572300219ec29700320e2419e885f0e66483438b871b1812303c3af8c0120ce14fc4d48ab9098613a4088812117d20eec20e433d907a20ac3a18c0710a2177406483a50dae4c9214bc73f052e32c4519846f180a15dc5fe4297867a0dc41a0833d0e6a0e245558b99129621bc88f88030df22e5c6688cc1052e13725cbc389067a0d0455587351732252c88f8719172e0a5c59b813b19890a5e39a8389223e1be45b59077020641c438c86fb0f7e1eec5cd83ab173e2ccc5898a6b04be3a840418377052d2e7e09d8cb297330e2439f833d06822aac39a923f060e0e940818b9919a2406c6604b99a47e0e948ed873500322e5c344868d1992186c59b4b978712447c0f48b6b967204ec3954aab8e6a30145fe8bff0d1a07a41d58bfa868300641a0884fa796112e82284e886830cf439f838910a230146bf8b1917fa4ae42258c091f36213a19ec01907120d048e4833c91e71c6c59d813b18210cf639a8c0517fa1a3427e8c0f0ebe0cf4606444b9632235495c8c0d089630221a0c73f00320e2451b9067023a2e5c4d988f3068128de4218a9f26491cfe00c8389146e32c45199067023a1cfc38d8aab227644cc29383a5201636ca555d41327d91bb6376911e95470e245a08b6d0276483467f4a37946e0e24555873516d6) (q (ReplayFast.packedGroup 6 0x46bc0d5842f044625f2181c6a11ae2447a111c4c502524a420d5c4c5235e006482281ab0252324c18185f3086e2ac20d5c4c5003241140aa8a2d04462aac0d581232266197481783cd00820ada111d19f0b3e0e9c19b846c83570064822893f155606ac29388eb044645341d28d99141a1ce49b7897f19ed2aae26281550e3e17b44a982f1155506ae822893f11fe131460889d91a661ccc42f886710c220ac3cd88251b322dac853906f074a532408181ab19392dae42f87f10e72327a564c72115912d6638f86b9220240fc0684aa39a5e15ec69e46a197461a5468145498d322ea21fecaa30d422d641fe82e70a912d6e348899b17512d163af815495db149c29187ac95c3179c10f8956958316545134abd80b20e943204abb869a4d7a017c02f15812a8e5da864d16b121ee3c8887b0cfd00be55d8aa3157900ae0158ef3005e3a7a56cc4ef13521c2c5f54ad78cb64ea21a8c3c706a1084e109911e95231bd4a674a219cee118a47ac8f50b150fc632e82b686f30ddc1bc8ea31e9e0fc47a648a9856e1f2c54888bc8ceb0b84129415582aa4f2c51044d1831e134421b85688c671c4c45445ef8bde18cc32b86748c672b5ca99863295af12bca6586570fde54cc31e93cb049a15341fd41b18362509a558c70d0fc5264603e83991925238e0128023072e0b0410c892d07a120b664986cf8be63c444a74675a22a0f2230ec0ad015e1b3a28dc03d02da070a1ffc2bb05c10fe6acb959887eb389c4168e2487e701940fd817687db09dc4a743a38e6e38421abc35707f20e8c7e383f31f810d5e1ab8fe282ab41140aa435786ae3f141fa8fbe87470ffc1f68fd6868310dc1d141559442055418083070e22472408183410c224ae491f861d0c7e0e943fa8cdb19722644a048ed0868328848e483070206238c3b187ef068219d21f5c2a521fe3e1c28d83ea91e356bc14f48e3860e040c51091c91eba238c47887650fde341466d89910ca200641d7897b09ca559440188672701248629390bb1ae919d66828cdb132219441d784e51002200c41788670e661bdc33a860291c705543b282d926ce454c1528659051b43fc9ff4155851a1d8c510815511c600620aaca211eba05541838301021e1c4c386871105e22ad400c4155803228844908f8d0fea24843f78a211f1a3d7418383010206043c3898ad702aa264629c8cda82ab1fbc49f815492430a3451085430fea288414687ef0a86149c49f8f5d060e0c04081810f0e262b5c0aa48f185623ef40da8b0a856f096c15b825691c70c1c180811f0e261c3438889208a1f264447888e285831a14160867e851b0c04388870d0e262884183811f02062ac456c87f9127e00644908add0fde328c287828c95b30c0417887110e1a1c4c5108307023e043c0818ab1127e00644908ab515ae2b743f7837102a92b5eaa6807d086e2c2a55ad12308ee1f8a146cd050ca20a3455a41559a9e0552490c97b0fc5055647f87f10eda217c3ff8ab512424e4c0aa8d4d1c3d2ad63288381112e3722558d1c914412aae8d78a2d17412a8e1ac81a6851b0a3466d4aa1988a553c2b582a4953f3edc75b83f71f692a460568246945b008c5164a75817a02ac1704971886e25c2539c711129e11c252bc7370e72352a51bcfbd036a009a4a5c27b129528b621b954c929f10b434249219c3a498c72644318b4210c424d48ff91fe1a543498691179523fe47f8bef0d3637c247fc6970d322f4245ed09f007e0c1a3e0c53d10b20e444904669a1a228b228dc25b0c5609420d1c3dd03451046208852483471f040d182f1174110460af851a881723747954407929e23fa000cf991e5200047bd44059fc219a47c94401880e1004208840508163af2378c6f11d92499445e43eb946e0fac1f884031f6528de7d68eb107ee3eaa516c5ed0b9b4c0c2e68026944f48a4515440d8bda068a203c401081a101c1ff8ece881b3b042068fc693ab197c30849b188ba1e44085440f8d161a245b744099d5e3e8c1fb8fa08803103c204840108063b4a204cecd08123f921f5ceb307d63ad2227c8dd00fa0e4c2274987a07e462c47644318862030a4bdc07d085a2c2a4b4c4b5016a12049438b0a92af448c23b8ed8929f253c75484071ef9253e20683ff1d4d252e4b48680928740fc31388ec92672eec66142c1858209ea498c6810d0601f447b440f9f963f142078ebe924f011c1e748ff9d563dfc2018f8291e7462c1d148e79822447a307c74d20ba183a334c6691fd5235686a8306917741445f0478f91aa37341f888ba88fb11f497643858f1e36ea085c10b07092376023830691ab3b2c75686691da922f67648e9c91773f747e986691f2122be34f8e3a91531c441d147c18e2217bc3e048978f7e20bc1d786030e02468a43bc7290a82052c42a484f94ae383a421c553089a482a41acdb51cce2fcc14a8df49067372c2b98ad885d7466c8a282eb0bad1cfe5fa8ddb0ada3792383ca2d15c101b603691bf11751b5e69485831a59186e6c08d63119e35da2efc7451266361c56b4195944e15fc0ca456f8bbe2a442b78a8c8bbf15f42b98c4c8b1b2a742be8c5889fb29d42b78a7289d3047449844e391ce38342b98aec89bf2d6c2bf8a7689b30bd47de844c897b45c42f08554867b0f449df82b5123904ee848919f08560634013409f8e36) (ReplayFast.packedGroup 6 0x5540178a3f0e3e22648ed803319025604116832b1322454c16b87950b4a11b419b8564806701cc183830121ca00640aa802f147e17b438f86b91132476c019824b26e656a4812899103461d84405884503fd00ce03990e5003200bc95c91db02aa1fbc18083070d7256541368a3f0bda1c7c44c82a50f16034c0218471073218f412680331ee202ac1b4837907d500ce872801902aa00bc51f83990ebe1ae43b085ee805f01cc872801923b605541428087005e05443b08125208a0c0418387130e1a1c4417880572796047c0918b0b12f629cc98c8387058a3fe413680c302920a6c038865d056e059c0ae816b12de25a4027845f081624847bc8f651f0a3d1c7868f331fca082c01980cb034a0214076876a82930494043865d0291015e039830105e21c443868307005e439400c91db00ae060410982b7007e4edc53990d5085a0eec14d846284270494258418180e643941774125a1ca2d1202bc07321ca00640aa876102a2476c04d83d1277e3c14168827100ae04941699287085a238c9014057842e070a017c07321ca00bc9e58a1500ad052603990e504a63fe414f4057a1ca00bc1808307024a4f2c17884b1115100be039828d05b20a34039830105e21c44183808721ca00648ed8155005e166c08f8b0b058a169c2d481492a6a05ac1f8402f80e6439400c8307051a0b5c7b882a304ba040c18082e50e26411404391db0866166c08f81231616357c02b872f005d015e21b9290805f015c608802f0e66084c42f87c30ffa203c11183330cd633c40c08f4b02fa2bc2335cadd0d261a44acd8de315ea42d46ec459b80e6439414682d706020bc425888bd056d12c6043865c886743943b08154851b01cc87282a5051a0a7a208c6d71a550b1621986bf0cfd07cead880431e09060672b86971bd1021e03990e50032476c89186ed00e6439400c91210c7e179c891887b074a3d5c8ed8155060e011c822830117821c4c38682f105e60b1423b88ed0d3a1afc0c093cb154212c416485a72522021c2d48410810f304404385271aea166c0f9408782061ccc42f88650ffa1dc43b08086896319ac152418180e6439400c815522460c1c18082f1008e0bcc23b88ed0d7e1a74386871323b62f0408191210c7e179c43d83a51eae0bbc46a82c90b4e1d8446484b118221ccc42f88650ffa1dc49aa80878626021c27286df0db60604349849d1b81021e0438cd880e7439403945df82be0fea182d11f0e662bbc56d885f10c2177a001cef11e063a7c77b80031dc501ce03980192b66448c18286ed877a0f145854305a08a0c12350c86b1dd50c160398019224656cc5e180730032448c0aa92ab209e1a84182804712ae11dc13d86c111d91a8600c807322464aac82785e70e261c3446e8ab48ab3002c2ac46358e821a2c34c933917bd187e88f871914c1170e2cb8541281d16c656e911e8b0b16c4340434189a60d022acc01f079e2fda2a4cf632a221592250c93100f623dc40a802680e743945a28072822f25c408b440d8e460d9485540f581ea06121fed02b04a10c0e181911e82a71c8c47b871502a608cc0d943038e321c6c526413b90fe04ea159c5d9058106c6a9790488357176c30f4105891a28aa050c49d014101ce87281550ec2006482281ab00e6041447f83fd03620acc9e58d8a85671cbc4468cb10dd906c60aa871f0d7217b44e98221192618f41cc8a3e820b06c44164073835600648228155127e01cc38f86b90bda088431a863f0fde0acc5b1810506e2215c40680190bda447c37c83032202493420c840d112e2ab467a8e491a0510366678c97154a05f42ac43038606330c5568cf50352334a181d11f0dee1db441383811266180a159c07302aa1c7c00c86b90bda411411086350c7e06ac39c88eb249a2dda110d00d2b2501ce82281ab02aa103438e8371020a2d8c49f80190606476403941058d4225fc2a440738e5e2d8c3f8876d223e1f4441087ff0df21c6439591a300e62abc67b8ba512a2342467f8ced24c60ea41db88930b8607ac55d91a1020a124c2508585209a0acc110876886071cbc49f8c1111ce1ccc1818b5b10bd1cbe3978d030c8e33fa397c64d1af51c7649f80190e761ce437a873d11d625f48ec8511193e1ccc2178b55074a41548fa8983001e010c77a82c08a23144429685371a811036822893f0356055447f8add10b6276402b876d0e8e209c3d0840d0e5e1cc45b68d1d16ee176c4f68eed199e33445528b9d02fa1c724f6ccbb0fba3302206cadd081a1bb202bc7370e721bd452b8d3512fa34ac02b8d4893b32b744058527111a25bc376488d8e72088a42dc93f11fe304456e82230e721fc442f8d5f0e6610366f68b091a7e35f424c8892844725f45bb41aba22a00648228155044606ac35c89d316b21034943885a8357088c82281ab13b2048c3378be911192766475893f143e36644bf87f110be1fbc50d8a170a764e6a4bfc6910d41088e00c9045127e06ac0aa88ff0446105c4bf832b0c7e1fbc4758ff113b228cc88f49d98e36359c9998e49154d25fe8228223082e23fc49f81ab11d628cc7f8896f11cd25f66a98a8691d71cdc39c8c9a8447006482281ab02aa23ac195863f143e27646cc8a0d04462864327884c91d723fc50f89d91a66366450690a7109a088e50b89ed16ce28420d5c019208a)))) (q (q (ReplayFast.packedGroup 6 0xe942f3844f05fe1c740d7c42f249a2664515848d017e06ba17fc0190bce448c07c92b91eae0ef41b892eb07820e94ad9844f0e3a03f6217924d131209c401384d30ad2230407e893c855b1de429a4217889e2a0a0aac27127863b6435d843881f3113c60780f9055a0064891837102aa0856ad880451e09055610b80f90032448489185e7089e4aac82782ff02aa0c044a18657042a411a180c0190bce085c07c91232556113c82782ff02aa00642f3844f06021fe458c430181f2113c7a487610a8a2b742578c09181a2ff43508c04842f00648908217089e448c07c83a50ebe1c72178cd2720a234a207cc3710032448c89085e7243256c4178852701f2202c39d40f98a4e0efc00c85e7243256cc568821704e221ec0d980270ec23fc439080f9217d0bc61b88019224215c435b84c50bce486432b83690d72085418082f104e2128407e919e8d6f113c58c8389089e006489183a51eae0dc42b887610bce4864ad883a70d6d15c600c91210ae2085e2f38657042d15c600c875f2242197c22783710032179c90c95b11e923d5c6048c0d17fa300c4758571186510466898d2d082242321b8c0192242113c1b8865716310dc600c912106e2196c386c44f16311b0e45080d902e50dc61b8872a8cd71b0c6e943718e8e19ac3868713089e006489183a50bce56cc3b483bd078a108c3f18761085e0dc438e47698e8e19ac38687130032448c2f3844f10f61da44f98bff0a0e14e42968cab0b2e4e823b4c747089e4ed400c9123074a1fd46048c0d17fe2ff49cd8c3310be1bfc93b4747889e303c00c866b0e261c342f39123078e56cc1df84230fc610644c083a5089e0e243b08747074e30447f8873310be30345fe8c050faa211a3a3c7130e1a179c3f18ad108720304aae466b8e561d1c33582ad889e0ab23a3c66b0032179ca14873b8ec23fc230ec42f249a28ac30e84810f4d19ae335872b889e303a376c4dd0b3519ae335801922460e942f3844f0ec21cac4ea89f30e3a1bb4217924d1312118435f8ff925da47bc25a47318e821a54397d051170d1cae3b0866b089e006489183a50bce0e2439586b798221ada395d0bf09961c766048c0d17fe300c93d939a8ddb448c2f390a3019e11641288ff91db11b7e5c887f08daf1d04113869520a22f1a361c2270d3622ea019d1230bce4aac82784490d8200cc13d89568cd7113c3358c0e8d6f1ccc42f88650faa1dc400c8c05181a2ff42f7c8471e0210642f7466b889e006489185e713024ed41c48761095e19ac6048c05181a2ff42bb86a189323a34619466b80321d842f3942918221ccc42f87d5074a139c38a804308323014606884717f9193e8ce823d0f8d190e2eb848f03f1188e13886e48bdf1a7447645a99dde070a2cdce2717ba372414a8d8289e313c45e944fda41217a456144f19bea02dc6fc44df847e523499593b90963051c3e2444fa1ca113a239c1170d6d11c629c927c889f045c0178b48830740940c14449a15a23b413d80c1245110de0478112886709c43f444178e723a342248d3c881f179c095440b8e361ef2200c40f0d850fc638d8ae887d70e0c7b243998bda1ae4941437986f21c5208bd0e5022d0e1e00d801f09a90de610f81b286d31ae48564351ab660ac21a0c5ed1a2a11b219bc53f09e10cce07386f121d61004073432b83e641c2193c5ed2b510c1e2178042860317b435c8c810c464dca179c42901850bc62f3871f0d7256a208fc10f023e009a177c09308b20ac4341427784ee030a08bd045022d0b4e23d9160856f564caaa846c85631b0435f80c2851b19ec3a784a0844f089c6e3869b17b5089e34a86931789085e38f821684433b4c02f8f0c842f1ae410a83270c79045e08b93cb042d045e3af8117005e2d1a08bc221022e00bc00c85ed0d72085494182270031085635c82152b29089e01782b70d721d8439090ad11da570c11391d9167e2cf45998a6b166a15e40f5873702fa127429d89c322ee040c34a86791625089e1ef85ed2ae6409485f859f05e611b48c8919e844300bc5a387610032045c01782b7044e476411089e3082e0ac45a0869116661ce43b688610519089e0178761166e089c15b801904422ccc39c8b43168241043f7404b8e6e012a15bc347069e29b2146cb4325be4e6a08bc11700321c7c01785ed0d721a0410a95a8822f045c00c422794e2137a08bc75f022e1d846af8c11005e045c3b08221044e0a345b1873310be29ac15b8b40858b10bc4c985670e1e1d3c92642b78c9e2d1a110c02f21c5012e1d9804a822f0c0438982f305e208848d781172a9a113ca64428d805e2cca110c2210ec200bc59f8c11167a29ac59d8b430ada07ac29885830c8640a2110c221044700bc5a04221860256cc1a89122842f00bc4f1421389fa15cc2be8b6083ff06cc8c141a3a3061c3c4ea4181844232020b3c69515750576228846082ab132c85f41498e462392095c6a10c2504961d780e68247030c089836712c903b67b1931b037d034e24b812a8197252c0608a26810f08cc11b894a810b0d0401340738e1e17cc8e3405795a20e4c76c404f875e36f2021c7090e9219fa019c011001e1b0435f827b08721a12017c07321ca055400c91db005e1ae43af8301060e00cc0a88761250e11c404c8047147e10a4239403380e60c0438990e50032) (q (ReplayFast.packedGroup 6 0xc3c9c88bcf0f7e1dc42cd8539170236e46dd80b71b690c3e2858305029f1c64645413181ca113c07c83890262053c186830115ba141c1868bcf276a259c17a8d6110fe447c426871910690c3654188b1204e2f3c9da939104fb1ccc42f911f04fa2c348c043018e62184a0a7c131089e1824598413181ca113c9da80f907120e946b792ab209e04c456e814f179e22c40a58967138e0bd43e88d610a4e16c43f8876d0df221343ff86ec829f04c42278d6f01f2051456b865b0ff21fd4020951b05ba14940a38202828b113c5984131a09e4aac2278d6f074a03e41c487631162052c2a089c70fa103be0a5854102e90396187844f06020c341d18add0bce448c9da80f9071221ec955904f095e23242a686a101ca0d941af827b0066255c9518041028a0c0a072c44f276a0c3c180830d0d42153446491210cbe12bc89185e710f60e8c098820115ba03bc07c838901ca0c0c73c8e6d219239ba072c72301de179c89195b322424a8c01982f50e2a43b41f880412772092c07289c5029e0ac21d1c44f06020c3c89183a507120ff456e93b511924ecc42f88650ffa1dc437686ff0746187a1fec44f06020c367ab89e0860303e418683fd060110262f395b304f61cb402b43fda2460d7c1b38365255609ec43a90ac86030c341879123074a179c89080f9089e0e2443d8b311eae0c04394814b07fa1c4c17a89cd2aaa412c85643fd82961ca414c92090496093451389ab10210fc633f94b50eb90c3618788bd01f21c8c3af8add22460e9407785e72242113c9da887b1ade4aac82784af0cbe23546ba854507e210243898ab5008205e418684a307f910261d280f90e46197c1f892ab089e43b42068319008209ec1258eff170210241bb8a9e87e3197c07c844f07120bd495a8715049a12e40a286a1223e468c1f848d5a7b2259c17a86370b3e00ca45ec30f0bce448c89080f9089e0e2445d83a50cbe22f417a8967060335d418048bb889e3d5c59848a9a4122b0456347ad964214b4591430fa2460e9422780f9071222ec46a835f115223747ab87ad089e22ec46a88a911ba3d5c07c835b06be0bd489192ab0bce21ec1d295b307121ca490481410e2a289c02084b9015e165417088df061e2bb246fd3b310be21943fe877116e61bb246ec44f13c1235689192ab0bce416c3b18685215a1d8480148a99176448c2278d6f074a448407c838906be22a47ab88b1119f53ec2a0824d2ad122ee2f39123089e0e2445d89e11eae233c3b0904f25560e944a580cb017a065ca7987ac919f113c07c88bb13c23d5c89185e707121d841d288cf0f5b1eb418048cf85ea1ca49048715144e02fc77448bba246113c2f383a5224203e41c488bb0ec6197c3b088bd810e4f6445848bb81f20bd4891844f074a0e244548f5712ce1d84458ca830603409c5b9873310ca1dc442f87fd276a1bb437f8301223d22a689087630cbd1cbe3978b84912742245bc488d8e1e2b2a43fcbcf06921fc242dc4c3077e061442bc3c710870efc4214137ab0a44ec8a68393026d211e261888118de52f41df84ec861f0c3c12847c78cbe1f1a422c00d024e1082419c27f146120b68138d61223d027e04f8ae4904f184c30a862512e914960bc88b102dd145639392ab07960e541c8837325c6558c31e432184de24ea140c6571e3909fe17b948c84371734013871307ba14920ddc727212a4164140827f201e06ec10d80c1102e0c8428a8766902b4b8c308846729a225d222bc4c30a7e1ca40a59448825b46f40ec84c30a7a115c0c2812c8a3705ac28d481182de094418481e0901b197c332804527511fd612d93a9008218523e8c14b02ea1f6402094a88f8f116c30847318296150428c46b7849a05d22ddcd471a4a35746988ff51aa10e8e1d18a0888df1adc39844498bce197c95584490d761af4914827b0d0903e62dd846f01f116ee275844f0712448c1d285bb16322ff46028f57181a4ae42f7920d18111ef61b490670f4f505c50044eb889e2afa1a1c42308ea06cc01384eb06851e8628387948c5f21943b8885f0ffa18bc2f78d37286235023cac85f0ffa53e42ff85ef0e611de61e383bf08ea009c275818b23c91c766388c4718ae1c74016476b8d4231c402d8c468daf1a4c36b47699a7a2a8c8288d448e8f184c08ac115286d1cee0de81c311be06340c4809505624f0c14647319762315a38ed2d3215e498a383cc4f187e30b41d594f88bdf21943b8885f0faa17ba35bc6930bfd1a861d18b930d36311a288cb4d0a662d7a20bc7390a22105a335ca8d214e30522ffcc3924fa30f22d6cadd005a315c54d8c4718f62edc61a4571902230fa29acc310a7631da21dc43b185616b4618443b8a66125c3d88c6084fb1fc439a8df8813f1ccc430911f04fa14d421d870710661a7c04f45358afe233c28e8afb0d3e2bf21fbc7fd0faa1fc437f802909ba2f7457989b71b910e8e349869517050dc637f84dd07450da6a3685fe8603089c39882ffa0a219aa0a2c1450051085e25787370e723a347938d48828b39ac74383f71d1903e62278b1901f20dc400c85e71eae4ae417f8217028a47640d7414582a2149c00c85e722464ae443d83bd25d60f04ad9844f0fd210cc136802713e6141c0a285230b32165406142178032448c07c83c1042e0bfe00c92b91eae448c07c83c106e2) (ReplayFast.packedGroup 6 0x3e422783890152015c4f089d713f222242bf8153042e040409b83f7159e281438c920d10be10ec85383a701ee27d221dd461223e4e247a443f78ebe040210bc44f0f4d054e3b08100826f1c8c89185e7078e0efc226815309921c52080c44f00ae282a041c53313f9015e05480f9089e0e24080808326a2015c5678137047a02dc10b8f491ea20da488f42178e460bd41af834506360fdc9c34137889e0e2411e80b706d2027e97a83a080af0404041844f26a202a407c8389224256cc89185e7052a197c1e383bf016e0da4226873310be027c39189530e2a015c27381b304f207f47a482170d421fc204fc1010eca020e08080a901f2113c1c4812d0a86020c04f8137032a366c7a48acf016e11bc3df88410ee200b4897843b14f911be6cd8f96813f1d8422780f9015204b404f8c370a66319a04fc10101f20bd42278083159e02a409680b70a860e24399885f0f724bd459883a10e7a027c8d784c5229a24bc1df8a5d0466507c12e826f08dd0e867aa911e810702a4ad99123077e0f1c52e802101f2113489081010cbe08cc570825d089e179c0fe8761027a04b41c485950742020c39c80290a66351a1d0c3a10a662a22041c6a1276a1efc3dd8083225d16569da80b70e66217c3dc86a108df020c64843a1987615fc5474101815203e42278389047a1d8c08083a10ebe06a20efcb2d16462c9c0ef808083534d447a483691ac206a21d0c44f1eae0a1a080c44f015203e411e876306d20e24080875f074251840ca92f503510e8607c80a9047a1d8c3af844f235e0fdc38487f91661040607c80a90dda1d7c08041a9816e447c0d488b681ef0d7c17a872312a60e8407b951a87ef0bd426292e712a650142f483f70aa50ff64ca899687ef0f1c13e40e98e460d7c07443a7874e167c848934d0cee4b1214ad5b32246288c42b427da29a44cc36e854a847b14fc423412d8b5e04b2041cb9518922a74041912883fb08cc8d941f1949e27c414a8a3c827b08cc97741019eae56cc89183bf078e11342f39121027a07c401084c90222050c4f28101062e458c34292b1215907c6226802725de09e411e88830ce104f6ad992e7004e1b8c13c90ac815303e4227838903fa04f405481f115062b3c05b827d1e924e44182427d959e02dc9c893e104ba0c1497893a51e4a4cb2135cb2d0e6a3e5c391835f0c5a4f820f8c44f03fa02a4567813d016e4e441c48a8325ea447c13e918081531d7c05441df8d1a2c7a054c44f03fa02a40d4c9df166104f60fe80a901f2113c09e875f0352149c0ef859513f5077e0d4844f027a1d7c29c87950a0d06a622781fd01f202a409e875f159e077c7a483890352365c4eb83fd13f506a622781fd01f202a409e875f159e077c7a483890ec247cc0d441df85ea1d849f0938908de09ac2cf84cb258a1b2c9ab413d815207f4227939101f20e243358f491ac204f456787f110be077c28387950cda14e44fd41dfa41a09f4711413d827a277ca7b846f03be07c41fb466b83fa02a407c844f07120bd4237866b0e5a27ec33685068e5b113c07c81fd01520bd423783890cd614e4396879583fa02a407c844f0cda27da396c44f0a0d19ae9c892f5159e316413ec5ad04fa1c648b745ad8dbe217c39986f517cd11be09e89df298627820fec44f03fa2a0c22781fd016e02a4376872d0ebe448c1d29391071211bc399885f10ca1f9c383866a88df113c0fe80b701521bb4396875f1e92448c1d293910712081e399885f0ffa1b7c8288c650d2630ea0fec44f01f202a4376872d0ebe448c1d283890b5a07f410389fb01ca1e549068c5283fb03e4054872d089e1d7c29381fd0a0d081e7a483a5272211bc10386df10be1ccc37a81e915011b7e3fe86de88df11bc4018867241a32243498c428b5b288c2d685b088df288c1d285e72722137425c887b139e065c23794f30b611cb622780a90dda3d2489183a527220e2445d872d016e2a0c39987f510ca1f9c38389b5223d1c1e5418707184e315c61c8f5318a51fd605b873310be1ff48288c668e5b22ec05486ed01f2113c3b280e514151c1e70386931b791bb610a91228b2b48ac0a585190c2618449558d6f0cbe55a49c485948cdb1cc43098611255635bc32f88cf01de165687f81e483fb448c2f38215144603942d681fd0ec2289a0fec1fd0b2a175c2408e388c3f4bdc29c8f5a8b63179c2cf84cb10f64d5a2d6d0f529e6132c3c888d1032d077e1228729111a25d40ef94d121660a7a285d27d13fd0fde88186128283184c0228140861f052c2cf84cb10f62732072c5e72246052c394854110aa1fa4136887b158e1f642cb9511138d02a605480e5089e4ed41c4830f179e27ec4eb83f71f4a0ff439a8a0687fb15f488f871914090fde05483a3889e2382187c0a9089e0c363af8a0a826314e44fb40a98152039422793b501f20e240988bcf0ec22b7428381a923e602dc182c8ad223d06a656e946110de200c18287190b5a2a5c6188e490e0d04c63af80a8816f1c6c38c8c608153039422793b5071202a456e8507016e2f3c09886f50e3238846da8b0f1c4606a472d4131979e1ccc13e911f10be0fdc52540b7889e02a4098813d16622b5c32d86090082095c336844f1ade2cc456b865b00821fd44f7816e8153039422793b501f20e243b18bcf061a1ca40a580a90a16))) (q (ReplayFast.packedGroup 6 0x39605b873310ca1dc445b88511ea2447c0a082f081970e940658087089e00cc02b906701f20e241fb80df020203946248141816e1ccc43287e7026315dc3f08c7718f63d4c62e4101823a53b41e395b3089a179c391840d0e2a10fc119840881cb02dc39988650fce2dfc350911f0e7216ea06fd0670ec20402065c0870066015c83380f9089e0e2432f9121165a1cd40548851164e077c2bb8b1e81531d840d140338152113c06580a9006603e42278a830602141a054c0332246113c05489e113f22814304871913ee00b4504869f0a3902a6019912300ae03e405486130c2a1c4438485eb1366199406f840d0c6e0a0c0ee8623053e189446d40df93661d9433286130e12185489181f7235a037c311810d02864dfc46d40dfa35a07dc2a38612815300cc8918057089e0e2445b80a910a202ec7a8840f0df21c641ce8c31188637fc62940a9810e00cc07c83010ec2113c05b803322460e2405480b70e6621943b888b716fe20b4178857b18b102a61c48057089e00cc89188b701f20d74a2781cb074100ce2278033019600cc02b80f9089e2a0c0988506806700cc02b844f071202a44f089f9140a27dc51a87190e6621943b880df005a0dac50440df889e02a41d280570066278451a8389140a1c64399904f2a0a4aac06f87a1051a1d9206fc0330bce21ec02b8a39074a113c05489fb13f215ec4f08a350712281438c873310be1ff426e86ff10ca1dc43ea904f2a0a4aac07c876105fe173c2e98141060502a6955805700660e9407c844f071202a407289b3159e06dc06f8f5103ba08140f2807f012a023c1e5839507220c3c05b82070e661d1452a912710be1f543fe8226861f14f473941b781ca2aa402b40e581524aac827805700660e9407c844f071210743b081f702622b3c31680b707964ea423b8733072a197c42f87d50ffa203c07281e500fe06dc38e81cb0b2a20b2113c95f044d06de8d681f70c5a154c23b84f10b2615a42e5858f036e169c4f3817281cb02dc39988650ee2217c40787fd159e49240e5871d074203941fa80f786fa1b6a072d05124fa316a054c033074a015c07c844f0712179c51c89b3015212bc07280f7016e1514399885f10ca1f543fe8771061e081c3a18745074d081e05b8207081d0c3e37f873d09ba105a103c0b70e6621943f38741040e1c1a07bc9b32242197c2f3887b147256cc955904f0b621fa4136843729a626941e58477072a23b43ad8e7281cb015c4d98765015303e402b89b3006628e42f395b32556413c1d2844f071203943b081f7016e18b4399847710be23b451587fd091a03dc33d8d4f0396308c88f4033889e00cc45b83a500ae03e41c480870152214405d85071ea2103c38c839d0b5a314a054c0a91506032c098c1f7026102a63b080a916fe3d4445b83a506e207dc09880b7061e447a278c47714c90c3e39988650ee20c3c2bd859a861f1ccc432877105e313c46fd4131a55615040a5954302e60104966801f153102a617a80a915061ca443590ed259a01140e181f7019704c44fd40a9a7b64aac17a929928c222dc0548047008a4fc2054c2f521da1c5c399885f289e072c3f840879366015a019c0cb089e015c4d982f116fe179c89083a501f20e2428380a906e2021c18780328153141c5bf80b70e66217c3fe80a9081e1ce43178768881f346488f40cb8ec203e402b89b3089e0bc45bf85e722420e941c4808701960dc64fd89f90d4215ec2d642f185e2113c02b89b30bce0e941c4904f10f6141c1b889fb13f2281435089f70af648342d6885f10ca511c3ea877102a50dc602b89b301f20bd43b2872311960d7c46a840e85e3015c07c844f07121d8450585e710f61d8c3b082f5074a07dc45482f1016e2a0c5138733015e217c8cd87fd0b5202a408181cb0e66217c3fe837109ca365488f4343a7c209bc1a146378c2617a457b835f068a13ec04a8827054914f608982a386ca08dc9ec42058cbe20345f2924f0545037e142872303420bd41af93e122da21ac87692cd012a010415281c30ee6037c102831912ce092c2a2822080eb0efc1e391af089a01d42a9895289e7002c27c8fba851b448cad9828d0e7602544d281d12b1e081221bc14b0e460c6c9ec8637049610dc152443f89921c8c4a9831929a6404a181c0f706050bae04a94e2830b0efc1e384c30a7a061442141dd803a01dc0f282a083471b1c0fb906723c20474a15854329da132427a83e5087e0f1c0e1807705d607fc83481a303ba08cc27946438c9e09122cac22712be449a0eec36d017a553c0ee86428a8f17ac2f485470b2a0434013462d823225621aec2f50fda063c94c835d06b643649558bd68c47184c33285eb0aa602540f24595812a429415182a50672209a2a3c1bd0386062c04a855288df35146ad8fed1a450fdead99123077e0f1c22685e7147204f43bc40cb8a4e179c968887b255623a4065430386060e9e52a822702a6449a0a0c5e72b6623a48f684210e26050217fd04f0bce070c0de809522860f2c4768a2b072a02fc2469498810f197c955904f010e252c06094db14560944031847685e313449669242844f0d1c17841538a8e50e434e9522820307dcad983c7077e478408e854314ba188c17581c281ef1d0407b86931b9241446ea40f79c4e414472040a98e82089c36b82fe80af) (q (ReplayFast.packedGroup 6 0xc0604680a98ec23122046c0a9011a4d442bb857f005e29da046c0e521ca0232161c6971aea0a52046c0a901ca055c018808d06d20d72046c2c3015203940188157065622041ae87f306020d042cf891b18d21cdc820808d0a690d7617f87f286571a5c28382948587039487280a901ca055c50082a1868227da054c0e5015215fc2bd82a10586045c40e8af285871d8454e42a188e6275a054c0e501520e8c01881a70ec220740ab8c6706ba30da054c2a101ca439434b815701522c82150c2c301ca00c41b58157005e0a841b8832b18950dc634b815700d2039a150c69718b24dc4150436b805e1a5c0ab814b0a820dac80392cb0fe6165c0348c5886d721dc0ab876100973164639804b19150cae1ae899c858711cc07289fb0d2e055c03489f68513439407241db965a485458e41a78f8231ba07ac14b0532259c0d382c30466378407a95112636148c0bb80632465069e0a5829912ce05cc161931a83331c8c35c823b064d04de17a8f052b62255488e9285026e00340ed8199090e163c21a896c81cb0dac225801906d6069c9da8b191e9226140728c0d25ee187c1ac41a7a89a0a2419581a686d71c340188b03005e0dac6028bfd26a20d045fd436b805e2afa1aec53305fd0d0629d82fe864702f415f8584864312b462043038a76039a17fc69705fd0c0663e853b186d0bfe1c083ad15210bc646183230dea12da150c3b30b590a5602b85ad16aa267439986f507010a3663e8c5905ce312210bc12b042d0a061d7814084ff0f4c31e426580d230ba11ac6990d2e2e0a113c8b9242a310a10bcc830d26310210ad393223e217c39b873914ae47dc69a420781ba12ca02bc5f900ad081600f843080a717c402941fd80462b120fdd067156d07ce2f8827e83e317cc1f641e18be6253a0efc4c70f3907762f2845a8397469456641b7801624e2046c53f0cf9014e17d8234809b0234029804c834703046d341858cb61e1a0aac71b0c9505164658780826f03542ab40cb8196311a095c697137904565c58b8305ce2e1207cc3a50011039613995b1042a07cc00680112266039438892e112a903964cc84870871032e63d82e718ad015e1d983ad133900ce29d918c80630e2422780f900661794429872700824ae4309861105420e944f08b1d163e04dc02b84d724320efc0658115146211342aa8b2d159e08fc095814903c212e4273932b16461e8c09c871b0a66102c399885f0ec21f542578b270aee12543fb858708a63d0c0188f1e80af04dc227803310a6010495c8b1f163a27842f28613074a184407c8389164215ec0a08b23029603940a280570d7228fc8f8914324521e14152414585ea50345e441418a7238ba072c5e50c264aac827885325720a84308872702964824265859f05ea39cc10d80570c4e011c022959123e2039209bc44f00664ae4598412b98de18ac14c41158bca184c1df9219064220ca065c5e524320efc065815514610396265859f054a11b42b282e30ee611a202bd2ab0e4e11540228515079623c414f8391011e0b8c47782410c79010607c803310a617942278389008201d44f08b1d0d42233458f805701ca2cb439a93db16fe06ec13f870316461c6c299911f0aee1d8459340e5a24256cc89182950d7228c44a18816819746bc2628554808300cc07c844f008201d44f040418066214c07c844f071201d43508b21163e010402b93db16fe02a658e80698af614e41d585ac80af03e401980750289010607c803300ea01042f2844f2246413c598805700d1021e0578f1b0ecd01a689089430e4e179435c80d105ea232c0954057a5561ae4ac88a3f0726450c96681c122c644142cf9558808300cc2f286130066214c02b8bcf089e4ed407c8389074a4e4403a8b2100821eb42d6404182962c849c883a51ade16b4293850702ea05cc02081fb00d101d64298657050208ec9fd825701b60ffa02bc44f276a00cc42980f90712448489192b9074a4e4459086a100ae2a0c2d6405796624aac39385e50d72564402b844920b6167c3ae40578e4e0bd41af834127c500ce07c844f00ae00cc4d9807513f222245028a090e8e1c6406589f7005a1a7c0a0851c80eb015c0198087136603e4227838920ce0474a769437234a0f1c07280a9022a1c8c03a834306d2518456780b70e6621943b8802d04ca447c8938a5513160d1c3d88497082104560728aa9015326cc05440e5823a53b48d29437078e11344d991210bce197c0fe8a5d03664f343b2408780ae113c1c48087140a1c644d980e5224627dc08a80830e66219441c8771026d045602b8033089e021c44480e5022a448c07c89b30d42281438c838910b2085c4fc8859269a21447a8911f0aee2802072c0f900ae00cc043844f111226cc1c489f7019603940a0c217030a020a072c9f7140a1c64399886510721dc40728137941207c4080c38d0059039650287190e66217c41e8861078e22241df844d0d4227e40c284fd10a202eca30805b223e2e24722857729d6422472340cb889e00cc07c89e1111204dc50540878066015c07c844f0712419c08e80b7010e032c891913309ea22dc05494610a4e214406fc265223d032e043803300ae419c07c844f01960da406f80a881970e94043844f0066015c83380b701f20e2406588b70152214405d8f51223e0394391807504c9) (ReplayFast.packedGroup 6 0x4f4c18ad14d02d644ca0ebd1af122622ac48d88fd216a245a0cdc049250a066a024c09902420f0c024419b836625241d48709062a0edc01386dd217a05bc4d581d703a223040cd43b787764a1c21688f2875306cc1b382f9028604442d990bc86cf06cc01384ff07764a1c216918b0c650c8e942832305ee442a191c1b3129205ac0b2866f062e52dc01383231ec642f2153c3670d69083e1b789c6824b31ec632880718ad016605b8a250e66217c432882b0ee2364c075863b0aea0e9402c8c7a81eb289420740eb98ae2af46294007816e055c512873310ce2094432877110be1ff441580f5024a071c89a8c3b1886242448383b7075204bc25d85db22ba001c174828c800f218442f876d054e0d1c10780eb000d0ba639b8739187a232c6094125819630e41748124890b212480480c289032404512868b0d22319463d8a9b005a315c82881eb074a172489e849120aa31c2238c35f256911a64fd89f905ce280222dc02105ee08cca6244538e6e31ca1aecd750bf234641ae836a889301e400f80b3016a11245fb43a3813645841d181be889f09c49df40a5885e0292225c4d10d9d112627983ce820b041433f443f885a009a21cc1170ec90b1604d847b277e0f448b081bf04da09c49b180f105c64884230418d885e25dc8968765058a4c443a7818d04e2128215bc9a5079d03463678b592b261c7c26191971eda11d439286b9056e1424068443782d605b48b0406f93421c3c0374435898a204c2178f6d132623040c688f7249a1d543f14433831e0b12218d3bb28de313a211cb7511262d2a20ec1df08e9105e26285a32079104608694d2881310a4240845c87eb19744d843cba7aa48dc0d943a381e254121bcc9292a0a4b52179c9e90ad64ddc9f44193a50e1a0413c802681c30e7c07041198232521a070c6810cfe0384179406f885e4934abc818f032601ba190c42f0312159a181c635292d0ace158921e826f0e8c27d41258196415c61c40f598ba313c4cf8c3e81cb03d46fa40d781ae194409b80d70bf219443f940d78bf21cac08b84eb180a0c0c07281250e56045c27580190bf20fd406b8273022e0fd460289f300320acc600871b0e66219c4128321098a1d7c4608c0d0fde160484643219802300c790913c856714fc3af880b17d20f2a06bc72b022e03942758c05276a2df434c82b30ebe303409289f3003223e41908c0128b6020439994cf0e6e21941d280d68643130c29f89ad177e1c84497870504f20bec845837885671cac08b8b7d0d324ed409284eb180a27cc0728019056623ac19094e9223e0204604871718024344ac984c3232e2efa092c72b022e2ffc00c80e5024a09cc395811709d630142ba85f9276a102206bcc030ee2035a092c72b022e13ac6028bff0aea17e47a48411181a1a4409244118ebe1caa204cb7d0d32049609285ac86931a643ee41c9869207221fbc2b12b4d0fd6542857918090ace07291d9085e0acc51f882f182254621f6c3af0b590f2e55c89a9177e1c14219432f953615f462b42778cde13148998ee71229035e217905523ea2fdc24880d70db21a7476392ff0d06168c13b427384e63c1404c809303c201dc211852911060cbc15884290d050ece634808d189d0e9e5c2808d17110e8e13c8528869f2e045c283af0e5d0c86542857318050bc60da804c84cb1a4413241c9a7a60722159c4c5085e4624aa683a500420acc30142658d322e4a111cc592672319a0e4cc170fe10136217899903921c3c0264217842e15b42b98b04842f391c2bc8afe834f31c40468c56826f00bc59a40f59cb60b9c711408d875e11c2019c031011a00cc07a802f16b903d6018808d188200ce07a81370066023401881a715be099497d815718be31d4491871b0a62020481482f10e721cd42c08c83190a306c01686af2589069e018808d03071d846424137826e439410b4137806202341118c06806700cc07ac08d005e00c40c14033834e006407a808d00622a54016834f2b7e208409b8c75140622042c08033185d069e0468031034e2b7c1d180f5152a31d4491821704ca280c29f88810b0230bc24a853b137e17142428e8c842f0234018821705131d7c64242658062023460341a781ea02340188c07026f069c50140f581ea0e240468031152a3144190834f04c903d604680310746301c0ab8c5101ea31d44918d65074e04dc5c6869b04c904de018808d1652301c0ab8c2f2b824e3463f8f9b104503d6018808d16523144603815707460a24132891f0d3603d409b8b8c874f31d44918d6505e2320a1d1c34f28a10dc61198298851300c40468a02830743945a040f5829615041f98183053208ec3b080f4830721dc2a087130e2222fc0c187d8811b0394046828921ca5132144c0e521ca02341a7945125e21d147ad8289242a1f3441884950a7620941bf85c886031c6c583428995660236144808c815320ac42690b6811b0c0404680a926a10c061b8808d060203940ab803106d231240738a8b187e30ec0f5871b0e66219c41285c9093a1d7c6234371811a0c044fc8b1f01ca00c41b888810b020e8c073859f151630fc2b88c3d03d61cdc8e78919025608d4ae08c42874727e429f890b163e16f42d74371811a0c0407281570062141c1b880e718720ebc2d6875f02550dc60468c4886d730e461282811875))))) (q (q (q (ReplayFast.packedGroup 6 0xaa416882d7049e0bac11c90b32a2202c410d42398bf20f2417591db04710aa62fc865d047600ac0a5932b05ee52dc39488db27b24d2417994a504a25724031844d04360f74154863c85e708ec0a5932b05ee52dc39488db27b20d9412895c900ca018c11cc1130435020e019802b005e419c50089f9061a00bc4fb857702ae0d042fc865d0472282a015c02f00562384015808305e617e4770809b0cba1d9439395870332116c22a42f385e600bc01588e085e700ac2a58a49005e055c2fc89f913ee280417382cb0aee27ec2c082ff0f6a29443af865d0473561c45a402b8056020c77085f90056020c0ea8449043a07dc3b09161021a04641ed809b0cba1c9c11d85e101da12841e8823905e60ed40ae421d83aa0874770876487b7093c1e840ed817a276c0a380ed062d08763af87230892026c32e823b2b0e066415393bf07a205440f286c5001e009410e863d079e11f423241d5813604740ea81d30b51075608e916103de026c0e083250e461d7c32e823b0336561c02bd50b067900ae041802f02ae17e40ea87270cb208ec095802b09d22a0c02b92fd10be20ac02f83cb01920b0c16b819b00590b0e4158157005e0f2c064823b0e4e0b0c942802c87972a0c0f1836b20861342161c82b005e0944032819b05860f2c0f180c900590f2e1b5921500590b0e7a8912701161fc20f1c08b035b0ebc1d68c38811730942bd8c2680bf055c01785f909d22a0c97e88650ee2217c430812b017a276c0a3954f062e1e243ac81e30a924e0c229816b04a20b2402f808b0dc2125c1b592671871022e2a78a55109e447a02fd1271ae6545430d40578ec200aa027c157005e0da497e885f135e0dac8218c588057075432c8765079615142fc83c903aa1964257802f06d21c9c11d88db010606840ab80e72b0e0a9c027824f07f640fc1759231047617e41e4840707f60a142d383db0bf20f2430b8027041207cc11891930f5600ac3bd805701163a7c78584031e0d015e02b844500be3c1a027c5f901ce15141e484af005e0da412895c900ca1b1416181ad0526122438d8057009d0b0e2a285f9079212bc1b4836b0586015c2448a5489a30eb461343cb83aa196411d80830bf254241a582510eca07b611d84d7064a1c9c0cd811d11b6561c362841b03da003c04a845483db047439385e126e60e6c1e681ed079624dc8c981c2869708eca84872711b6018c26884eb05ea0d2c25e44eb89ae542408e841b02ca05b499583170f1241a4226906d03f6269c4e544d7823a051c3ac831689a31c9c11d88db00c61784192811d2b0e0a9c20d86c502ca4dcc4b9932a87c30a9c3624325823a2b520eac5f90cba1d8c01781d502ae0c9454180b705260dac02b84b2864b07540178a830bf2197405b815705260dac0e382c3130a240a149c7450e821cf407a41d5810617e432e8d5523b60b643b1811d0ebe07541ad823704660a7c1528283036600240a2905d05261bac37185ab091e52bc192435b805e0da408e80b702ae323c80583a504a207ec27a81650f11075603986e3278619fc47d8008833743441cf8326810700bc0cd81d50cb2282434888e1005e27dc5008a0b005e275c2bc808302ae561c0cc8f491ea24db404089dc83ab00bc0cd85f9061a19720cdc02f02ae17e40cd83e10e4e196411d81d5006615643b0841f0942090e26b856f048613447de835b25b11346168823b0e4e236c12880630bc2136425690a8848700bc0ab84d70ade107c2fc85590486114405784d105ea109c4a044d795064bf442f84b709ae4c241d044d7a5ee47dc7ad44d182ae2a0c97e885f1e920dbc7a893b9090a15bc3f884b78d1600b2250c3270d7a1aec121441f82ae2a0c97e885f0ffa02f44ed81471e920c5c3c4854908a615bc3f88691034e30d2121c4510186169c049943a83ab0f8411d872711b61964017819b0bf215140198be9096e075416882d7049e107c2d382030a4a378449388a70486119220fc9db028e0c5c98d817683ab066c01783e10cb200cc2fc8be9096e0754480823b0e4e236c12880630bc2128420f863c894300bc34e829f04ba4bd43e78c8e83ab066c1f08659005e00cc5f484b70a8a08ec39383270d7a1aec26882510b4e276c0a381d5062e378425044d184761c9c46d802f00ca018c1cf813503a912de1f0823b054e1c9c46d9587005e066c01981990bf212dc12882d70406149409a88a7001e115225bc65900ca018c2f086c526e6107e810841e87c317e432e876307c112ce805802c87c300bc0cd8a830bf219743af8901016e055c399885f0ffa088c3f941d5828e05cc0ea83168337066c3938659047600cc19187650a86077c029807b00fa02c405980b529ca434c1b783e112ea18f2029c54303be08ec393833f076e12b425082f500a6251438a44a186de4c6c0a384a0895b03041639336894308ec9958177090f018c22643b7847642a49dc82f7145d0c8e3b09587005e06647a88f490bf2039c11d872711b6055c1b48be903ae4b5c9e9911f0e3631746328e49151d075e2628fbd10321b743cb419b8bf219743b180330bf2197416c802f016e055c1b4873310be203c3af81d70646093411b823303364bd47aa802d0d16402c88f83a527a62be413e41d7a9ca075a191c157005e0b64128806500c60c8c97a8f55005a1a2c805911f074a) (q (ReplayFast.packedGroup 6 0x48c039801100c605bc12d89ab06520f8c4e38e7282470a8c07c814b00ae018c0b68123026239cc9ae84cd0efa1e22098c3d90dcd03e68b38503061d03ae56991f327123974819816b1bc2095c49382370466044c09180bf0dce39cc9ae870f114e0fdc22a4095829607f404a8173094626ac089940e812b378409a88a300c60cca02bc16f13564dec02b407390da0f3c1ca8e7280af0fd4073404d800e16bc2834007a3b6001c1438007164e2c8c29880b702ae015c026809b05ca016608e82d2809b055c05b8007164e2c8c29880570e66219c412885f0ffa01cc02c8653090229a4853804d163501ce0ab85f9080229a42bc826b013d01660038b31000e00ac0ab80b7164e2c8c2988057163a1c8c02c83bb20ba0f0c226814900e60bbc14e8095004e38c446d4095804217d488584ff212e323427382aa80e7467413888db004d016639185f900e60164049887305c652441fa405980b21192039c643054a0a7c46d809904e20d9a02cc46308524bb202bcb270e66217c4158b1f03b62c7c2bb812b0e6621943b8885f0faa20ac58e91fd075a19142ec81531911001e039800705b20f440038057144a00ac0ab85f90ebe4bf442f854507920f2c7e5400780e6015c51280b702ae1ccc42f88650ee2001c04d81250d22016404a8ae722690256432877110be20ac0754007816e055c149812b000d01ce02b8a25016e055c4808073012a1d7c25b809e812b01cc16c80571202289401581570bf21d7c97e885f00661514749809505e23ef47a487f104b63de40318601079e3f2a04ac157144a00ac2d581591fd101ce02b8901144a02dc01581570e66217c43288670ffa2094019848100e6013418293a5265a05fc978404d809a09cc97a831080e728940ab873310be1ff44338825090224047a487f10a8a3a4a02bc0b702ae064408e80570eca0b646aa83690e66217c4158073191e0d6c064823301f101ce0c880570eca0b64192811d005601cc8b091e303de09b42538a2880e7064402b8765023a35540ab80b706d21ccc432883905b200ac2fc8253054a08ac1198009057a16244dd869d0356322a02bc191023a1c8c3af8073012a026c3379161038207bc02b84c5028a0cf202bc72325760f0c1a18056812b055c05b83690e6621943b8883910be20ac2fc80e709660eb40168227188d01ce0c8875f02ae02dc1b4873310ca1dc43f3885f0faa20ac2fc80e7023a01cc0c6913302560e94301863b0bb2310c644813102a501ce0c8875f0bf2047419280950836055c05b83690e6621943f3885f0f8620ac073872300e6026c33791610fbe21140e0844d03de058c01084c9001205ec20687150636030c15883a50bb20d4c8f584290d064ab4248825d14aa0cc4237407382ae01cc14dc2f7244d025617a916d06be0aca039c073012a2112039c12b016e0da439988650ee2217c3ea882b0bf201cc00483a50c0618ec37e8c430e7e0e040a98a54832300ac0ab836905360b641ed92fd10be20ac0c892f5191e1a2c06483a504b60c54188c45327a61fc20c8c3db00660a6c16c802b062213144c9842f11820bc475d819112ba11fc514431182ae0f6c019829b05b200ac2d5804904b6094c9428233075206cc188894902da05647b343db8ebe0a6e14d876487530ea41b3823711b50a6e1b480b70056055c391829b05ee08cc885831d04ae321c0b284f5074a12ca14dc02b15a600cc024829b0677105c26c840d0292030a14dc033009206cc4a485f901ce1c8c015815727120cec01383670cde0eec0f2816b07ea096c23e843d125a0a6c3c7802c8093018c024433b85f2050c08881491e6100ae872802a865b1c6c5b442f3964215d4140402b80560a1c01585f90cc10b9649a8b23164e2c8438d88070e6508e6393932b063218f40a38e3481072c7c59382e7164100ae04187630bf21974017802b01062384047c23b0e5215040a593d929f6401c28f88bf0b2e297c2de4083805600bc0ab8083011e141c11c89f7140227ec2a683af05ca196416c8a0503fa1c6490695b910be00b43fe83d1054a0a7c4c2850b013209c43af8a3685cb00bc4fb83af02ae17e432e8a09047612742e391f924761a743f2858108260f4c505939726e508e6017808f010600ac11c865905b21d7c17982e5045609340a883d11202141c0ab8c59075e322c906885f10ca1ff441c84dd09ca231c25c810307a6149486d8e7285cb0bcc015808304721964017875f05b2023c283815729f64f6414c835305ca0f4414f8f4904ba31641d783db0fca1f9c3e18865065a420c6ae42f38bf200bc3f942398056020c2fc865d17d21d940dcc23b02964f6480382a706ca054418783df0185023e041802b005e023c1868765005e00ac041808f140227dc50486910bf2197429d88892b0e06e44eb8e490e7227d20dcc4c310321ca47b6833d0cd228fc216844c811f2ae463788810b5e0eec1e1862b0a2e19645f4844c810700bc0ab808308d200bc0418507006600ac0ab82390cb20b6417980e50e66217c3fe82a5053e023c1da82a90b4248042ce833b03724f62154cc25055217fa1edc14b27b21e2412882bf0f8a0174a88934f07a610521dac02f0a0e03940e38c5881cb1c6407242f38ebe08e2154c3af187108e6015814b010617e41e480330e52197411d932b26924f6446d94b705ee) (ReplayFast.packedGroup 6 0x2458e853b009e2c842ba8425165a020c2fc8b31073222648ec8055048204fa02ac157164e2c7429d804f164215d42128b2d0bf201542f683992b021414284846d061242fa02acb1d009e2c841d78b270aea14ec0a581570bf23f2c91593891e9245ac59685ed073256047d4806b114605d2027cb27163a233426188810b0220641658bbf163d002601b8287006e2c8c38d88cd000e00ac0ab8009163a14cc399885f0ffa013c02b8b212b720ebc5968055058a29a202bc7270a86077c029c33f27ea08fc4a6404f8bf22c7c1808b2109d200ca004c0371646055c5938b1d05e6055c01b8b230e362c9c2988b1d009a01640ab803716461c6c59385310e66217c41588cd000e013c11f8053001a008c0888009074a24ec06485ed1659014e003804f047e00dc015876502ae2c8c38d8b270a622c74026873310be20ac46687270bf2014c2008b2d019229a41d28579087613140eb837304f9014e11684c0809f055c01b8b230e362c9c2988b1d009a23340038727005617e446d8765190210045348579087611c40eb404d8e66219c412885f163e04241bf938c806f001c015823b006e0b641294037800e08ec01581570bf200dc0a5808f18c64f64a7d8299257e4aa416383df00ae01e403d800b00ee01f405380b121a212d41b78df3110201cc22f890b01f200d47c08f8f0f263d0201bc0070e4e08ec46d802b0bf200dc02681f7235a13a402781190bc2543481f886d2405013e02685f9006e13a41e4804f00c60baa027c12b000e00dc02691ad0bf213a454187270476236c01581570bc2298ca86848b0ec2017c97e85a70586217a026c037000e08ec39381570bf200cc049804d0ab21d8420f819b04850136019823b0056150c19181df00a6218c05880b329ca0dbc4ba4037800e1c9c11d88db00560a140ab803703420da4026809b17d2013c2a2822100ca018c3b283e114c5013e393878303f620ec3cc85be809b00dc1b480070056055c2fc84af009a15141e48fe51f96078c8d480f906d6125c027404d84760d2c12b4037800e1c9c11d88db0c2e00ac142815706d201342a28f8504ae3de4031820b026a08c479187ab0f4a00da026c033000e0c8c3b24007800e40040038763000e01340a5854107e600ac06d81f7235a3f24a0785990246030a06dc007009a21dc0ab812d0ade00cc3b0845302620394645871902a6420c42f882b0ffa036c0d341538c3e14e49b78c56809b001c3b180b7000e055c2fc804d02a62c8c5958b1d09d214cc5908733075e050442f8741105618ea0a9c007009a46b40fb81a100560a140ab85f909d22a0c0a9809b22c204640df810d0ec20f44091813101ca05b421b92970c320f3c23b8219072e05742528a2b030e07920b6c1f7023246b40d08fcb04421864124847701da05720a9c007009a17e42748a83016e055c09581530ec24bf442f882b0c76310c0e38c5282a72a0c39983cb10bd051611b82d104b1013605b80070056055c0268b23163a14cc399885f0ffa00cc59583d514d202a459083af00a902a62a181df27ad013605b800700560a140ab85f90066110c026807700fa15645fb84610a860e9424889130fe614cc7868733055a4952026c033016e055c0268a8301524bf442f882b0ffa04c407280db18ca315c02a8a9a81cb0ebc62c40dba0161a4495686410bb24e94a67856f035e00b2065cc35230e30c2054c761000d024e255809305ae50ea026c0490056001c3b0854303be055c52e844d0466489c1298257059201341d280a901961ddc01640cb805a0324415884d18ca22bc85b40a9986a30c41c280a90c8101362768a4109e9001e0658287009a055c00390670196020c16293bf01b6190c19a8298819701340658ee1000e013483380cb23b6355428382d90056055c3af80e50e66217c3fe8ad3076a094c154823302461aac102850c8197001c02685f901961d940a5872923e60a8c09f82f5281504fe04d8145027e003408c948528ed051605782cf021a072a09fd0670892044c039924b11ea480a065c007009a419c01581570a0e032ca72890b028a04c40da813e828b419c28384af0bf20f240ab91f301ce03e418982ff1f8e125c52a40cb800e0134833850702961ca4015815701962b4c0918131027e1aac24d91ff040a497a09fc0e502561ccc42f831323ee3162065c507095e17e41e4814b09ee055c15180e701f23f2c7978fc7019604fc7e7916702260194085413f839a11ac935813e8197127406540f98bf206b407340578532121c12b404d809a0a1c02b40db92ce4f6417b824480af001c02680570c8653ea02bc04d000e00cc2d78b210bf2233458e86530056055c7a4916b165a2cc42d7814b0e52190c9ec829911b61e24153836505ee015c0088099054a212c171936301b602bc0b783e3124e042a02bc5af0296009c09a842d250e412c15880731ce6024c02b902108bd01368ed804c812b117c485404d800e1ca401581570066013404a82d90ebe03e4a7d86b3045608dc25381450de503e60ab802b000e00cc02680950ebe0b640a5812304b6094c14f806304564b8c07c81458d3a04c464587191bae420a098c5f90fe5048e11b820c81f34f0c943855b004e133c0754095812a1d92075c36f2a2202fc7274095806617e401580070b5e052c8f993891cba2b4c04a80eb01f2))) (q (ReplayFast.packedGroup 6 0x2dc0ab83690e66219c4128005008e001c2628067805a2e2c53d8f951181014e00480b702ae0da4399885f001e001c00293b500420e9402980578ebe0c42029c00f000a011c0038053098a08dc119827d29763ef42158255094d014e8a6913302d6095c12886ef21ae1192010c85f10564ed45aa863b152e15e463b4009801e001c00293b5008e055c2fc8727047619643af88db110a002402b804d0a4e4bf442f883f0621003e0078b230e36011c00381570bf22c743308533015e015c05483d51655003e0038265000a011c2fc808b0a862534119800f0cba094c12b802100ca13bc87793b88043094c12b8c8700ca43bc18b400f8a86253411982f70042077c39383b7067e013499584ad028e114440c823305ee4cac393800f043e014c0dd9587010e43bc04e825100ce2f8a045c08b000a0da40ab80b70e6621943b8883910be20ac2fc865d000e4ed403980c7062207249e9872301ce0bd488f8f6b00aa0f5474440c78bf2197409880550bb618ec1ea83a50c424534899822b02d6095a045c005008e1c9c11d88db009a0da400393b502ae09949e980c70f7e447c3b8808a818f114cac38c16809b13140eb804d06e6206436e404d898a075c77382f509790016023800702ae0134063876306d22c8c0028b110d321c6c3998867104a217c4078763164e047406583a503f644cc25c881f1649032ea25873310be20ac8058603299e2cb42ec856d0d5a493459240c7808e01340038157018e00163b18369016e1ccc42f882b023a00140658699170e2e045c58b8f0bb60f54303830b074a44cc5c440cba2ba182c9ef8c77074a181489986c8800b1d8c1b480b70e66219c412885d100a219441c87e710be036c06586990bf62e1c5c08b8b171e3fb41ea8155093e1884002841481b71d8c1b4811d074a07ec89984b901b62e040148c2d185615b44cd40db901e037c06d87370ada041c4cd8583170d036e62e80db18ed037e62d8c6d01b741ec3af815881971ccc42f882b201618ec01693df18ee533c2b68c6d086a322a063c11d0cde1c9c11d86590f06218c46d85f11075013608e800702ae013406381f7105221cc0e140c796462c74299871b015f1ccc4328771164e017e597941d162101360238007018e0da40038047018e055c02680b70e66217c432882b0ee2017c065805504ca518a02fc157009a02dc399885d100a21943b88839000e011c063811d04ca017c1d285fd03f644cc25c870b0e2602ba026c007009a011a063c11d0a8607dca15882923c2253427a870f00ca111c0e1895b002e09e434240af816e001c0ab85f900e602bc073805507aa1404310813904560c72057c07302b204c483d805481171c6c039cc651e2e3fec5c3405f808e001c0ab804d016e1ccc42f886510561dc431d8c3100ab31dc5c7941d1911013608e866f0e4e013411d83c311b6157c2f0844d03e642a418e814700a6005c0dd405383e60afc09e819906dd011e02a804700a64e4402f4053808e014c02fc157000e08d42fc8a8306d60a546ca8359288e1d7ca274053808e055c003805303c62a0c11a80b70e66217c415863b1b1d014e02380530ec2017a035d26729e1017e02381e3150617e41e4815700d6001c11a805325fa217c432882b0fce032430185d90116017c016406b96462c7c1808b2080bf08ec03582570cb208ec12881f700be29d496c934921de02bc06a81c3037e057c0c785b5254101ae11d872700ba00f4032841501da0e7c13f405f84761c9c0fb825704a229d4859831714ea0c9c06781c30c4e15ac2ef405380a6015683f803280a7001c0ab80530e8a4f746ca82e706d5014e0ab835c808f011c0038033009f07dc08e881b1051011e40e804700a602dc1b4800702ae00cc08e8733009e217c9ef945f10561914a32404f846a1ccc02783a50ebe44cc22980de80a7001c0198287023a196411d82570a362b62027c85f105618ec5aa8c430aee31da026c23b0e4e04740fd84f50e1e1c4c2639007277224dc0b284ad0386031c1284047800e055c2fc804706d200cc0278b2716462c7438d804c809f1c9c11d88db09ae014c128804f00aa139c02f862d02c60ae418b405fa05e404c08e87270bc20f3425e839b06e645cc31e84f107fe0aec24680d50395015608e906502f20ae49dc4053823a00f4031851b038641940339006809f04740fd84f50e264ee449b8a5921dd011e00385f902ae02dc32e83690066011c593804d1639011e08e804700c6146c4959064808f095c12d823705c240ac52c403f822e00bc1964007a1ca001a015c727089a0c6418d823f111500260ef872700a5001e004800711c1002600389e10056055c50089f7001208ec1868a090d221274027825704a600fc16486e1109a47e44fd87831dce011a027c23b0f95011e004800713c200ac4fb8a0102ae08ec1868a09093a27e425783ad0f663f1a004c00713ee2814500853b2106217c415864513f221943b889e102ae002404d80471dc22822023c691093a4c843704009800e27dc5028a0113c200ac4eb800916ae282201bc6d501d500262bc853b2106219c412849d03d61722003c02b02ae17e40038037119a00240a5804f0a822c7402a8b210a720ebc7e58059124e011c01283dd0e950166361817480ab07642dc823f0e05013e01b8287006e055c593802b000e) (q (ReplayFast.packedGroup 6 0x202023c005123617e405880a7235e542410180470fca217c02d853b0a62244c073845680b746bc05881570e661c6c4898ab918de14fc22b9543074a0f4c073805d0829011e00393b5000a0c441a281c8807708ec99540098f6e3162002c00508e600144708005140200ec003800902ae27ac9da94170d32275c2bc8605141600cc4fb804713fe1cdc724875f1411011e2bc9091233e476420c817b005a136c9de828f0f3e392a01dc0051402001c3ed89eb0d3200ec4ff87370ada21bc401804713f602344fb4047800e00144f58a01007627fc2b687371336217c34c87db001227840ab84c313ee1ef41a09083223e27e45028a0b0df63db411d958701a21f2c4fa802d0cb23a845048377228100ee003800513d61a643ed8a0102ae00ec4fd91950aea016a01dc007000a1f6c0048a0102ae00ec4fc8577054100ee265800713d61a640ab8f6d0f7a282c465909123b204ec4fa8419005a20642ee825f140a4c2c3394009800a001c0ab80091402275c2bc8201276a511429089fd13d61c6c34c911f0a9639e2004c0051402001c0ab800901d22dfc01d804713f5016ead185ac808f27d44fe89eb0e721c6c1a4403b800a280400381570fb627f44f58699007627fc39b856d010100ee0028a010012001c3ed89eb288a055c4fe871b0e66217c430803b13f22784391845b098a3db42a5841c80771a642bb805b106e27fc46589f48013282c002d0e5001240040048b27000e001400b8009164215d429b815728962c4434c803b0b5900260038005002e055c02393b5001221dc3b0856f0ec6099404185f918b214e43f94009808e17e40038005002e24049da81570a0e01bc073808700121d7c132400987da0022043c72923e6467c11d958711b60a9c0cb406f8a0e24049da80830d322e52023c0050bf2001c033804704ca1a64003875f1729019e0a58541011e0fcc0fb87630ec23f2432e940f0b32030c11b93d929f62432023c0050bf2001c00b804700a6141c037814b02ae021c15180e700ce00241d791f70b5a217c5bf920d2b0e4f7a004cd95170a313c62687370f7e1dc4a0e8008810f001c0ab944f010717e462c83ed0fe501be029814b00ae0a8c035c43100cf486c09d8063036d015e8308c7c808f001400b8157008e40040414047808e00ca025c05302ae1d1439e806b081e132c38c8deb073a0a8c2cf88cb21224d5c13d831e808f001c0028017008e21dc035804a80a70bdc1b8404b829615041f9808f10ee005c0ab81f70ec23f24a078599018608dca7d8b7f00963122023c007000a005c0ab8115069a00cc00280170a0e001c11a8d1902ae0a342fc832b184a30e41748896802f005c2d78bbf05ee008611f8298802f419c0194005800a001c00b805700421a4434c802f0ec62c52010c005005e005c010803f8a2214b45a74021800e0014017907f14ce00fc08b81570042005c002803f008e41fc01782130e7a055c399885f10560bb408b904520f23b947de810f023e019c5b287c914de014c53c4067897a178426f4057807e41fc08b802f000e24d402b8699162d015e0ab8007022e00bc53386530043447c39c90451695005e40e8004801331643af8c56800b0014023800700122c8c3d6801702ae2c8438d873310be20ac0108b2b0c7600ee1d78b1c8043001c0ab871b0e6621943b8885f0ffa1c6c59085f9163a4ce4adc808d0afa2cb45928a690bda10bc225924d2aca029434e8b2f092249e200bc6991621003e06a80cf21de25d2004c005000e055c004800f0ec22a0c05b873310be1ff40108131016e1ccc42f882b18b20ebc31d8c8a801f002400280470ec208ec2fc87630fe6055c003872715064bf4432877118b2217c3fe8021105600ec8fb918f0f9200b4193869d001e0cbc13a8a7a801f07dc00380210e4e2a0c0ab8c59075e463c301802d0bb21c04270832702061a7400783a704ea069a007c727064e112c217924327e60b0417b823880130014023800702ae003c00b800880a70ebc31d401782ae001c54180b70e66217c3fe80210ebe005a010ca830e821a641a74017950602dc399885f0ffa008401d8017276a24043f84021970200a46138c2d0aea266a00bc7fd0076008400b83a7076651bc4cd40218ffa00ec41580b716fe1fc46c9863b075e0084627401780de005a01dc73d044500863ee8c58801317e43b280e70bf2197454180b70e6621943b8854500aa01cc2ed83d502aa00247ed869d005a4a1c1f2400f8a8a2a0c00381570e4e08ec00786590ebe3e14749888525fa214442f87fd00421fc418181ce8043055c54192fd10be20ac2a280071202005c0dd8f9304221fac3d587a5005a284c12f925b019200ec112400f8eca001c54181570bf2039cac38b7f16b23d44132802d0012312c62e83af03d1002638d87332b72219462b8c4f0efe2e12002c00f0ec60024591871b02ae2c742998733000a011c0038b2700a62cac1ea830b164a219c41284c500421a2c34c8066804313145938867104a217c3cd8021074a199c534405380122c9c591871b02ae1ccc42f880f001e001c00293b5008e014c02b868b0d322cb43188b8880af055c399805710bd014e39384c5009a0be40a192e711b60c6c120875f0a91002600787630012001c0ab80530d322e040438b89171e2e2c4888b86810f014c34c868b0012) (ReplayFast.packedGroup 6 0x712023c0c30e46055c0078055008e561c11d86570bca06647a893f5176630d4a6e8c250aee126407c4047801e015406385750aee30940238c26818f003c05b8157005230d41b4945f0fa62e0202ac0550187003c61b408b8aea003c03a89f70b5e309a02fc73310ca1dc40d8405581ce003e02a800f18f61d7c02f408587aa55c202fcc7d00ab003c04280550ebe2cba02ac0850ebe022c042853b02ae003c504944700be01d4148806b1ea202740618c570aea1f743df87190ee20152061c09d14120a447a8814b02ae419c5648687042e10ec43f8719109a0152035c0530522288c072804080bf021402f806b27b5017e0078c650e36511c504808b02ae01ac7a8809d0fba017c62b406b82ae14ec0078c650e361ccc430808b010a01ac62b85751c7e0502035d447141201ac157876a811700140078c830ebe0216598808b0a76055c04287650cb600544298c8b172a282c38c86110b5e179c480809f0d1e323a04eca430059022e59887650a76055c04288530cb60054813860f276a022c2a289011d263f6c88f9121013a0f54645409d805a1a3c5c3408b8eca021432d80410c52152c89b4085800a3212039d05d08b901ae26287230bce066406389532432261c17c82f5089a022c042404b8bce027201dc65705a9003e01d8b27009600ec002800f140231d403a85af086247cc63e400f80961cf43a087450076001463a80db00d6240421888cb00ea0da40ab86d3016e4e4c07a88650ee201541b480b7272621943b888390a8a001463a81570da601cc5c583d5071a0b34007802c80d7001401d8c751402017e1578040801f179c4c38989085e03547d0900d125a003c230404b80762c9c01d800502ae2804025805318ea2e2c03a8c7718fa0a441518c1904f61ce40b3869d0d3e42b4016404ba7ba055c002836918ea31745c5871b0d2a4e4c88f88650e6e1ce43ab8c7d0ee231a460c85e70e4609d417a835f0e2a1a7406a83f080771b4c002803b00be15d42bb81570a7627845908b1f16521a1c0258b2280bf00ec4f0944b00be2c8c5888b31052201ac39c8b1a80d71a5429d81570185017e29d81570da6012e38d873310ca1dc402f403b81be1d042b685790aea15dc29d803b00ca038c07589fb1202052c02982a300d6012a075c0410d0e44441e089d7024e2bdc09d89fe81c7316407580e326a103ae3438a0a80cb00145018017802e314201dc03b008200ec023806501a3195c2f294dd10c5019629d81570aea1d0424e80b718a61ccc43287710db21b843d8869d01a20354a0e8bd8808f44dc157854a807715dc2ba86d3000a280c075934718a231040238065007503ae002853b02ae4bf44328771283a2fc2071d06713f1037e369800501b6037c34a8689171a00b40718a2313d603ac35040e38d1200b429d8157093a066405b873310ce20942e481570a761ccc4328771000a1a545c6849d0d2a1b4c03983830d4255fc07140df81b614ec0ab849d01be03b437a871901f24f7c06140f9ab0e4fec5bf8f3681db14ec0ab849d052d037e06d853b02ae00149838a0301be0a441518053002e09ec07c959301d903e60028a03052214ec0ab8c7f0e3247cc10a40df800a4c1c391853b02ae037cac3819901db3d4406140dfa60e14ec24e8c7f01be420c433882502c103ae148805301cb1b3c01383c52245038e2f388ed249a1064a018b8881871274061914681bf1b4c4b7865d228e3a3c74080e313721f5a06dc6d30ec903562f3924c81a30b342204037801a008c0a684cf006e156a067cb1708462dea065c3bd078a1132064ca21095d031e17b8233232e43f2061c38326d902ee2169202815f15040a592330b86083c3ec40a9813608740548fda814b236c05240a9a07e1e6423140a584a6095c03185e114c64fd431c892d07225062028c14b00a24b2c3ec8791020901462f98050813b10bc3f1408d8cba25bc7e3408b87261f8a041c04915a60cea032c1110242039c3918087082e136419d804d28ba052420680650cba1dbc12d8233097e1b741dd810a807719bc39184c522663b9c26c833b081a254c03280830076197488685f680771ac401d4083898a230421782770e9e25e2040c053098614fc19b81fd0fa101be08e916103de026c337906703aa1d9416c8d5523c6488c23c8475086e05140e58283094e47aa02ed06704760d2c0f68250808f0474337805d089a10340a487232266131420b843512a6011c1dc80c30bee0194119825104ae0b7432e405d823a018c1e18b0080b708cc91b93b909621e22023c14310f1001e460842f020900168728005000e2782002c005000e00bc4444007800a001c87288cc800f00bc002800711b21a640038005005e055c023805b121e017429c890480bb243c46c807700f646b401984a92382283c77f85411226241438d83af0965016e02d808f0b5d016e03b8543005e236403d91ad006612a45078eff122614cc4824047805e001448d8047121e14dc002802f02ae246c023890f0aea001c2fc805b276a16b41d780e700dd016e002802f02ae246c023890f05ce242c2ba80070bf2016c02e891301020a445bf8963112e039a040c14b00fa02c405a80b3014e01ec03c90d9218a4f644e38e730476251a02ec71b0e66217c3fe812f0206469202dc91b00fa01ec03c87af236e244c42880bb1ea2)))) (q (q (ReplayFast.packedGroup 6 0x31d4617849d190a06e463f939b10ce209449185c8809307941488764808f179c89192eb10f900f66ce820e8067014c0a5954302e6018c127824d0bc60a7c14c93d900a20cd2014c76505220a8c0dc91f3027d0026004876302ae001c00482d900521fe4304865b26ce3d5c152803102a20f44384825b102a0f045418545218e1acc7d3820307d500a60028289001300a43b08049005200cc003803d0062024c157858d001207dc04d83d1008e06fc08c931f05a2009c0c7818900b61212024c0490066001c01e8031055e00a454192b9016e055c027802d18ca31843448f2504ba4efc3b0809e809f00f495c8033005200c41578049150602dc02787611921013e01882af02ae4ae43b0873310be1ff462c8c8b20a20e9402f8c8e809300cc003803d00620abc0148a83257202dc0ab829b0bce448c3b092eb074a0ef40138733008e217c0d787fd0ade307c62c404783ee268a014c02918ca00a402485451aea001c01e92b9006600c402387450e821cf4027802d12022874630404f8062055c891804f074a38240f48e32808f055c01480490a8a35d4003803d257200cc023802d016e1cd43448733223e21943b88c610d3e03da023c03102ae4ae4891804f074a382471990271b224234399858110be011c3fe927d1c55013e391829b0bce448c89092eb01960ef407e8715004e40e407d86b70f11011e14d85e711824bac2694029807a00c40248d75000e00a40ab871b008e296c0278732808f1c6c0ab8029009215146ba803d2572001402383a52246184c2ec874d18ae30d439983b110ca20e4644802d02aa0f543538f7704521882023c15718ae050461a4029809235d4003803d257200cc0ab871b0e6621943b880290e82015402b8723120210c404d804711960f449df8151067a0b2497186e10db60a9c9dc84910d3a4d0c3a98427091d015e0248057005101560ab871b0e6621943f3800725720a6c2f3912325d60e9406583bd004e050c02a80fd0861015602e947514fe2dc2014c0491aea055c38d873310ca1f9c42f87fd0a8a001c01e92b9006601543b2802918a612ec26e812f074a040c3098711081a01849d2889d060900a60ab871b0e66219441c885f0ffa019425d84dd025e0e9408186130e2210340308101005200b47ad8aea80cb309c1c68c5480ab4ae414d85e72246448497583a5077a009c828814300aa017670d8d83267a388a02ac72301e61adc46d404f81360492024c03d00660abc018403d800a060c024803d000a12bc6ba854502ae013c38d8733045e217c3fe8c511c163102027c3c91c5a38046c48a471b9d013606984991ad501260028c83007a001c019804d095e00146178c7501a6012402e8c84809b001401e8adf095e30bc6418c5f18ea034c2978c850092561c0cc898d114a3cec026404998be30bc32e896f18fe0f547eb954b229644b47f3858318d500f601e8041800a060a01ec005190600140038033007a30bc63a8c5f093a14bc10e80410a8a0124393823b014901260028c5f18ea30bc297896f01520f5463f4041800a31d4003809b023a01bc02491610cde0704226817b081a4e8c27c841718d500f60028c2f18ea317c2978c83093a00f4366854500823214ac38199131a229444e804d82ae46ea020c52f0cba25bc63f8fe507aa0f9c7ed403d800a31d46178c5f006612746428723008208ec46d804d02ae00f2020c005190a30bc63a849d000e00cc62f865d12de020c01ec80918d500ce470800f0062001c007803301360f443b2872301d2116c0f285e72242448c12580cb110d00ce0198031001d00ce00792b90a9629244eb89f7226e280405b8a09272627ec24e8867104a07ac5a8400f800a280a003c005001e01540038541029600cc59487310062028c89b81fd01021d843098015011500ce0078763001e001c02a8053029615040478877008200cc0fb954302e63f24031803d040e178ca0783ef00ea1f62019c0330083003c003805500a61c0c04788770a8200140fe804f260e019c2718040809f1cc4038404180aa003c003854102ae00146418b8d00ca30bc63f865d0d2a14e438c8040800f003c3b08b31001e1d8c00340419d26447a003c0c70082003c3b08006806b00b4344809c800f001c06d8b94800f003c02a80c7006a013c541815725fa219441c80d101860024003802d19163244633838d186d030e0ab80b70186001ca2783a08187055c05b8453289e447a027c0c3009d00d601980c700aa055c00780d1016e03545418761172a163401a80db8d2a324201ad3b50742447c01a845281ab150c89b40c7800a060c00740c3823a0f041c540a390a6052c3329259078a032c14c823f0c561d2a045c8a300b102060a587c680e71cc40fe807280eb4a744e581be80e71c0c0a58541290203bc03180270e960e44309407180a61c0c2a080712ad2550c0fb948080e3018c035c891004d001e2f3842f1312001c08281a32586016c13d405591c2003a023d54b07ce01ca01ac5e70c39003e01a800f163900d601a800f185900d6061875f006a011c0458054806b003c023805500ea030c6188719186a2e0434a89f705220a8c0a5806b28be00a427b81570fe2447c42685270a0e48ac89b85192852220483380810242216c0ce93ef095e30940518581022601c424c8f01006a03142e286a30d4a) (q (ReplayFast.packedGroup 6 0x1458c401b8252047400bc00513e500560028c088027063421a400f823a07dc0e1400b823a0e2a004c0bd01560b8a003d32726f500160038017001600144e4811719f90016003800b005e003c3b08cfd000a235c46982ed002601f403c8015001200fc76f8bc9027212e41c391d10815002600a800b005e001c053896b002e41fc002800f11ae476c49f95b3112a1d8467e82ed002602d405980b100fa01e4909831927721c5c2b48009095201b4287803f223d0026017896b002600fc004400f8016045c0058007005e005c83f91db05be33f444d800f002b002c40e8016801f223c2a28a528017005c0078015000e233404780b5016602c400f801b00160074a7280ae802b001c466814b016602c4010801504761d7c9a48132802b00840038015000e001448f95b300f623349b388510026246c2838905121e15d43ba80690b5a242c1d28bf68043001c002891f119a052c058802104764fec9a4887527b100860038015000a247cad980b5014e01dc00e84b500420d1444a891b120a243c47e83470052115401a4029802601f403b81e900d20e9404a4021800e002c00d801f003a48cc0a594e5000e02d405980b1014e00f42a889cc802b007c44094bd18dd003e00a8763000e2334002891f003e00ec00b8015001e001c009807d00ee2a0c05b89051226243c399885f10ca1ff43f38e0b121647542318491074a3fb4492400f800e001448f95b3002646bcaea91ad001e008405b890512260654299843a8043001c002891f2b66003c00980b7120a244c0ca8533013d00560038021119a001c002891f10a6001c002891f2b6601ec9b3865b005200541a2888f016a007c1f4801300f615147ed8f93120a02144894015800e00a4002891f2b66196c05a80b30da2223cad9801300fa01dc03d80790a8a00542028f471e1a226c46281a51ec900a60038005123e57543af8007000a247cad98013002a53940d44021800e23340108007002602d4053807d00ee12d448d89051226243c2ba8141074a0eac04a4021800e007c00280210e4e08ec48f85e50cae4fd2010c007235e004c01095b32baa003c4c78029068a258ca848f4906d202dc88f4029800e263c007801306d202dca84809e8043001c002891e802f43944448006801f26541fe868d13a10026399885f107a00bc0674007a1ca001c3b08046800f003c0038009005200dc0a581dd0c21001e007800900421954928800f004219540148017006e001c00480310bca026c05183bd078a11ec9df8a45038600ac2db8339082100a6007802924b2003c01480090caa4944004800f005200dc0038017006228ec32a85e50136501c1de83c507a211ec9df85450aaa06fc15a817109aa15840664029806e003c00b80090042119c30a802916562c8c3078b1d07aa26cc5938b1d163e125459784af0c923f5a014c9b3008200a2010c00f002e00244d9865e802f005c3af8046802f005c17b800f08ce002401989e10042197a019c007001e005c233863f05ee0024019823f03e6442c1378b27163a2cbc1b48b2d1e92127439a86890092194c1aa4049ab5a00c2019c017001e119c004865e802f003c00b8037001200cc0a58049164e028c2578703163e2c740268d6f00b101260198037001214fc58e8b2f00922c7c349804705223d240ab8069164101260048033006e2c9c5978b1d093a149c0a5800f002e179439392eb008e3ea410d85cd004e1604284859f019618cca6e8b25083218fc44f404780122cc2019c00f002e00dc0048047009200ca026ca471641012639385e525d619941de8027028603cc02c40478a8a002400780170bca486433285e5077e24ea00bc037001e00240408009001e00dc00b8b27163a197c6ba85450c1e011c597849d0eca1c8c02492610cca228480f80d91ec1012615586f1005212ba023c0ad018212d41ab88a1055500b6891845480530ef406583c50059005e00b865f005240d4013844d028622cc020c7230ec900de00489e0806700c4007402d804e050c46d94c1063500a61e38664802f1c3c90c81b2801f00240028b288013003c00489b3002d0026003800f05b2002400b92b90ff2182432d82a50bd217ac3af91530132311487380270de64d742468184802f0014144800f800e003c0168009002e00a43b092b90a82052c0fb851900661842016c009001e005c95c80290a82014c039402991c2003a00bc041001f001c0048157001e4ae40188017005a026c0148053009100b60038009001e00c400b92b902ae00a401b802d05223242016c0070012003c01881572572005c014823d0a0e00dc644920d10be1e6c63d805303ca00b403f8087153631c4610817d1c9500de0038009001e00c495c8157002e00a411e89010a0e00dc63c87350d12011c148814f013d011e95c81571e92447c38c8c76806f001c004800f00624ae40ab8017005208f4480850700a61d9414882a31e923d44141829f0592227488f91470e321274618402d802e4ae401b81e50132154c0354029940228244fb8a05005a14ec5719082802f0a6c023400f80520024007814b000a055c257801720ce0f246418c75185e3104628804d0d260eac034808d0d52263200bc029001e00140ab8009190630bc97d8c410d2601a400b40298012003c00380290012003c0298bbf000a0fe400386cd1906) (ReplayFast.packedGroup 5 0xaa01cc03900af045c02b405fa736005201cc0630e46006418384430cc6004c0308011022e1c8438b83890e66217c3fe880f005204bc828803900be20247fb84930141018e08b803e80c31c846ba405f822e011a02ec1170039016e07981c080b310a4204867e802717e40268117007e001402c801901ae005c073805b0066419c014875f005a127402e88090aee011c01d91af0025017629d871b0e66219c41288650ee21a4424e826080b717e4073853b022e001402c80190aea0b9c1d7805b007600a48ec804724fa2004401882f10ce1ccc37b875f255a00b202dc6510501016608b864d00af1d7c016405588ba119404b805080a7035c015405180fa10fa027c18b03c223dc29488690d010136002872a80931aec4b04047800a300a021c69320ad0026004803080831ae4943403f800a301201ec981006100060008eae807700145fe4037800a006200bc473002d00b60028c0c804f00146684011800a0044002802f195d00960028bff005e2ce2008cb390aea2cfa004d3bf136600448b087fb01e200f403c83d105b60f5c01285130aa6184c1de87a9004e09bc004402587a20ad400887fb00f2458407883d705b600944d9803d0136063c0c48283123a2bdc26585610f524fa40ae9363005e00b42a28005219900964d9801122c21fec07880790e161c2497593bf07a20f5c30982b5077a00940c48037084e169c32f855515262c6201bd3e904ce158a012c9b3277e00443fd807922c203c438492eb0c260ef4013826f07a20f5c3d482db007a00261b6819f015602fc0049085005e4fa401b802d0ba205da008c0251366004401e810d0076005a01ec03d0bce4bacad9844f004d00f61de80ba802300f44d98011013607040e88679004a56cc01e89b30bce4bac51c876501fa10848b980ff0e2a1d2402191f1085213e400b403d804a56cc04d87610baa1b948f5826d03f1009601281ef03ea00fc01e860d0082026c0e08461277e0f440e9837508f6109c3c681e503160862020c9b3004a056c0b481f5013600fc01e8461249604349df860d043209a414581ef07a20dd42418523084e10641e081f728a600146068021180a300c014849d280500fe08d8678807b001401281f713662fa424881f503de079c04d93bf07a20b6c15a82630b1603241d28021180a2ffc283857529be20843fe852b24fa00a487d8c02804b26cc012803b805e11ea012c8e1136610e400b4011813600940118011077a086484380c8805b45843fd80f101360e8c1bc8af7031e00b201bc4b527d100d60028b40806700145ff402b800a301a014c005180100860028bfa803f0f148918512803b))) (q (ReplayFast.packedGroup 4 0x4e3c1b086748097024484381be80432fa447b81930d820082021c2fb16a500865f488f700b2008425a80548063001400c80250ebe000400480270ec22fa400f912100ba004c00189a5079e186486081f1250e00841238674803f10cc4e0865d0c26007c1de81370ea223b40c9845900b500260048027806200e2004c0090002063c3b08013022e007c0154009800200143b080130032045c004802a80430244028824708c21ba406e905e801301e40c588f70062184c02783bd04f20ce427d40038032045c51c802a8003045c3b08013005600843b0875f000a004c00c8011004a179cad980090062110c217838f23b24934891898900960b046088ff90d7e0e9425c8209071235d42a2873310be219c3fe882509ba009c0218567064245a48b28351018a0244230937b092215ac06e85c90002000c1bd80891ee9010e2f3924d085e16042d285c106a2124405c40218042002401c40218ec2004c08b802b0ec2001400c8117007e00cc02385370086045c02390e103020e9400a927d26620082021c537022e007432b8021002a420c42f87fd1c7e49f201cc7610026018a012c761004a045c009802b022e1c7c030805700be217c01c872300221c2401f804300ca1a4c36f8b0d0fe1019608b803a808746e45fe88650ee20df40214063822e) (q (ReplayFast.packedGroup 3 0x50ac00781f7001646b4274870f0f16011443881bd0d0a07fc2eb82790ab9000e015802f0069000601b80010006001e2f387610ebe045c0038011007e00cc01680150a6e191c9cd938510be1ff429b875f022e00b493e85ef20a2011c01d91d90051001e01c811725720072001c117000a014a000c027000a0064004805d00021d7c3b0802517d2000c2f386112572007a001c027001200043af800500321d840018041056e010402485ed17d2010c02580e1096a0d8c2c884648007001400c80010012010c013805d0ec2004c3af8003004a00c4010800d28ee429400380548043012c5f4801f0086008401182fd026e) (ReplayFast.packedGroup 1 0x1400c80030002001c02640038002179c01e40018006000402640038006035c00d80030026035c00c80170a86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39863 : (runProg 6 (evenMask 217) (s39863,get4 s39863 0) p39863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h60 h63 h64 h82 h94 h96 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have good : Claims4 f s39863 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z807 u96 96),(R (R Z4792 u12 12) u26 26),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1830,(R (R Z5318 u26 26) u27 27),Z1830,Z1830⟩,⟨Z2579,Z5755,Z2579,Z2579⟩⟩,⟨⟨Z263,Z3955,Z263,Z263⟩,⟨Z1074,(R Z4925 u100 100),Z1074,Z1074⟩,⟨(R u71 Z2013 71),(R Z5404 u26 26),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6527,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z436,(R (R Z4266 u26 26) u100 100),Z436,Z436⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R Z5035 u63 63),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2213,(R Z5495 u27 27),Z2213,Z2213⟩,⟨(R u57 Z2945 57),Z6980,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z618,(R Z4495 u100 100),Z618,Z618⟩,⟨(R u32 Z1620 32),(R (R Z5196 u26 26) u100 100),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2401,(R Z5669 u100 100),Z2401,Z2401⟩,⟨Z3382,Z7610,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z871,(R (R (R Z4812 u12 12) u27 27) u63 63),Z871,Z871⟩,⟨Z1894,(R Z5337 u26 26),Z1894,Z1894⟩,⟨Z2637,Z5779,Z2637,Z2637⟩⟩,⟨⟨Z296,(R Z4036 u12 12),Z296,Z296⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z4954 u27 27) u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2050,(R Z5427 u27 27),Z2050,Z2050⟩,⟨Z2828,Z6764,Z2828,Z2828⟩⟩,⟨⟨Z481,(R Z4294 u26 26),Z481,Z481⟩,⟨Z1393,(R (R Z5078 u20 20) u26 26),Z1393,Z1393⟩,⟨Z2239,(R Z5528 u100 100),Z2239,Z2239⟩,⟨(R u121 Z3056 121),Z7164,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z652,Z4571,Z652,Z652⟩,⟨(R u65 Z1704 65),(R Z5215 u27 27),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2440,(R Z5688 u100 100),Z2440,Z2440⟩,⟨Z3458,Z7714,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z961,(R Z4861 u12 12),Z961,Z961⟩,⟨Z1923,(R Z5367 u26 26),Z1923,Z1923⟩,⟨Z2667,(R Z5815 u63 63),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z332 71),Z4103,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),Z4976,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),(R Z5457 u27 27),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2866,Z6861,Z2866,Z2866⟩⟩,⟨⟨Z520,(R Z4330 u27 27),Z520,Z520⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5096 u20 20) u27 27),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2275,Z5552,Z2275,Z2275⟩,⟨(R u62 Z3191 62),Z7375,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4684,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1755,(R Z5254 u100 100),Z1755,Z1755⟩,⟨(R Z2475 u64 64),Z5710,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3589,Z7801,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3860,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1038,(R (R Z4897 u12 12) u63 63),Z1038,Z1038⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5385 u26 26),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2718 u100 100) u124 124),Z5854,(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4208 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1232 u96 96),Z5007,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2160 u58 58),(R Z5476 u27 27),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z2904 u64 64),Z6912,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z577,(R Z4376 u100 100),Z577,Z577⟩,⟨Z1594,(R Z5149 u20 20),Z1594,Z1594⟩,⟨Z2339,(R Z5583 u63 63),Z2339,Z2339⟩,⟨(R u128 (R u126 Z3293 126) 128),Z7479,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4752 u12 12) u20 20) u26 26),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1813 u100 100),Z5282,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 Z2521 57),(R Z5731 u63 63),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3649,Z7838,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,(R (R Z4796 u12 12) u26 26),Z811,Z811⟩,⟨Z1834,(R (R Z5322 u26 26) u27 27),Z1834,Z1834⟩,⟨(R Z2585 u58 58),(R Z5760 u63 63),(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨Z270,(R (R Z3988 u12 12) u26 26),Z270,Z270⟩,⟨Z1078,(R (R Z4940 u26 26) u100 100),Z1078,Z1078⟩,⟨(R u71 Z2021 71),(R Z5409 u26 26),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2774 62),Z6647,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4271 u26 26),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1378,Z5042,Z1378,Z1378⟩,⟨Z2220,(R Z5500 u27 27),Z2220,Z2220⟩,⟨(R u121 Z2955 121),Z7014,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z629,(R (R Z4512 u63 63) u100 100),Z629,Z629⟩,⟨(R u1 Z1663 1),(R Z5200 u26 26),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2426 u63 63),(R Z5674 u100 100),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3388,Z7637,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z35,Z3775,Z35,Z35⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4838 u12 12) u100 100),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1900,(R (R Z5354 u26 26) u100 100),Z1900,Z1900⟩,⟨Z2647,Z5793,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z319 71),(R Z4058 u26 26),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z4958 u27 27),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2070,(R (R Z5444 u27 27) u100 100),Z2070,Z2070⟩,⟨(R Z2850 u63 63),Z6813,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z485,(R Z4298 u26 26),Z485,Z485⟩,⟨Z1461,(R (R Z5082 u20 20) u26 26),Z1461,Z1461⟩,⟨Z2243,Z5533,Z2243,Z2243⟩,⟨(R u121 Z3060 121),Z7244,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z663,Z4603,Z663,Z663⟩,⟨Z1720,(R Z5219 u27 27),Z1720,Z1720⟩,⟨Z2446,(R Z5693 u100 100),Z2446,Z2446⟩,⟨Z3498,Z7730,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3824,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1002,(R Z4869 u12 12),Z1002,Z1002⟩,⟨Z1931,(R (R Z5372 u26 26) u63 63),Z1931,Z1931⟩,⟨Z2672,(R Z5822 u63 63),Z2672,Z2672⟩⟩,⟨⟨(R u7 Z337 7),(R Z4120 u63 63),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R Z4994 u100 100),Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R Z5461 u27 27),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2873,Z6869,Z2873,Z2873⟩⟩,⟨⟨Z526,(R Z4342 u27 27),Z526,Z526⟩,⟨(R u62 Z1509 62),(R (R (R Z5101 u20 20) u27 27) u63 63),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2292 u100 100) u124 124),Z5559,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R u128 Z3242 128),(R Z7406 u82 82),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4699,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1759 u100 100),Z5261,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2480 u64 64),(R Z5716 u63 63),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3595,Z7812,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3866,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1050,(R (R Z4905 u20 20) u26 26),Z1050,Z1050⟩,⟨(R u7 Z1984 7),(R Z5390 u26 26),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2735,(R Z5870 u63 63),Z2735,Z2735⟩⟩,⟨⟨(R u1 Z392 1),Z4228,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),Z5013,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2171,(R Z5481 u27 27),Z2171,Z2171⟩,⟨Z2914,Z6926,Z2914,Z2914⟩⟩,⟨⟨Z585,Z4408,Z585,Z585⟩,⟨(R Z1600 u96 96),(R (R Z5164 u20 20) u63 63),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5656 u100 100),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3319,(R Z7508 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u32 Z768 32),(R (R (R Z4767 u12 12) u20 20) u63 63),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1817,Z5295,Z1817,Z1817⟩,⟨(R u121 Z2541 121),Z5735,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3658,Z7849,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R (R Z4802 u12 12) u27 27),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,(R (R Z5328 u26 26) u100 100),Z1838,Z1838⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),(R Z5767 u63 63),(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z288,(R (R Z4002 u12 12) u100 100),Z288,Z288⟩,⟨Z1087,(R Z4944 u26 26),Z1087,Z1087⟩,⟨Z2030,(R (R Z5416 u26 26) u63 63),Z2030,Z2030⟩,⟨(R u62 Z2783 62),Z6691,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z470,(R Z4278 u26 26),Z470,Z470⟩,⟨Z1385,(R (R Z5057 u20 20) u26 26),Z1385,Z1385⟩,⟨Z2224,(R (R Z5507 u27 27) u63 63),Z2224,Z2224⟩,⟨(R u121 Z2962 121),Z7056,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z638,Z4532,Z638,Z638⟩,⟨(R u65 Z1689 65),(R Z5204 u26 26),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2430,(R (R Z5679 u63 63) u100 100),Z2430,Z2430⟩,⟨Z3425,Z7671,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3782,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z941 u20 20) u27 27),(R (R Z4842 u12 12) u100 100),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1908,(R (R Z5358 u26 26) u100 100),Z1908,Z1908⟩,⟨Z2659,Z5799,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z324 71),Z4068,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R Z4962 u27 27),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2078 u100 100),(R (R Z5448 u27 27) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2854,Z6848,Z2854,Z2854⟩⟩,⟨⟨Z489,(R Z4304 u26 26),Z489,Z489⟩,⟨Z1471,(R (R (R Z5087 u20 20) u26 26) u63 63),Z1471,Z1471⟩,⟨(R u60 Z2248 60),(R Z5541 u63 63),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 (R u28 Z3091 28) 60),Z7278,(R u60 (R u28 Z3091 28) 60),(R u60 (R u28 Z3091 28) 60)⟩⟩,⟨⟨Z678,Z4632,Z678,Z678⟩,⟨Z1727,Z5228,Z1727,Z1727⟩,⟨Z2451,(R Z5698 u100 100),Z2451,Z2451⟩,⟨Z3517,Z7774,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3829,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1017 u82 82) u92 92),(R (R Z4875 u12 12) u63 63),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨Z1949,(R Z5376 u26 26),Z1949,Z1949⟩,⟨(R u60 Z2680 60),(R Z5831 u63 63),(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4144 u20 20) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1209,(R Z4998 u100 100),Z1209,Z1209⟩,⟨(R u121 Z2126 121),(R Z5466 u27 27),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2877,Z6878,Z2877,Z2877⟩⟩,⟨⟨Z540,(R Z4349 u27 27),Z540,Z540⟩,⟨(R u62 Z1520 62),(R (R Z5131 u20 20) u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2310,(R Z5571 u63 63),Z2310,Z2310⟩,⟨(R u128 Z3246 128),Z7439,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u71 Z733 71),Z4712,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1764 u100 100),Z5265,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u128 Z2497 128),Z5721,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3615,Z7817,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,(R Z4910 u20 20),Z1056,Z1056⟩,⟨(R u7 Z1992 7),(R Z5394 u26 26),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2743,Z6219,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z418 65),Z4240,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z5018,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2186 u122 122),(R Z5485 u27 27),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u128 Z2924 128),Z6942,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z594,(R Z4473 u100 100),Z594,Z594⟩,⟨(R Z1604 u96 96),(R (R Z5182 u20 20) u63 63),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u62 Z2356 62),(R Z5660 u100 100),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3335,(R Z7520 u82 82),Z3335,Z3335⟩⟩,⟨⟨Z788,(R Z4775 u12 12),Z788,Z788⟩,⟨Z1822,(R Z5302 u63 63),Z1822,Z1822⟩,⟨(R u121 Z2548 121),Z5740,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3754,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R (R Z4807 u12 12) u27 27),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R Z5333 u26 26),Z1871,Z1871⟩,⟨Z2630,Z5771,Z2630,Z2630⟩⟩,⟨⟨Z292,(R Z4022 u12 12),Z292,Z292⟩,⟨Z1102,(R Z4948 u26 26),Z1102,Z1102⟩,⟨Z2044,(R Z5422 u27 27),Z2044,Z2044⟩,⟨(R u62 Z2790 62),Z6723,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z477,(R Z4286 u26 26),Z477,Z477⟩,⟨(R Z1389 u92 92),(R (R (R Z5073 u20 20) u26 26) u27 27),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2235,(R Z5524 u100 100),Z2235,Z2235⟩,⟨(R u60 (R u57 Z3020 57) 60),Z7076,(R u60 (R u57 Z3020 57) 60),(R u60 (R u57 Z3020 57) 60)⟩⟩,⟨⟨Z647,(R Z4552 u63 63),Z647,Z647⟩,⟨(R u65 Z1698 65),(R (R Z5210 u27 27) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2434,(R Z5683 u100 100),Z2434,Z2434⟩,⟨Z3445,Z7701,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z950,(R (R (R Z4848 u12 12) u63 63) u100 100),Z950,Z950⟩,⟨Z1919,(R Z5363 u26 26),Z1919,Z1919⟩,⟨Z2663,(R Z5806 u63 63),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z328 71),Z4084,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),Z4968,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,(R (R (R Z5453 u27 27) u63 63) u100 100),Z2083,Z2083⟩,⟨Z2862,Z6856,Z2862,Z2862⟩⟩,⟨⟨Z493,(R Z4316 u27 27),Z493,Z493⟩,⟨Z1487,(R (R Z5092 u20 20) u27 27),Z1487,Z1487⟩,⟨(R u60 Z2256 60),Z5545,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7301,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z689,Z4656,Z689,Z689⟩,⟨Z1735,(R Z5249 u100 100),Z1735,Z1735⟩,⟨Z2459,(R (R Z5704 u63 63) u100 100),Z2459,Z2459⟩,⟨Z3528,Z7789,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1021 u92 92),(R (R Z4888 u12 12) u63 63),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1957,(R (R Z5381 u26 26) u63 63),Z1957,Z1957⟩,⟨Z2699,(R Z5842 u63 63),Z2699,Z2699⟩⟩,⟨⟨(R u71 Z365 71),(R Z4192 u26 26),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1221,Z5003,Z1221,Z1221⟩,⟨Z2138,(R Z5470 u27 27),Z2138,Z2138⟩,⟨(R Z2899 u64 64),Z6895,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z545,(R Z4358 u27 27),Z545,Z545⟩,⟨(R (R Z1579 u27 27) u63 63),(R (R (R Z5137 u20 20) u63 63) u100 100),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2320,(R Z5576 u63 63),Z2320,Z2320⟩,⟨Z3256,Z7463,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4736 u12 12) u27 27),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1802,Z5273,Z1802,Z1802⟩,⟨Z2507,Z5726,Z2507,Z2507⟩,⟨Z3635,Z7827,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3879,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1067,(R Z4916 u20 20),Z1067,Z1067⟩,⟨(R u7 Z1997 7),(R Z5399 u26 26),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2758,Z6335,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4256 u26 26) u27 27),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z5030,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,(R Z5490 u27 27),Z2196,Z2196⟩,⟨(R u57 Z2940 57),Z6971,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z598 u92 92),(R Z4488 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R (R Z5189 u20 20) u63 63),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u62 Z2364 62),(R Z5665 u100 100),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3357,(R Z7562 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z799,(R (R Z4788 u12 12) u26 26),Z799,Z799⟩,⟨Z1826,(R (R Z5313 u26 26) u27 27),Z1826,Z1826⟩,⟨Z2560,(R Z5749 u63 63),Z2560,Z2560⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z808 u96 96),(R (R Z4793 u12 12) u26 26),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1831,(R (R Z5319 u26 26) u27 27),Z1831,Z1831⟩,⟨(R Z2581 u58 58),Z5756,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨Z267,(R Z3976 u12 12),Z267,Z267⟩,⟨Z1075,Z4926,Z1075,Z1075⟩,⟨(R u71 Z2016 71),(R Z5405 u26 26),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6587,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z440,(R (R Z4267 u26 26) u100 100),Z440,Z440⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5036,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2216,(R Z5496 u27 27),Z2216,Z2216⟩,⟨(R u57 Z2946 57),Z6988,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z621,(R Z4496 u100 100),Z621,Z621⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5197 u26 26),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2402,(R (R Z5671 u63 63) u100 100),Z2402,Z2402⟩,⟨Z3384,Z7623,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,(R (R Z4814 u12 12) u100 100),Z883,Z883⟩,⟨Z1897,(R (R Z5339 u26 26) u63 63),Z1897,Z1897⟩,⟨Z2642,(R Z5782 u63 63),Z2642,Z2642⟩⟩,⟨⟨Z298,(R Z4040 u12 12),Z298,Z298⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R Z4955 u27 27),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨Z2052,(R Z5428 u27 27),Z2052,Z2052⟩,⟨Z2831,Z6782,Z2831,Z2831⟩⟩,⟨⟨Z482,(R Z4295 u26 26),Z482,Z482⟩,⟨Z1447,(R (R Z5079 u20 20) u26 26),Z1447,Z1447⟩,⟨Z2240,(R Z5529 u100 100),Z2240,Z2240⟩,⟨(R u121 Z3057 121),Z7168,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z653,Z4572,Z653,Z653⟩,⟨Z1706,(R Z5216 u27 27),Z1706,Z1706⟩,⟨Z2441,(R Z5689 u100 100),Z2441,Z2441⟩,⟨Z3488,Z7723,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3808,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z964,(R Z4862 u12 12),Z964,Z964⟩,⟨Z1924,(R Z5368 u26 26),Z1924,Z1924⟩,⟨(R u60 Z2668 60),Z5818,(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R u71 Z333 71),Z4104,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),(R Z4991 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),(R Z5458 u27 27),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2868,Z6864,Z2868,Z2868⟩⟩,⟨⟨Z522,(R Z4332 u27 27),Z522,Z522⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5097 u20 20) u27 27),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2281,Z5553,Z2281,Z2281⟩,⟨(R u62 Z3192 62),Z7388,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4692 u63 63),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1756,(R Z5255 u100 100),Z1756,Z1756⟩,⟨(R Z2477 u64 64),Z5712,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3591,Z7806,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z181,Z3861,Z181,Z181⟩,⟨Z1041,(R Z4898 u12 12),Z1041,Z1041⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5386 u26 26),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2719,(R Z5856 u63 63),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z370 71),Z4212,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1233 u96 96),Z5008,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2161 u58 58),(R Z5477 u27 27),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u128 Z2909 128),Z6913,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z579,Z4392,Z579,Z579⟩,⟨Z1595,(R Z5150 u20 20),Z1595,Z1595⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5653 u100 100),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7482,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4753 u12 12) u20 20) u27 27),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1814 u100 100),(R Z5284 u63 63),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2522 57),Z5732,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3652,Z7843,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R (R (R Z4798 u12 12) u26 26) u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1835,(R (R Z5323 u26 26) u27 27),Z1835,Z1835⟩,⟨(R Z2586 u58 58),Z5761,(R Z2586 u58 58),(R Z2586 u58 58)⟩⟩,⟨⟨Z272,(R (R Z3990 u12 12) u27 27),Z272,Z272⟩,⟨Z1079,(R Z4941 u26 26),Z1079,Z1079⟩,⟨(R u71 Z2022 71),(R (R Z5411 u26 26) u63 63),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2777 62),Z6659,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4272 u26 26),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1379,Z5044,Z1379,Z1379⟩,⟨Z2221,(R (R Z5502 u27 27) u63 63),Z2221,Z2221⟩,⟨(R u121 Z2956 121),Z7027,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z631,Z4516,Z631,Z631⟩,⟨(R u1 Z1666 1),(R Z5201 u26 26),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2427 u63 63),(R Z5675 u100 100),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3415,Z7639,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R (R Z4839 u12 12) u100 100),Z917,Z917⟩,⟨Z1902,(R (R Z5355 u26 26) u100 100),Z1902,Z1902⟩,⟨Z2649,(R Z5795 u63 63),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z320 71),(R Z4060 u26 26),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R Z4959 u27 27),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,(R (R Z5445 u27 27) u100 100),Z2071,Z2071⟩,⟨(R Z2851 u63 63),Z6814,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z486,(R Z4299 u26 26),Z486,Z486⟩,⟨Z1464,(R (R Z5083 u20 20) u26 26),Z1464,Z1464⟩,⟨Z2244,Z5534,Z2244,Z2244⟩,⟨(R Z3069 u124 124),Z7266,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨Z675,Z4624,Z675,Z675⟩,⟨Z1723,(R (R Z5221 u27 27) u63 63),Z1723,Z1723⟩,⟨Z2448,(R Z5694 u100 100),Z2448,Z2448⟩,⟨Z3500,Z7769,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,⟨Z1003,(R Z4870 u12 12),Z1003,Z1003⟩,⟨Z1937,(R Z5373 u26 26),Z1937,Z1937⟩,⟨(R u60 Z2674 60),Z5823,(R u60 Z2674 60),(R u60 Z2674 60)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4126 u20 20) u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u32 Z1191 32),(R Z4995 u100 100),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2121 121),(R (R Z5463 u27 27) u63 63),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2874,Z6872,Z2874,Z2874⟩⟩,⟨⟨Z529,(R Z4344 u27 27),Z529,Z529⟩,⟨(R u62 Z1510 62),(R (R Z5114 u20 20) u63 63),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2293 u100 100) u124 124),Z5560,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R u128 Z3243 128),Z7428,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4700,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1760 u100 100),Z5262,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u128 Z2486 128),Z5717,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3596,Z7813,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3868,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1051,(R (R Z4906 u20 20) u27 27),Z1051,Z1051⟩,⟨(R u7 Z1986 7),(R Z5391 u26 26),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2738,Z6015,Z2738,Z2738⟩⟩,⟨⟨(R u1 Z395 1),Z4232,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1256 u26 26) u27 27),Z5014,(R (R Z1256 u26 26) u27 27),(R (R Z1256 u26 26) u27 27)⟩,⟨Z2177,(R Z5482 u27 27),Z2177,Z2177⟩,⟨(R u128 Z2921 128),Z6928,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨Z587,Z4412,Z587,Z587⟩,⟨(R Z1601 u96 96),(R Z5178 u20 20),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2347 u125 125),(R Z5657 u100 100),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3321,(R Z7510 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u32 Z774 32),(R (R Z4768 u12 12) u26 26),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1819,(R Z5297 u63 63),Z1819,Z1819⟩,⟨(R u121 Z2542 121),(R Z5737 u63 63),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,Z7851,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z830 1),(R (R Z4803 u12 12) u27 27),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1839,(R Z5329 u26 26),Z1839,Z1839⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),Z5768,(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z289,(R (R Z4004 u12 12) u100 100),Z289,Z289⟩,⟨Z1088,(R Z4945 u26 26),Z1088,Z1088⟩,⟨Z2038,(R (R Z5419 u27 27) u100 100),Z2038,Z2038⟩,⟨(R u62 Z2786 62),Z6695,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z472,(R Z4280 u26 26),Z472,Z472⟩,⟨Z1386,(R (R Z5058 u20 20) u27 27),Z1386,Z1386⟩,⟨Z2228,(R Z5521 u100 100),Z2228,Z2228⟩,⟨(R u121 Z2963 121),Z7062,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z641,Z4535,Z641,Z641⟩,⟨(R u65 Z1692 65),(R Z5205 u26 26),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2431,(R Z5680 u100 100),Z2431,Z2431⟩,⟨Z3427,Z7683,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3783,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z945,(R (R Z4843 u12 12) u100 100),Z945,Z945⟩,⟨Z1909,(R (R Z5359 u26 26) u100 100),Z1909,Z1909⟩,⟨Z2660,(R Z5801 u63 63),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z325 71),(R Z4076 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R Z4963 u27 27),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u100 100),(R (R Z5449 u27 27) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2855,Z6849,Z2855,Z2855⟩⟩,⟨⟨Z490,(R (R Z4310 u26 26) u63 63),Z490,Z490⟩,⟨Z1472,(R (R Z5088 u20 20) u27 27),Z1472,Z1472⟩,⟨(R u60 Z2250 60),Z5542,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 (R Z3092 u58 58) 60) u64 64),Z7288,(R (R u60 (R Z3092 u58 58) 60) u64 64),(R (R u60 (R Z3092 u58 58) 60) u64 64)⟩⟩,⟨⟨Z679,Z4636,Z679,Z679⟩,⟨Z1729,Z5229,Z1729,Z1729⟩,⟨Z2452,(R Z5699 u100 100),Z2452,Z2452⟩,⟨Z3524,Z7777,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1018 u82 82) u92 92),(R (R Z4882 u12 12) u63 63),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨Z1950,(R Z5377 u26 26),Z1950,Z1950⟩,⟨(R u60 Z2683 60),(R Z5834 u63 63),(R u60 Z2683 60),(R u60 Z2683 60)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4156 u20 20),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1212,(R Z4999 u100 100),Z1212,Z1212⟩,⟨(R u121 Z2128 121),(R Z5467 u27 27),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2878,Z6879,Z2878,Z2878⟩⟩,⟨⟨Z541,(R Z4350 u27 27),Z541,Z541⟩,⟨Z1553,(R (R Z5132 u20 20) u100 100),Z1553,Z1553⟩,⟨Z2316,Z5572,Z2316,Z2316⟩,⟨(R u128 Z3247 128),Z7440,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4720 u63 63),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1765,(R Z5267 u63 63),Z1765,Z1765⟩,⟨(R u128 Z2499 128),Z5722,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3619,Z7821,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3876,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,(R Z4911 u20 20),Z1058,Z1058⟩,⟨(R u7 Z1993 7),(R (R Z5396 u26 26) u63 63),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2744,Z6271,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z421 65),Z4244,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R Z5020 u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5487 u27 27) u63 63),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R Z2927 u118 118),(R Z6955 u82 82),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4475 u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u32 (R u28 Z1607 28) 32),(R Z5184 u20 20),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R u62 Z2358 62),(R (R Z5662 u63 63) u100 100),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3337,(R Z7534 u82 82),Z3337,Z3337⟩⟩,⟨⟨Z791,(R (R (R Z4784 u12 12) u26 26) u27 27),Z791,Z791⟩,⟨Z1823,(R Z5306 u63 63),Z1823,Z1823⟩,⟨(R u121 Z2550 121),Z5744,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R (R Z4808 u12 12) u27 27),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1873,(R Z5334 u26 26),Z1873,Z1873⟩,⟨Z2632,(R Z5773 u63 63),Z2632,Z2632⟩⟩,⟨⟨Z293,(R Z4024 u12 12),Z293,Z293⟩,⟨Z1105,(R Z4949 u26 26),Z1105,Z1105⟩,⟨Z2046,(R Z5423 u27 27),Z2046,Z2046⟩,⟨(R u62 Z2792 62),Z6725,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z478,(R Z4288 u26 26),Z478,Z478⟩,⟨(R Z1390 u92 92),(R (R Z5074 u20 20) u26 26),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2236,(R Z5525 u100 100),Z2236,Z2236⟩,⟨(R u60 (R u57 Z3021 57) 60),Z7077,(R u60 (R u57 Z3021 57) 60),(R u60 (R u57 Z3021 57) 60)⟩⟩,⟨⟨Z649,Z4556,Z649,Z649⟩,⟨(R u65 Z1700 65),(R Z5211 u27 27),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2437,(R Z5684 u100 100),Z2437,Z2437⟩,⟨Z3452,Z7707,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z952,(R Z4849 u12 12),Z952,Z952⟩,⟨Z1920,(R Z5364 u26 26),Z1920,Z1920⟩,⟨Z2664,(R Z5810 u63 63),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z329 71),Z4092,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),Z4969,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),(R Z5454 u27 27),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2863,Z6857,Z2863,Z2863⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z4322 u27 27) u100 100),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1490,(R (R Z5093 u20 20) u27 27),Z1490,Z1490⟩,⟨(R u60 Z2259 60),Z5547,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u62 Z3181 62),Z7303,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z699 u94 94),Z4675,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1743,(R Z5250 u100 100),Z1743,Z1743⟩,⟨Z2461,(R (R Z5706 u63 63) u100 100),Z2461,Z2461⟩,⟨Z3531,Z7794,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1022 u82 82) u92 92),(R Z4890 u12 12),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨Z1963,(R Z5382 u26 26),Z1963,Z1963⟩,⟨Z2705,(R Z5846 u63 63),Z2705,Z2705⟩⟩,⟨⟨(R u71 Z366 71),(R Z4194 u27 27),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1224,Z5004,Z1224,Z1224⟩,⟨Z2151,(R (R Z5472 u27 27) u63 63),Z2151,Z2151⟩,⟨(R Z2900 u64 64),Z6897,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z573,(R Z4360 u27 27),Z573,Z573⟩,⟨Z1590,(R Z5141 u20 20),Z1590,Z1590⟩,⟨Z2332,Z5578,Z2332,Z2332⟩,⟨Z3257,Z7464,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4739 u12 12) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1803,Z5274,Z1803,Z1803⟩,⟨(R u57 Z2509 57),Z5727,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3639,Z7828,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,(R Z4921 u26 26),Z1070,Z1070⟩,⟨(R u71 Z2007 71),(R Z5400 u26 26),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2761,Z6343,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z428 65),(R Z4258 u26 26),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5031,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,(R Z5491 u27 27),Z2207,Z2207⟩,⟨(R u57 Z2941 57),Z6973,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z599,(R Z4489 u100 100),Z599,Z599⟩,⟨(R u32 Z1614 32),(R (R Z5191 u20 20) u63 63),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u62 Z2365 62),(R Z5666 u100 100),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3373,Z7584,Z3373,Z3373⟩⟩,⟨⟨Z802,(R (R Z4789 u12 12) u26 26),Z802,Z802⟩,⟨Z1827,(R (R (R Z5315 u26 26) u27 27) u100 100),Z1827,Z1827⟩,⟨Z2567,(R Z5751 u63 63),Z2567,Z2567⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z809 u96 96),(R (R Z4794 u12 12) u26 26),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1832,(R (R Z5320 u26 26) u27 27),Z1832,Z1832⟩,⟨(R Z2582 u58 58),Z5757,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨Z268,(R Z3984 u12 12),Z268,Z268⟩,⟨Z1076,(R (R Z4937 u26 26) u27 27),Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R (R Z5407 u26 26) u63 63),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6615,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z447,(R (R Z4268 u26 26) u100 100),Z447,Z447⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z5039,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2217,(R (R Z5498 u27 27) u63 63),Z2217,Z2217⟩,⟨(R u57 Z2947 57),Z6990,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z626,(R Z4500 u100 100),Z626,Z626⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5198 u26 26),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2405,(R Z5672 u100 100),Z2405,Z2405⟩,⟨Z3385,Z7628,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4817 u12 12),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1898,(R (R Z5352 u26 26) u100 100),Z1898,Z1898⟩,⟨Z2643,(R Z5785 u63 63),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4046 u12 12) u63 63),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R Z4956 u27 27),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨Z2058,(R (R Z5430 u27 27) u63 63),Z2058,Z2058⟩,⟨Z2832,(R Z6798 u82 82),Z2832,Z2832⟩⟩,⟨⟨Z483,(R Z4296 u26 26),Z483,Z483⟩,⟨Z1450,(R (R Z5080 u20 20) u26 26),Z1450,Z1450⟩,⟨Z2241,(R (R Z5531 u63 63) u100 100),Z2241,Z2241⟩,⟨(R u121 Z3058 121),Z7225,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z654,Z4594,Z654,Z654⟩,⟨Z1712,(R Z5217 u27 27),Z1712,Z1712⟩,⟨Z2443,(R Z5690 u100 100),Z2443,Z2443⟩,⟨Z3489,Z7726,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z966,(R Z4864 u12 12),Z966,Z966⟩,⟨Z1925,(R Z5369 u26 26),Z1925,Z1925⟩,⟨Z2669,Z5819,Z2669,Z2669⟩⟩,⟨⟨Z334,Z4108,Z334,Z334⟩,⟨(R u71 Z1174 71),(R Z4992 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),(R Z5459 u27 27),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2869,Z6865,Z2869,Z2869⟩⟩,⟨⟨Z523,(R Z4334 u27 27),Z523,Z523⟩,⟨(R Z1499 u125 125),(R (R Z5098 u20 20) u27 27),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2289 u100 100) u124 124),Z5556,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u62 Z3193 62),Z7390,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z710 7),Z4695,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1757,Z5258,Z1757,Z1757⟩,⟨(R Z2478 u64 64),Z5713,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3593,Z7808,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z184,Z3862,Z184,Z184⟩,⟨Z1044,(R (R Z4900 u12 12) u63 63),Z1044,Z1044⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5387 u26 26),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2725,Z5857,Z2725,Z2725⟩⟩,⟨⟨Z386,Z4216,Z386,Z386⟩,⟨Z1235,Z5009,Z1235,Z1235⟩,⟨(R Z2162 u58 58),(R Z5478 u27 27),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z2911,Z6917,Z2911,Z2911⟩⟩,⟨⟨Z581,Z4400,Z581,Z581⟩,⟨Z1597,(R (R Z5156 u20 20) u63 63),Z1597,Z1597⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5654 u100 100),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R u128 (R (R Z3315 u96 96) u124 124) 128),Z7484,(R u128 (R (R Z3315 u96 96) u124 124) 128),(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩⟩,⟨⟨Z754,(R (R (R Z4756 u12 12) u20 20) u100 100),Z754,Z754⟩,⟨(R Z1815 u100 100),Z5285,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2535 121),Z5733,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3653,Z7844,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R (R Z4799 u12 12) u27 27),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1836,(R (R Z5324 u26 26) u27 27),Z1836,Z1836⟩,⟨Z2589,Z5762,Z2589,Z2589⟩⟩,⟨⟨Z286,(R (R Z3992 u12 12) u27 27),Z286,Z286⟩,⟨Z1081,(R Z4942 u26 26),Z1081,Z1081⟩,⟨(R u71 Z2023 71),(R Z5412 u26 26),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2780 62),Z6675,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z467,(R Z4274 u26 26),Z467,Z467⟩,⟨Z1381,Z5048,Z1381,Z1381⟩,⟨Z2222,(R Z5503 u27 27),Z2222,Z2222⟩,⟨(R u121 Z2957 121),Z7032,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z632,Z4524,Z632,Z632⟩,⟨(R u1 Z1669 1),(R Z5202 u26 26),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2428,(R Z5676 u100 100),Z2428,Z2428⟩,⟨Z3417,Z7641,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z4840 u12 12) u100 100),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1903,(R (R Z5356 u26 26) u100 100),Z1903,Z1903⟩,⟨Z2655,Z5796,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z321 71),(R Z4062 u27 27),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R Z4960 u27 27),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2072,(R (R Z5446 u27 27) u100 100),Z2072,Z2072⟩,⟨Z2852,Z6827,Z2852,Z2852⟩⟩,⟨⟨Z487,(R Z4300 u26 26),Z487,Z487⟩,⟨Z1469,(R (R Z5084 u20 20) u26 26),Z1469,Z1469⟩,⟨(R u60 Z2245 60),Z5535,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3079 60),Z7267,(R u60 Z3079 60),(R u60 Z3079 60)⟩⟩,⟨⟨Z676,Z4628,Z676,Z676⟩,⟨Z1724,Z5224,Z1724,Z1724⟩,⟨Z2449,(R Z5695 u100 100),Z2449,Z2449⟩,⟨Z3503,Z7771,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3827,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1006,(R Z4871 u12 12),Z1006,Z1006⟩,⟨Z1945,(R Z5374 u26 26),Z1945,Z1945⟩,⟨(R u60 Z2677 60),Z5825,(R u60 Z2677 60),(R u60 Z2677 60)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4128 u20 20) u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u32 Z1197 32),(R Z4996 u100 100),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2123 121),(R Z5464 u27 27),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2875,Z6874,Z2875,Z2875⟩⟩,⟨⟨Z535,(R Z4346 u27 27),Z535,Z535⟩,⟨(R u62 (R u32 Z1515 32) 62),(R (R Z5128 u20 20) u100 100),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R (R Z2294 u100 100) u124 124),Z5562,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R u128 Z3244 128),Z7436,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4707 u63 63),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1761 u100 100),Z5263,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2487,Z5718,Z2487,Z2487⟩,⟨Z3610,Z7814,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z194,Z3873,Z194,Z194⟩,⟨Z1053,(R Z4907 u20 20),Z1053,Z1053⟩,⟨(R u7 Z1987 7),(R Z5392 u26 26),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2740,Z6087,Z2740,Z2740⟩⟩,⟨⟨(R u1 Z398 1),Z4235,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),Z5015,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5483 u27 27),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u128 Z2922 128),Z6934,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨Z590,(R Z4420 u63 63),Z590,Z590⟩,⟨(R Z1602 u96 96),(R Z5179 u20 20),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u62 Z2351 62),(R Z5658 u100 100),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3323,(R Z7517 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4769 u12 12) u27 27),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1820,Z5299,Z1820,Z1820⟩,⟨(R u121 Z2544 121),Z5738,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R Z4804 u12 12) u27 27),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1842,(R Z5330 u26 26),Z1842,Z1842⟩,⟨(R (R (R Z2612 u82 82) u118 118) u122 122),Z5769,(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R (R Z2612 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z290,(R Z4008 u12 12),Z290,Z290⟩,⟨Z1098,(R Z4946 u26 26),Z1098,Z1098⟩,⟨Z2041,(R Z5420 u27 27),Z2041,Z2041⟩,⟨(R u62 Z2787 62),Z6699,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z473,(R Z4282 u26 26),Z473,Z473⟩,⟨Z1387,(R Z5070 u20 20),Z1387,Z1387⟩,⟨Z2230,(R Z5522 u100 100),Z2230,Z2230⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7064,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z644,Z4540,Z644,Z644⟩,⟨(R u65 Z1694 65),(R (R Z5207 u26 26) u63 63),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2432,(R Z5681 u100 100),Z2432,Z2432⟩,⟨Z3428,Z7686,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3784,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z947,(R (R Z4845 u12 12) u100 100),Z947,Z947⟩,⟨Z1911,(R (R Z5360 u26 26) u100 100),Z1911,Z1911⟩,⟨Z2661,Z5803,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z326 71),Z4080,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R (R Z4965 u27 27) u63 63),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2081 u100 100),(R (R Z5450 u27 27) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2856,Z6851,Z2856,Z2856⟩⟩,⟨⟨Z491,(R (R Z4312 u26 26) u63 63),Z491,Z491⟩,⟨Z1484,(R (R (R Z5090 u20 20) u27 27) u100 100),Z1484,Z1484⟩,⟨Z2253,Z5543,Z2253,Z2253⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7295,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z680,Z4640,Z680,Z680⟩,⟨Z1731,Z5232,Z1731,Z1731⟩,⟨Z2453,(R (R Z5701 u63 63) u100 100),Z2453,Z2453⟩,⟨Z3525,Z7778,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3831,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1019 u82 82),(R Z4883 u12 12),(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨Z1951,(R Z5378 u26 26),Z1951,Z1951⟩,⟨Z2693,(R Z5836 u63 63),Z2693,Z2693⟩⟩,⟨⟨(R u71 Z363 71),(R Z4160 u20 20),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1215,(R (R Z5001 u63 63) u100 100),Z1215,Z1215⟩,⟨Z2131,(R Z5468 u27 27),Z2131,Z2131⟩,⟨Z2884,Z6883,Z2884,Z2884⟩⟩,⟨⟨Z543,(R Z4351 u27 27),Z543,Z543⟩,⟨(R u32 Z1555 32),(R (R Z5134 u20 20) u100 100),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2318,Z5573,Z2318,Z2318⟩,⟨Z3254,Z7456,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z739 71),(R Z4734 u12 12),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1773,Z5269,Z1773,Z1773⟩,⟨(R u128 Z2500 128),(R Z5724 u63 63),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3620,Z7823,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3877,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1060,(R Z4913 u20 20),Z1060,Z1060⟩,⟨(R u7 Z1995 7),(R Z5397 u26 26),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2745,Z6279,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z422 65),(R Z4252 u63 63),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),Z5023,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5488 u27 27),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z2938 57),(R Z6957 u82 82),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4476 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u32 Z1608 32),(R (R Z5186 u20 20) u63 63),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u62 Z2360 62),(R Z5663 u100 100),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3351,(R Z7535 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z795,(R (R Z4785 u12 12) u26 26),Z795,Z795⟩,⟨Z1824,Z5307,Z1824,Z1824⟩,⟨(R u121 Z2551 121),(R Z5746 u63 63),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3757,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R (R Z4809 u12 12) u27 27),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1874,(R Z5335 u26 26),Z1874,Z1874⟩,⟨Z2634,Z5776,Z2634,Z2634⟩⟩,⟨⟨Z294,(R Z4028 u12 12),Z294,Z294⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z4951 u26 26) u63 63),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2047,(R Z5424 u27 27),Z2047,Z2047⟩,⟨Z2825,Z6726,Z2825,Z2825⟩⟩,⟨⟨Z479,(R Z4290 u26 26),Z479,Z479⟩,⟨(R Z1391 u92 92),(R (R (R Z5076 u20 20) u26 26) u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2237,(R Z5526 u100 100),Z2237,Z2237⟩,⟨(R u57 Z3032 57),Z7078,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z650,Z4560,Z650,Z650⟩,⟨(R u65 Z1701 65),(R Z5212 u27 27),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2438,(R (R Z5686 u63 63) u100 100),Z2438,Z2438⟩,⟨Z3454,Z7708,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3803,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z954,(R Z4850 u12 12),Z954,Z954⟩,⟨Z1921,(R Z5365 u26 26),Z1921,Z1921⟩,⟨Z2665,Z5811,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z330 71),Z4096,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),Z4973,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R Z5455 u27 27),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2864,Z6858,Z2864,Z2864⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4324 u27 27) u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5094 u20 20) u27 27),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2269,Z5548,Z2269,Z2269⟩,⟨(R u62 Z3182 62),Z7304,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4676,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1744,(R Z5252 u100 100),Z1744,Z1744⟩,⟨Z2463,Z5708,Z2463,Z2463⟩,⟨Z3534,Z7798,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨Z1023,(R Z4891 u12 12),Z1023,Z1023⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5383 u26 26),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2713 u100 100) u124 124),Z5847,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4196 u27 27),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1227,Z5005,Z1227,Z1227⟩,⟨(R Z2157 u58 58),(R Z5474 u27 27),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z2902 u64 64),Z6909,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z574,(R (R Z4366 u27 27) u63 63),Z574,Z574⟩,⟨Z1591,(R Z5142 u20 20),Z1591,Z1591⟩,⟨Z2334,(R Z5580 u63 63),Z2334,Z2334⟩,⟨(R Z3263 u125 125),Z7465,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4742 u12 12),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1805,(R Z5276 u63 63),Z1805,Z1805⟩,⟨(R u57 Z2512 57),Z5728,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,Z7832,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3911 u26 26),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1072,(R Z4922 u27 27),Z1072,Z1072⟩,⟨(R u71 Z2010 71),(R (R Z5402 u26 26) u63 63),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2764,Z6435,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z430 65),(R Z4260 u26 26),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5032,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,(R (R Z5493 u27 27) u63 63),Z2210,Z2210⟩,⟨(R u57 Z2942 57),Z6976,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z609,(R Z4491 u100 100),Z609,Z609⟩,⟨(R u32 (R u28 Z1617 28) 32),(R (R Z5193 u26 26) u27 27),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R u62 Z2367 62),(R Z5667 u100 100),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3375,Z7607,Z3375,Z3375⟩⟩,⟨⟨(R Z805 u96 96),(R (R Z4790 u12 12) u26 26),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1828,(R (R Z5316 u26 26) u27 27),Z1828,Z1828⟩,⟨Z2570,Z5753,Z2570,Z2570⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z810 u96 96),(R (R Z4795 u12 12) u26 26),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1833,(R (R Z5321 u26 26) u27 27),Z1833,Z1833⟩,⟨(R Z2584 u58 58),Z5758,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z269,(R (R Z3986 u12 12) u26 26),Z269,Z269⟩,⟨Z1077,(R Z4938 u26 26),Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R Z5408 u26 26),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2771 u125 125),Z6639,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z458,(R Z4269 u26 26),Z458,Z458⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R Z5041 u63 63),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2219,(R Z5499 u27 27),Z2219,Z2219⟩,⟨(R (R u57 Z2948 57) u58 58),Z7012,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z628,(R Z4504 u100 100),Z628,Z628⟩,⟨Z1659,(R Z5199 u26 26),Z1659,Z1659⟩,⟨Z2408,(R Z5673 u100 100),Z2408,Z2408⟩,⟨Z3386,Z7634,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z887 u20 20),(R Z4822 u12 12),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1899,(R (R Z5353 u26 26) u100 100),Z1899,Z1899⟩,⟨Z2645,(R Z5787 u63 63),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z318 71),Z4056,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z4957 u27 27),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2059,(R (R Z5443 u27 27) u100 100),Z2059,Z2059⟩,⟨Z2838,Z6810,Z2838,Z2838⟩⟩,⟨⟨Z484,(R Z4297 u26 26),Z484,Z484⟩,⟨Z1455,(R (R Z5081 u20 20) u26 26),Z1455,Z1455⟩,⟨Z2242,Z5532,Z2242,Z2242⟩,⟨(R u121 Z3059 121),Z7227,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z657,Z4596,Z657,Z657⟩,⟨Z1718,(R Z5218 u27 27),Z1718,Z1718⟩,⟨Z2444,(R (R Z5692 u63 63) u100 100),Z2444,Z2444⟩,⟨Z3491,Z7728,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,(R (R Z4867 u12 12) u63 63),Z969,Z969⟩,⟨Z1928,(R Z5370 u26 26),Z1928,Z1928⟩,⟨(R u60 Z2671 60),Z5820,(R u60 Z2671 60),(R u60 Z2671 60)⟩⟩,⟨⟨(R u7 Z335 7),Z4112,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R Z4993 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),(R Z5460 u27 27),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2872,Z6867,Z2872,Z2872⟩⟩,⟨⟨Z525,(R Z4340 u27 27),Z525,Z525⟩,⟨(R u62 (R u32 Z1504 32) 62),(R (R Z5099 u20 20) u27 27),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R Z2291 u124 124),(R Z5558 u63 63),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R u62 (R Z3194 u58 58) 62) u64 64),Z7393,(R (R u62 (R Z3194 u58 58) 62) u64 64),(R (R u62 (R Z3194 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4696,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,Z5259,Z1758,Z1758⟩,⟨(R Z2479 u64 64),Z5714,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3594,Z7810,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3863,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1046,(R Z4904 u20 20),Z1046,Z1046⟩,⟨Z1977,(R (R Z5389 u26 26) u63 63),Z1977,Z1977⟩,⟨Z2731,(R Z5867 u63 63),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z389 1),Z4224,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),(R Z5011 u63 63),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2164,(R (R Z5480 u27 27) u63 63),Z2164,Z2164⟩,⟨(R u128 Z2913 128),Z6920,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z583,Z4403,Z583,Z583⟩,⟨Z1598,(R Z5158 u20 20),Z1598,Z1598⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5655 u100 100),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3317,Z7486,Z3317,Z3317⟩⟩,⟨⟨Z758,(R (R Z4762 u12 12) u20 20),Z758,Z758⟩,⟨(R Z1816 u100 100),Z5294,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 Z2538 121),Z5734,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3656,Z7846,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z819 1),(R (R (R Z4801 u12 12) u27 27) u100 100),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1837,(R (R (R Z5326 u26 26) u27 27) u63 63),Z1837,Z1837⟩,⟨(R (R Z2607 u118 118) u122 122),Z5765,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨Z287,(R Z3996 u12 12),Z287,Z287⟩,⟨Z1082,(R Z4943 u26 26),Z1082,Z1082⟩,⟨Z2024,(R (R Z5414 u26 26) u63 63),Z2024,Z2024⟩,⟨(R u62 Z2781 62),Z6683,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z469,(R Z4276 u26 26),Z469,Z469⟩,⟨Z1384,(R Z5050 u63 63),Z1384,Z1384⟩,⟨Z2223,(R (R Z5505 u27 27) u63 63),Z2223,Z2223⟩,⟨(R u121 Z2961 121),Z7053,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z635,Z4528,Z635,Z635⟩,⟨(R u1 Z1672 1),(R Z5203 u26 26),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2429,(R Z5677 u100 100),Z2429,Z2429⟩,⟨Z3422,Z7665,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R (R Z4841 u12 12) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1905,(R (R Z5357 u26 26) u100 100),Z1905,Z1905⟩,⟨Z2658,Z5798,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z322 71),(R Z4064 u27 27),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R Z4961 u27 27),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u100 100),(R (R Z5447 u27 27) u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2853,Z6835,Z2853,Z2853⟩⟩,⟨⟨Z488,(R Z4302 u26 26),Z488,Z488⟩,⟨Z1470,(R (R Z5085 u20 20) u26 26),Z1470,Z1470⟩,⟨Z2247,Z5539,Z2247,Z2247⟩,⟨(R u60 (R u28 Z3081 28) 60),Z7270,(R u60 (R u28 Z3081 28) 60),(R u60 (R u28 Z3081 28) 60)⟩⟩,⟨⟨Z677,Z4631,Z677,Z677⟩,⟨Z1726,Z5225,Z1726,Z1726⟩,⟨Z2450,(R (R Z5697 u63 63) u100 100),Z2450,Z2450⟩,⟨Z3505,Z7772,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3828,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1015,(R Z4873 u12 12),Z1015,Z1015⟩,⟨Z1948,(R Z5375 u26 26),Z1948,Z1948⟩,⟨Z2678,(R Z5827 u63 63),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4130 u20 20) u27 27),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u32 Z1202 32),(R Z4997 u100 100),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2125 121),(R Z5465 u27 27),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2876,Z6876,Z2876,Z2876⟩⟩,⟨⟨Z538,(R Z4348 u27 27),Z538,Z538⟩,⟨(R u62 (R u32 Z1516 32) 62),(R (R Z5129 u20 20) u100 100),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2295,(R Z5565 u63 63),Z2295,Z2295⟩,⟨(R u128 Z3245 128),Z7437,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4708 u63 63),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1762 u100 100),Z5264,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u128 Z2490 128),Z5719,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3613,Z7815,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3874,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,(R (R Z4909 u20 20) u100 100),Z1054,Z1054⟩,⟨(R u7 Z1990 7),(R Z5393 u26 26),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2741,Z6155,Z2741,Z2741⟩⟩,⟨⟨(R u65 Z415 65),Z4236,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),Z5017,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5484 u27 27),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z2923,Z6940,Z2923,Z2923⟩⟩,⟨⟨(R Z593 u92 92),(R Z4472 u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1603 u96 96),(R Z5180 u20 20),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u62 Z2354 62),(R Z5659 u100 100),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3325,(R Z7518 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z785,(R (R Z4772 u12 12) u100 100),Z785,Z785⟩,⟨Z1821,Z5300,Z1821,Z1821⟩,⟨(R u121 Z2547 121),Z5739,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R (R Z4806 u12 12) u27 27),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1844,(R Z5332 u26 26),Z1844,Z1844⟩,⟨Z2613,Z5770,Z2613,Z2613⟩⟩,⟨⟨Z291,(R Z4020 u12 12),Z291,Z291⟩,⟨Z1100,(R Z4947 u26 26),Z1100,Z1100⟩,⟨Z2042,(R Z5421 u27 27),Z2042,Z2042⟩,⟨(R u62 Z2789 62),Z6703,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z476,(R Z4284 u26 26),Z476,Z476⟩,⟨(R Z1388 u92 92),(R (R Z5072 u20 20) u63 63),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2233,(R Z5523 u100 100),Z2233,Z2233⟩,⟨Z3018,Z7070,Z3018,Z3018⟩⟩,⟨⟨Z646,Z4544,Z646,Z646⟩,⟨(R u65 Z1695 65),(R Z5208 u27 27),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2433,(R Z5682 u100 100),Z2433,Z2433⟩,⟨Z3430,Z7700,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z948,(R (R Z4846 u12 12) u100 100),Z948,Z948⟩,⟨Z1914,(R (R (R Z5362 u26 26) u63 63) u100 100),Z1914,Z1914⟩,⟨Z2662,Z5804,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z327 71),Z4082,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R Z4967 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2082 u100 100),(R (R Z5451 u27 27) u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2858,Z6852,Z2858,Z2858⟩⟩,⟨⟨Z492,(R Z4314 u27 27),Z492,Z492⟩,⟨Z1485,(R (R Z5091 u20 20) u27 27),Z1485,Z1485⟩,⟨(R u60 Z2254 60),Z5544,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7298,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z683,Z4655,Z683,Z683⟩,⟨Z1732,(R Z5247 u100 100),Z1732,Z1732⟩,⟨Z2454,(R Z5702 u100 100),Z2454,Z2454⟩,⟨Z3527,Z7787,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z4886 u12 12),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z1954,(R Z5379 u26 26),Z1954,Z1954⟩,⟨Z2696,Z5840,Z2696,Z2696⟩⟩,⟨⟨(R u71 Z364 71),(R Z4168 u20 20),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1220,Z5002,Z1220,Z1220⟩,⟨Z2136,(R Z5469 u27 27),Z2136,Z2136⟩,⟨Z2888,Z6889,Z2888,Z2888⟩⟩,⟨⟨Z544,(R Z4356 u27 27),Z544,Z544⟩,⟨(R u32 Z1556 32),(R (R Z5135 u20 20) u100 100),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2319,Z5574,Z2319,Z2319⟩,⟨Z3255,Z7457,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4735 u12 12) u26 26),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1788,Z5270,Z1788,Z1788⟩,⟨(R Z2502 u110 110),Z5725,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3632,Z7825,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3878,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1064,(R Z4914 u20 20),Z1064,Z1064⟩,⟨(R u7 Z1996 7),(R Z5398 u26 26),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2757,Z6331,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4254 u26 26) u27 27),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z5029,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R Z5489 u27 27),Z2189,Z2189⟩,⟨(R u57 Z2939 57),Z6967,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4484 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5187 u20 20),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u62 Z2362 62),(R Z5664 u100 100),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3353,(R Z7548 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z797,(R (R (R Z4787 u12 12) u26 26) u100 100),Z797,Z797⟩,⟨Z1825,(R Z5309 u63 63),Z1825,Z1825⟩,⟨Z2556,Z5747,Z2556,Z2556⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z859 u82 82),(R (R Z4810 u12 12) u27 27),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1879,(R Z5336 u26 26),Z1879,Z1879⟩,⟨Z2635,(R Z5778 u63 63),Z2635,Z2635⟩⟩,⟨⟨Z295,(R Z4031 u12 12),Z295,Z295⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R Z4952 u27 27),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨Z2048,(R Z5425 u27 27),Z2048,Z2048⟩,⟨Z2826,Z6727,Z2826,Z2826⟩⟩,⟨⟨Z480,(R Z4292 u26 26),Z480,Z480⟩,⟨(R Z1392 u92 92),(R (R Z5077 u20 20) u26 26),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2238,(R Z5527 u100 100),Z2238,Z2238⟩,⟨(R u121 Z3055 121),Z7163,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z651,Z4564,Z651,Z651⟩,⟨(R u65 Z1703 65),(R Z5213 u27 27),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2439,(R Z5687 u100 100),Z2439,Z2439⟩,⟨Z3456,Z7710,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3805,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,(R Z4859 u12 12),Z958,Z958⟩,⟨Z1922,(R Z5366 u26 26),Z1922,Z1922⟩,⟨Z2666,(R Z5813 u63 63),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z331 71),Z4100,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),Z4975,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2093 57),(R Z5456 u27 27),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2865,Z6859,Z2865,Z2865⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4328 u27 27),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5095 u20 20) u27 27),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2272,(R Z5550 u63 63),Z2272,Z2272⟩,⟨(R u62 Z3183 62),Z7332,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4680,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1746,(R Z5253 u100 100),Z1746,Z1746⟩,⟨Z2472,Z5709,Z2472,Z2472⟩,⟨Z3559,Z7799,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3859,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1032,(R (R Z4893 u12 12) u63 63),Z1032,Z1032⟩,⟨(R Z1973 u118 118),(R Z5384 u26 26),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2717 u100 100) u124 124),(R Z5849 u63 63),(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z368 71),Z4200,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1229 u96 96),Z5006,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2159 u58 58),(R Z5475 u27 27),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z2903 u64 64),Z6911,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z576,(R (R Z4368 u27 27) u63 63),Z576,Z576⟩,⟨Z1592,(R Z5148 u20 20),Z1592,Z1592⟩,⟨Z2336,Z5581,Z2336,Z2336⟩,⟨(R u128 (R u126 Z3292 126) 128),Z7466,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4747 u12 12),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1808,Z5281,Z1808,Z1808⟩,⟨(R u57 Z2518 57),Z5729,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,Z7834,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z247,(R Z3914 u27 27),Z247,Z247⟩,⟨Z1073,Z4923,Z1073,Z1073⟩,⟨(R u71 Z2012 71),(R Z5403 u26 26),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6519,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4265 u26 26) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1282,Z5033,Z1282,Z1282⟩,⟨Z2212,(R Z5494 u27 27),Z2212,Z2212⟩,⟨(R u57 Z2943 57),Z6978,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z615,(R Z4492 u100 100),Z615,Z615⟩,⟨(R u32 (R u28 Z1618 28) 32),(R Z5194 u26 26),(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R u62 Z2368 62),(R Z5668 u100 100),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3380,Z7608,Z3380,Z3380⟩⟩,⟨⟨Z806,(R (R Z4791 u12 12) u26 26),Z806,Z806⟩,⟨Z1829,(R (R Z5317 u26 26) u27 27),Z1829,Z1829⟩,⟨Z2576,Z5754,Z2576,Z2576⟩,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39863 ok39863)
