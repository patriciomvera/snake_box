import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s29933 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309929) (lf 90117) (lf 90117)) (node (lf 97318390243469) (lf 1116991671687872540) (lf 97318390243469) (lf 97318390243469)) (node (lf 119310502109321) (lf 8855392020763685584954) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726061) (lf 972854492306014220) (lf 15906726061) (lf 15906726061))) (node (node (lf 109960357789828) (lf 131950724382748) (lf 109960357789828) (lf 109960357789828)) (node (lf 1387137825643986964) (lf 116560312827956) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12396716465226540220432) (lf 8855491109851092566092) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007269) (lf 765694407004733462) (lf 2007269) (lf 2007269))) (node (node (lf 116558232961156) (lf 981896878281670732) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911276699) (lf 131957099724906) (lf 105015911276699) (lf 105015911276699)) (node (lf 48933972287513) (lf 134703731245130) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162383) (lf 7453277330577507614758) (lf 3162383) (lf 3162383))) (node (node (lf 8338730055520019054755) (lf 1080966172666970136) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 7896161325630509187124) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 74773099577352) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211583) (lf 8781541992974418231352) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1335429) (lf 3506547) (lf 1335429) (lf 1335429)) (node (lf 7449485359) (lf 981894675969933340) (lf 7449485359) (lf 7449485359)) (node (lf 129206509461699) (lf 7896125307828606435400) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175194347) (lf 7453223277486374420500) (lf 16175194347) (lf 16175194347))) (node (node (lf 81000834017446539126980612) (lf 16107233392) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638441930775) (lf 136351656640566) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134419) (lf 9150621005030519259220) (lf 14430134419) (lf 14430134419)) (node (lf 2023607) (lf 882787997316579350) (lf 2023607) (lf 2023607))) (node (node (lf 13745439023113) (lf 1117021359777448042) (lf 13745439023113) (lf 13745439023113)) (node (lf 1432179319744348190) (lf 8855274919476792344620) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 50033349713947) (lf 666607518621007880) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490073) (lf 882796793409601574) (lf 3490073) (lf 3490073))) (node (node (lf 125906229436549) (lf 963886874261880856) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172896167501956) (lf 9150639001836842729524) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143526599) (lf 666609716033650700) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293511) (lf 891820483728162884) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 1105944) (lf 4630585349) (lf 4630585349)) (node (lf 16040583343) (lf 1117009263874179100) (lf 16040583343) (lf 16040583343)) (node (lf 1495239061920055308) (lf 8486466154184659615816) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856913489) (lf 7453367392674450538516) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 113261375733894) (lf 981883684142137396) (lf 113261375733894) (lf 113261375733894)) (node (lf 105015642841239) (lf 131954818023496) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307415701) (lf 9150612001129799385178) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007261) (lf 6789167515727921758234) (lf 2007261) (lf 2007261))) (node (node (lf 85231410240267290920763402) (lf 14362001432) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515697) (lf 8855401020266358947884) (lf 1515697) (lf 1515697)) (node (lf 52232909938767) (lf 7305658325498614562824) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227943) (lf 7453367404769078444074) (lf 3227943) (lf 3227943))) (node (node (lf 1035927981061849222) (lf 1117012562409111576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127007486173379) (lf 9150503894947532996662) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243913) (lf 6789095450437302304780) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391829) (lf 972888576092667978) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221798021) (lf 131950455947288) (lf 13221798021) (lf 13221798021)) (node (lf 3691405347) (lf 100067101294636) (lf 3691405347) (lf 3691405347)) (node (lf 6376005711) (lf 9150639012831959007304) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 6272586621870053474326) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 1080963973643681803) (lf 12013723795) (lf 12013723795)) (node (lf 1405154423445291032) (lf 126458199326806) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 135804250415303) (lf 1103466581033435156) (lf 135804250415303) (lf 135804250415303)) (node (lf 3252619) (lf 6789149506826970382372) (lf 3252619) (lf 3252619))) (node (node (lf 4228112407) (lf 954862082686615576) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 7896044232040197341236) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 7453340364479616499720) (lf 15369789603) (lf 15369789603)) (node (lf 3375413) (lf 891809490222497840) (lf 3375413) (lf 3375413))) (node (node (lf 8633913991695816810634) (lf 819749693805658140) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933166964745) (lf 8855473083357955145782) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630361895557480490) (lf 7231952416195958210572) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3539291)))) (node (node (node (node (lf 155655) (lf 3441003) (lf 155655) (lf 155655)) (node (lf 103915460010125) (lf 963870381587218460) (lf 103915460010125) (lf 103915460010125)) (node (lf 118760746303624) (lf 9150548933142830039098) (lf 118760746303624) (lf 118760746303624)) (node (lf 15906676941) (lf 7231799298206673846292) (lf 15906676941) (lf 15906676941))) (node (node (lf 106507) (lf 12214919222) (lf 106507) (lf 106507)) (node (lf 99517816152213) (lf 126455917625396) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107603027) (lf 8412679184486756958292) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 828744800177422358) (lf 8121147495) (lf 8121147495))) (node (node (lf 116560313360516) (lf 981901276328181844) (lf 116560313360516) (lf 116560313360516)) (node (lf 855787295844155546) (lf 7822230229749414133804) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12691900403601495359512) (lf 7231754255613330292744) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3293455) (lf 7453313359374526644262) (lf 3293455) (lf 3293455))) (node (node (lf 55528894341157) (lf 963880277192015896) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377215173) (lf 9150539922645040398388) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074083391570215076) (lf 1071931485487693832) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3350935) (lf 972878681561825336) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 4228243495) (lf 1080973869248479260) (lf 4228243495) (lf 4228243495)) (node (lf 8634004080183119200394) (lf 8633995070778330677320) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192058031) (lf 6789167512429386874900) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112161729912970) (lf 16644137080) (lf 112161729912970) (lf 112161729912970)) (node (lf 34638307581975) (lf 117660227125306) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 8412697199984778100822) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 7969903249436533407766) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346057) (lf 119852807454744) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564859) (lf 8043681230626878980140) (lf 1564859) (lf 1564859)) (node (lf 121510733373595) (lf 7231799291609604079624) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244315) (lf 909818389563260966) (lf 3244315) (lf 3244315))) (node (node (lf 1026919682161262724) (lf 1053958868151468056) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 47834058006599) (lf 8855274924974350483510) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726941351) (lf 8781316788803793485836) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162443) (lf 909834883848290372) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483200005) (lf 100064886702104) (lf 2483200005) (lf 2483200005)) (node (lf 11216124826914795126800) (lf 1117010363385823260) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121509793849485) (lf 8412697192288196706376) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584161873) (lf 882786897804951572) (lf 7584161873) (lf 7584161873))) (node (node (lf 3288473609) (lf 1080962874132037639) (lf 3288473609) (lf 3288473609)) (node (lf 135801968320663) (lf 126457528238156) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 9150621013826612281444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1810621) (lf 7453313352777456877594) (lf 1810621) (lf 1810621))) (node (node (lf 102264984453258) (lf 15704342552) (lf 102264984453258) (lf 102264984453258)) (node (lf 5033730115) (lf 8855491092258906521644) (lf 5033730115) (lf 5033730115)) (node (lf 1576312102153994270) (lf 7305676339897124077576) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3162411) (lf 7969903260431649685546) (lf 3162411) (lf 3162411))) (node (node (lf 58827026571307) (lf 1117018059967332376) (lf 58827026571307) (lf 58827026571307)) (node (lf 8486466154191170060422) (lf 9150539923744552026166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 7969687071156861091852) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539285) (lf 6980091984) (lf 3539285) (lf 3539285)))) (node (node (node (lf 319495) (lf 94567328481308) (lf 319495) (lf 319495)) (node (lf 12148170915) (lf 116559775957036) (lf 12148170915) (lf 12148170915)) (node (lf 7449731147) (lf 8634031101774372962380) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 693636811356061718) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 900822184887795723) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622837) (lf 125358956118106) (lf 16711622837) (lf 16711622837)) (node (lf 972895731106496662) (lf 134700510019610) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3547567) (lf 7453277329477995986980) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 1080962874132037656) (lf 2617548835) (lf 2617548835)) (node (lf 55530505150531) (lf 9150422829054728552500) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772442819) (lf 7969876220142187741192) (lf 15772442819) (lf 15772442819)) (node (lf 3506485) (lf 909823888732012592) (lf 3506485) (lf 3506485))) (node (node (lf 26941055131685) (lf 1026915279751708700) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 7822320309438543102010) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962059) (lf 828739304229896204) (lf 131407411962059) (lf 131407411962059)) (lf 3318163)))) (node (node (node (node (lf 548875) (lf 3260783) (lf 548875) (lf 548875)) (node (lf 8707655931444491223180) (lf 1116992771199516700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 58829979623499) (lf 8855464078357723643962) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 6125012668180596998164) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 13691347020) (lf 1155211) (lf 1155211)) (node (lf 9002857885867424759972) (lf 102266795671606) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151123) (lf 9150548947436481200212) (lf 5839151123) (lf 5839151123)) (node (lf 7986798647) (lf 7453340372176197894166) (lf 7986798647) (lf 7986798647))) (node (node (lf 84022336846697872777953286) (lf 1080981567373705302) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685107381) (lf 9150395803058917769260) (lf 12685107381) (lf 12685107381)) (node (lf 16711885015) (lf 5534689829625983565832) (lf 16711885015) (lf 16711885015)) (node (lf 3326229) (lf 828753597881057318) (lf 3326229) (lf 3326229))) (node (node (lf 10773348923200854310916) (lf 1053952271081603096) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 9150548929844295155764) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616135) (lf 6124985642184786214924) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195205) (lf 891817186803892286) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 11879702695) (lf 1053954470104891420) (lf 11879702695) (lf 11879702695)) (node (lf 1679437) (lf 8043735289215570313288) (lf 1679437) (lf 1679437)) (node (lf 131407411994831) (lf 7305739396888977145876) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 385055) (lf 981879286095626284) (lf 385055) (lf 385055)) (node (lf 93696104703966975552176150) (lf 136351925076026) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1531272257522515988) (lf 8855464093750886432854) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 66527500640313) (lf 6272631660065350516762) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 48932092846101) (lf 136347495137304) (lf 48932092846101) (lf 48932092846101)) (node (lf 12819341497) (lf 8855337969871575646252) (lf 12819341497) (lf 12819341497)) (node (lf 990912328639266970) (lf 7969669054559328321544) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391773) (lf 91266445082662) (lf 3391773) (lf 3391773))) (node (node (lf 10846928735012479320070) (lf 1026938369496236056) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98530627489893313900199942) (lf 7896107283534492270646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846502) (lf 7453160222693544607756) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391821) (lf 107759119614020) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000343173) (lf 112159246352408) (lf 10000343173) (lf 10000343173)) (node (lf 16174686383) (lf 1035953265466703900) (lf 16174686383) (lf 16174686383)) (node (lf 990904631520952460) (lf 8486529204579442917448) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175186156) (lf 891794097059708948) (lf 16175186156) (lf 16175186156))) (node (node (lf 1543675923) (lf 900819990092513334) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 119860995244116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232775720983) (lf 8855491124144743727206) (lf 52232775720983) (lf 52232775720983)) (node (lf 16510730430) (lf 7453367395972985421850) (lf 16510730430) (lf 16510730430))) (node (node (lf 15944730714125) (lf 954857684640038936) (lf 15944730714125) (lf 15944730714125)) (node (lf 97322144410151951708749891) (lf 7379517383576880857140) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859683) (lf 7453277314084833198088) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 972870984980430890) (lf 3309867) (lf 3309867))) (node (node (lf 90068884478223274941366282) (lf 1117024657037197336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453701) (lf 9150548930943806783542) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196226605860044872) (lf 6789149493632830849036) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3227993))) (node (node (node (lf 1368199) (lf 109960223064092) (lf 1368199) (lf 1368199)) (node (lf 12550824099) (lf 126455380754476) (lf 12550824099) (lf 12550824099)) (node (lf 13893198023) (lf 8855401037858544992332) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 6272640665065582018582) (lf 2023651) (lf 2023651))) (node (node (lf 46732801155093) (lf 918844284475113544) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576115739) (lf 136354072559706) (lf 34638576115739) (lf 34638576115739)) (node (lf 1777753) (lf 1103492970789290026) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 7453340379872779288612) (lf 3260681) (lf 3260681))) (node (node (lf 11476967587) (lf 963870381587218456) (lf 11476967587) (lf 11476967587)) (node (lf 55531042054213) (lf 8043681235024925491252) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139264581) (lf 7969885227341442498568) (lf 57731139264581) (lf 57731139264581)) (node (lf 3277113) (lf 7453340390867895566392) (lf 3277113) (lf 3277113))) (node (node (lf 1351104630041640972) (lf 819754091852234780) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 57730333810761) (lf 8486403096093294919738) (lf 57730333810761) (lf 57730333810761)) (node (lf 1071986469458690250) (lf 882782499758440460) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3391845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 1116994970222805020) (lf 1433647) (lf 1433647)) (node (lf 99740291233317385855918090) (lf 8855491099955487916090) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503521126143666798638) (lf 7453178241490100633620) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1155085) (lf 15436144742) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424645268) (lf 125356540198966) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916739) (lf 9150566961834990714964) (lf 14295916739) (lf 14295916739)) (node (lf 16712130775) (lf 8781505945485701529622) (lf 16712130775) (lf 16712130775))) (node (node (lf 100065692762246) (lf 1117012563684425818) (lf 100065692762246) (lf 100065692762246)) (node (lf 12685058221) (lf 7896026213243641315372) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 7305577260705321746440) (lf 16711885001) (lf 16711885001)) (node (lf 3277079) (lf 855775195645329446) (lf 3277079) (lf 3277079))) (node (node (lf 125906229436579) (lf 1026932871938015256) (lf 125906229436579) (lf 125906229436579)) (node (lf 7822338331541218279556) (lf 8486529193584326639668) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 56631493189671) (lf 7010429357724455305228) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162439) (lf 909831585313407038) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 12819226795) (lf 1026937269984591900) (lf 12819226795) (lf 12819226795)) (node (lf 44535388872717) (lf 8855392028460266979400) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 828743701605318676) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695883) (lf 900818890849321012) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 119860189937736) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307530389) (lf 8855491115348650704982) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905708437688) (lf 6272640667264605274138) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1269787) (lf 12482723864) (lf 1269787) (lf 1269787)) (node (lf 1564849) (lf 8634031084182186917932) (lf 1564849) (lf 1564849)) (node (lf 14832853197) (lf 693629116385280008) (lf 14832853197) (lf 14832853197)) (node (lf 3195173) (lf 7453313361573549899818) (lf 3195173) (lf 3195173))) (node (node (lf 88859811120685952352403462) (lf 1117010363385823256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007083520195) (lf 8633977046484216512566) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454243941) (lf 6051225687487578062860) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211601) (lf 972886377069412422) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074117765) (lf 117656804573208) (lf 11074117765) (lf 11074117765)) (node (lf 3691421747) (lf 1080990361923141660) (lf 3691421747) (lf 3691421747)) (node (lf 1062970472097415308) (lf 8634112164368642523208) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175169712) (lf 972858889278717972) (lf 16175169712) (lf 16175169712))) (node (node (lf 10403094675) (lf 981884783653765174) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813337) (lf 131955623329876) (lf 31339772813337) (lf 31339772813337)) (node (lf 52232641372183) (lf 1103490769484300296) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 7969903251635556663322) (lf 3162371) (lf 3162371))) (node (node (lf 156132597465100) (lf 1080958476085461016) (lf 156132597465100) (lf 156132597465100)) (node (lf 15235326147) (lf 8855256909476329340980) (lf 15235326147) (lf 15235326147)) (node (lf 6913024067) (lf 828737103596027912) (lf 6913024067) (lf 6913024067)) (node (lf 3211569) (lf 7453340386469849055280) (lf 3211569) (lf 3211569))) (node (node (lf 129205167038635) (lf 15301640220) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933703852103) (lf 9150566945342316298294) (lf 48933703852103) (lf 48933703852103)) (node (lf 58830516477995) (lf 765688909446594572) (lf 58830516477995) (lf 58830516477995)) (lf 3391835))) (node (node (node (lf 9740205138888510980100) (lf 117657073008668) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339638464533) (lf 100067638165556) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843434569) (lf 8855464088253328293964) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859763) (lf 747680008495218710) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840614172431630340) (lf 1080973871060746312) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1414164371814629402) (lf 136354743648356) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426882121) (lf 134702523285560) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 6789167522324991524902) (lf 3195149) (lf 3195149))) (node (node (lf 12013854883) (lf 900822184887795736) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115943860034904068) (lf 9150485879449511854132) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1603338648727339044) (lf 909801896888844296) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3473723) (lf 882806687403638840) (lf 3473723) (lf 3473723))) (node (node (lf 103915460059301) (lf 963869282075574300) (lf 103915460059301) (lf 103915460059301)) (node (lf 99135754527527676485877828) (lf 8855355991966666555450) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1071985919098699946) (lf 7969903243938975268876) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3539301))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 155653) (lf 155653)) (node (lf 130304007577765) (lf 837769590141796380) (lf 130304007577765) (lf 130304007577765)) (node (lf 118760746303684) (lf 9150539925943575281722) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175177957) (lf 5682272796012252938260) (lf 16175177957) (lf 16175177957))) (node (node (lf 109960357789828) (lf 136348770959388) (lf 109960357789828) (lf 109960357789828)) (node (lf 1387139475112755220) (lf 117659824472116) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 12396716465226540187664) (lf 9150639015030982262860) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2007253) (lf 7453277321781414592534) (lf 2007253) (lf 2007253))) (node (node (lf 116560313360530) (lf 1053954472319729740) (lf 116560313360530) (lf 116560313360530)) (node (lf 105015911211163) (lf 136355146301546) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865689) (lf 16442523742) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211535) (lf 7010591501604692099110) (lf 3211535) (lf 3211535))) (node (node (lf 1351717) (lf 1116994970222805016) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 8043735278220454035508) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099008066820260036) (lf 74773770665992) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244351) (lf 909828285167910968) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597573) (lf 3539315) (lf 1597573) (lf 1597573)) (node (lf 3154468903) (lf 1026930672914726940) (lf 3154468903) (lf 3154468903)) (node (lf 129207314800843) (lf 8043699260418551283784) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090831) (lf 6789149498030877360148) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 94567463469188) (lf 16107044875) (lf 94567463469188) (lf 94567463469188)) (node (lf 31339772698647) (lf 109963645616186) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569923) (lf 8855491114249139077204) (lf 14698569923) (lf 14698569923)) (node (lf 16577781975) (lf 891795194960723990) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759301653) (lf 229400) (lf 31337759301653) (lf 31337759301653)) (node (lf 11732412989545260630046) (lf 7527172396562072010796) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1558297154224275530) (lf 5682272789415183171592) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522841) (lf 7453376409769309945894) (lf 3522841) (lf 3522841))) (node (node (lf 810742502000967812) (lf 981901273039798296) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 9150666023434607001652) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 7969660049559096819724) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342663) (lf 7969885260326791331908) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 1138712) (lf 1409392645) (lf 1409392645)) (node (lf 1450033) (lf 981902372551442460) (lf 1450033) (lf 1450033)) (node (lf 121509793849541) (lf 8634040106774604464200) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856913457) (lf 882786896194338836) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1140957193) (lf 1026919680415924276) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 136352864600136) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330671253) (lf 8855491117547673960538) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007229) (lf 7010528444612839030810) (lf 2007229) (lf 2007229))) (node (node (lf 85232590831888008332066826) (lf 14630469656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466222612656) (lf 9150548925446248644652) (lf 104466222612656) (lf 104466222612656)) (node (lf 1576312102422495310) (lf 7453232278088559411208) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3260711) (lf 882798992432857130) (lf 3260711) (lf 3260711))) (node (node (lf 1035927981531652230) (lf 1035953265466703896) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127008023044291) (lf 7896161326730020814902) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755017) (lf 7010456379322219577356) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424597) (lf 111056983294026) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1105927) (lf 131950724382744) (lf 1105927) (lf 1105927)) (node (lf 3691405331) (lf 102266124582956) (lf 3691405331) (lf 3691405331)) (node (lf 7449747535) (lf 9150666034429723279432) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 7010456384819777716246) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 1080963975456096310) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 128657222615126) (lf 12416639157) (lf 12416639157)) (node (lf 119311441649815) (lf 1103483073708097556) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293443) (lf 7453232293481722200100) (lf 3293443) (lf 3293443))) (node (node (lf 6375596055) (lf 963869282075574296) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 8412553066105004310580) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 7305793433487435923464) (lf 15772475619) (lf 15772475619)) (node (lf 3391797) (lf 909823887121399856) (lf 3391797) (lf 3391797))) (node (node (lf 8633913990596238000266) (lf 900814488306286620) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259986953) (lf 9150620988537844842550) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407546245323) (lf 7305739392490930634764) (lf 131407546245323) (lf 131407546245323)) (lf 3162463)))) (node (node (node (node (lf 286727) (lf 3457387) (lf 286727) (lf 286727)) (node (lf 130303739076749) (lf 1026920777309929500) (lf 130303739076749) (lf 130303739076749)) (node (lf 118760746287240) (lf 8412697184591615311930) (lf 118760746287240) (lf 118760746287240)) (node (lf 15906676909) (lf 7453160227091591118868) (lf 15906676909) (lf 15906676909))) (node (node (lf 221195) (lf 12214951990) (lf 221195) (lf 221195)) (node (lf 103916265447573) (lf 128654940913716) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704933443) (lf 8486466160781729382484) (lf 5704933443) (lf 5704933443)) (node (lf 8121147479) (lf 7969822184643240591382) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 1035944471588290644) (lf 1237015) (lf 1237015)) (node (lf 846779546229620890) (lf 7896017206044386557996) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12691900403601361141784) (lf 7453115184498247565320) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3326223) (lf 828753596270444582) (lf 3326223) (lf 3326223))) (node (node (lf 55528357404677) (lf 981894675969933336) (lf 55528357404677) (lf 55528357404677)) (node (lf 117111478853765) (lf 8043744285419708792884) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099008066820014244) (lf 5534689831825006821388) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3547567) (lf 882809987549134910) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 7449468967) (lf 1117002666804314140) (lf 7449468967) (lf 7449468967)) (node (lf 8634058124478226456714) (lf 8855355999663247949896) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175194319) (lf 7453250299084138692628) (lf 16175194319) (lf 16175194319))) (node (node (lf 253969) (lf 819749699509993516) (lf 253969) (lf 253969)) (node (lf 65424633159703) (lf 125356808634426) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 8486484176279750525014) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147497) (lf 909809594409762838) (lf 8121147497) (lf 8121147497))) (node (node (lf 48932092846103) (lf 125351036682264) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564855) (lf 8412616112101741101100) (lf 1564855) (lf 1564855)) (node (lf 120960977617098) (lf 7305586267904576503816) (lf 120960977617098) (lf 120960977617098)) (node (lf 3277083) (lf 7969903258232626429990) (lf 3277083) (lf 3277083))) (node (node (lf 8412526040113556504708) (lf 1080980466318344216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630151028807) (lf 9150422830154240180278) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 5682272791614206427148) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195211) (lf 972885277557784644) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 102263909990424) (lf 4630683653) (lf 4630683653)) (node (lf 1369155862660497424) (lf 1026940568519524380) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 121509793800333) (lf 8486484168583169130568) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584161841) (lf 7453376399873705295892) (lf 7584161841) (lf 7584161841))) (node (node (lf 5435957257) (lf 1080962874132037643) (lf 5435957257) (lf 5435957257)) (node (lf 7010591510958326464662) (lf 128656551526476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834291348) (lf 8855491123045232099428) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 134156258083004) (lf 828747000140202010) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 119857170497674) (lf 16107044888) (lf 119857170497674) (lf 119857170497674)) (node (lf 5033746499) (lf 9150638997438796218412) (lf 5033746499) (lf 5033746499)) (node (lf 12913148743045081579550) (lf 7453250292487068925960) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195179) (lf 909820589526040618) (lf 3195179) (lf 3195179))) (node (node (lf 58827831877675) (lf 1080990361923141656) (lf 58827831877675) (lf 58827831877675)) (node (lf 8486466157489772093574) (lf 8043744286519220420662) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66528037642313) (lf 693631315408535564) (lf 66528037642313) (lf 66528037642313)) (lf 3359063))) (node (node (node (lf 581639) (lf 98965375057948) (lf 581639) (lf 581639)) (node (lf 12148170899) (lf 117659287601196) (lf 12148170899) (lf 12148170899)) (node (lf 6375989319) (lf 8855392030659290234956) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 693636812295585814) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 918836587893719098) (lf 1220629) (lf 1220629)) (node (lf 136351858475188) (lf 126458467762266) (lf 136351858475188) (lf 136351858475188)) (node (lf 9076770979996205891734) (lf 1103492970386636836) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178761) (lf 792723701350400036) (lf 3178761) (lf 3178761))) (node (node (lf 2885984291) (lf 1116991671687872536) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021443) (lf 7527172400960118521908) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772442787) (lf 882780300735184904) (lf 15772442787) (lf 15772442787)) (node (lf 3522869) (lf 8781560002974881234992) (lf 3522869) (lf 3522869))) (node (node (lf 26941055131661) (lf 1053936877918584860) (lf 26941055131661) (lf 26941055131661)) (node (lf 57730333745221) (lf 7896107285733515526202) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407411962027) (lf 7453340366678639755276) (lf 131407411962027) (lf 131407411962027)) (lf 3342687)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 8707709976289488486540) (lf 900822184887795740) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 58829979639883) (lf 9150611983537613340730) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929895) (lf 6272586620770541846548) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1269899) (lf 14362435670) (lf 1269899) (lf 1269899)) (node (lf 9002857885867424759956) (lf 109963377180726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107586627) (lf 8412697198885266473044) (lf 6107586627) (lf 6107586627)) (node (lf 7986667575) (lf 7969849206241004863510) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517438318590189256710) (lf 1117010364392734806) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685107373) (lf 6863008545114027376684) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 5682263782215928414216) (lf 14564368585) (lf 14564368585)) (node (lf 3162391) (lf 8781478932684030279718) (lf 3162391) (lf 3162391))) (node (node (lf 10773348927598900822020) (lf 1080973869248479256) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907840311429) (lf 8412697181293080428596) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616103) (lf 6272559594774731063308) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227973) (lf 909831583702794302) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 12819243183) (lf 1080976068271767580) (lf 12819243183) (lf 12819243183)) (node (lf 44535388921925) (lf 8412670170690432434248) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994799) (lf 7453313349478921994260) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 647215) (lf 1116987274916986924) (lf 647215) (lf 647215)) (node (lf 93696104730989123407757334) (lf 112163608428616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1531270608053633044) (lf 9150611998930776129622) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 13872496543862660726840) (lf 6493992588950267789338) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 48932092846089) (lf 11543085080) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564861) (lf 9150485875051465343020) (lf 1564861) (lf 1564861)) (node (lf 120410617757850) (lf 675614717875765256) (lf 120410617757850) (lf 120410617757850)) (node (lf 3440925) (lf 972868785957175334) (lf 3440925) (lf 3440925))) (node (node (lf 10847144907794593103878) (lf 1035945568885194776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 8043681236124437119030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108012517094375590) (lf 675616915288408076) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457357) (lf 1071964470836527172) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074084997) (lf 112159514787864) (lf 11074084997) (lf 11074084997)) (node (lf 16174686381) (lf 1053967664244621340) (lf 16174686381) (lf 16174686381)) (node (lf 1062962225558880396) (lf 8634103157169387765832) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507124990128) (lf 909808493958610964) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1812111379) (lf 918834388870463542) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 125358553464916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 9150639029324633423974) (lf 48934106488855) (lf 48934106488855)) (node (lf 2015422) (lf 882790196339834906) (lf 2015422) (lf 2015422))) (node (node (lf 156132597514260) (lf 963864884028997656) (lf 156132597514260) (lf 156132597514260)) (node (lf 13356277955) (lf 7822239241346715402292) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 7231952413996934955016) (lf 6913040483) (lf 6913040483)) (node (lf 3375405) (lf 7453313364872084783152) (lf 3375405) (lf 3375405))) (node (node (lf 90068884532267570048622602) (lf 11543085084) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933166964805) (lf 8412697182392592056374) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282196226605860028488) (lf 7453232280287582666764) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3277145))) (node (node (node (lf 1630343) (lf 109960491499548) (lf 1630343) (lf 1630343)) (node (lf 12550824083) (lf 128654404042796) (lf 12550824083) (lf 12550824083)) (node (lf 16040714443) (lf 9150548943038434689100) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 6789149499130388987926) (lf 2023635) (lf 2023635))) (node (node (lf 46732801187861) (lf 954873081225707592) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 126459138850916) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106603593) (lf 1103483075587145776) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293449) (lf 7453367401470543560740) (lf 3293449) (lf 3293449))) (node (node (lf 12013838499) (lf 1026920777309929496) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 8412616116499787612212) (lf 55531042086981) (lf 55531042086981)) (node (lf 55531981545509) (lf 891787499318853640) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359035) (lf 7969849224932702535736) (lf 3359035) (lf 3359035))) (node (node (lf 1351106279510409228) (lf 837768490630152220) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933703852041) (lf 8633977048683239768122) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071986469458690218) (lf 7453376395475658784780) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3424613)))) (node (node (node (node (lf 1106053) (lf 3391859) (lf 1106053) (lf 1106053)) (node (lf 3288719403) (lf 918844280247222300) (lf 3288719403) (lf 3288719403)) (node (lf 99740291233317385788735498) (lf 9150639005135377612858) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503521126143398363182) (lf 6272631656766815633428) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 42334217805837) (lf 15435874315) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 126456051843126) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 8855464092651374805076) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 7305793441184017317910) (lf 16712130743) (lf 16712130743))) (node (node (lf 117657878806662) (lf 1080989264223535204) (lf 117657878806662) (lf 117657878806662)) (node (lf 1564735) (lf 8043600165833586163756) (lf 1564735) (lf 1564735)) (node (lf 1117012018962530504) (lf 7453151213295266594824) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3293463) (lf 8781505954281794551846) (lf 3293463) (lf 3293463))) (node (node (lf 99517413499013) (lf 1053954470104891416) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 9150611980239078457396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808136231) (lf 7231790286609372577804) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 8781560010671462629438) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 100064618266635) (lf 872488965) (lf 872488965)) (node (lf 16040452267) (lf 1035944469373550620) (lf 16040452267) (lf 16040452267)) (node (lf 1495239061920104516) (lf 9150539933640156676168) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040911023) (lf 828743702276407316) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433735) (lf 918833289358835764) (lf 1433735) (lf 1433735)) (node (lf 101717107859607) (lf 125357748158536) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330785989) (lf 9150639020528540401750) (lf 121510330785989) (lf 121510330785989)) (node (lf 1121531563521802424) (lf 6789149501329412243482) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 32437673631771) (lf 13422362648) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685090993) (lf 8855392013067104190508) (lf 12685090993) (lf 12685090993)) (node (lf 1810645) (lf 7453223270889304653832) (lf 1810645) (lf 1810645)) (node (lf 3227941) (lf 828755796904312874) (lf 3227941) (lf 3227941))) (node (node (lf 127005875298467) (lf 1026940568519524376) (lf 127005875298467) (lf 127005875298467)) (node (lf 118211393167559) (lf 8855337975369133785142) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500755045) (lf 6125012663782550487052) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244369) (lf 108858631127110) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221601413) (lf 119856096296984) (lf 13221601413) (lf 13221601413)) (node (lf 3959857203) (lf 1080992560946429980) (lf 3959857203) (lf 3959857203)) (node (lf 1695823) (lf 8855473093253559795784) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 81370840432660) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 1026920779927552054) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136309) (lf 136353669906516) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215151126) (lf 1103492968507588616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 909811793433018394) (lf 3187075) (lf 3187075))) (node (node (lf 2080595991) (lf 1116987273641295896) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 9150404814656219037748) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 7969822176946659196936) (lf 15504023779) (lf 15504023779)) (node (lf 3244337) (lf 7453367408067613327408) (lf 3244337) (lf 3244337))) (node (node (lf 129205167022243) (lf 15435874332) (lf 129205167022243) (lf 129205167022243)) (node (lf 57729796874311) (lf 8486529194683838267446) (lf 57729796874311) (lf 57729796874311)) (node (lf 1630363545429098570) (lf 7453277316283856453644) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3440987))) (node (node (node (lf 9740205143286557491204) (lf 125353654517788) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1387139475112869924) (lf 102266661453876) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 62127843418185) (lf 9150611993433217990732) (lf 62127843418185) (lf 62127843418185)) (node (lf 1728691) (lf 8781397859094644441110) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 1117002668079775816) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414162721943142426) (lf 128658296356966) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 48934106505241) (lf 1103492972131467326) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244301) (lf 7010528451209908797478) (lf 3244301) (lf 3244301))) (node (node (lf 15235080355) (lf 954865381221548056) (lf 15235080355) (lf 15235080355)) (node (lf 117111478853827) (lf 8412634130898297126964) (lf 117111478853827) (lf 117111478853827)) (node (lf 1603336999258325028) (lf 909801897828368392) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506491) (lf 882806689014251576) (lf 3506491) (lf 3506491))) (node (node (lf 95119232770189) (lf 981883680853491740) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125765) (lf 9150503897146556252218) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175177963) (lf 909804096851623948) (lf 16175177963) (lf 16175177963)) (lf 3408231))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 286725) (lf 286725)) (node (lf 103915728511117) (lf 900819985864507420) (lf 103915728511117) (lf 103915728511117)) (node (lf 972888033719779464) (lf 8412679170193105797178) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177933) (lf 6272568606372032331796) (lf 16175177933) (lf 16175177933))) (node (node (lf 13422895238) (lf 11543863340) (lf 13422895238) (lf 13422895238)) (node (lf 101716973740197) (lf 119858847760436) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 9150666036628746534988) (lf 1728595) (lf 1728595)) (node (lf 2007221) (lf 7231952421693516349462) (lf 2007221) (lf 2007221))) (node (node (lf 954862087049461892) (lf 1080976070084001868) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 855787295844221098) (lf 136355548954736) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526426767385) (lf 5460866824533992112136) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244303) (lf 7231952430489609371686) (lf 3244303) (lf 3244303))) (node (node (lf 55528357404707) (lf 918844280247222296) (lf 55528357404707) (lf 55528357404707)) (node (lf 117111747322053) (lf 8412670159695316156468) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099008066820260004) (lf 972852293282758664) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3277119) (lf 909828286778523704) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 4228243499) (lf 1035937872303685660) (lf 4228243499) (lf 4228243499)) (node (lf 129207314768067) (lf 8412634141893413404744) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090799) (lf 7453232284685629177876) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112159649513604) (lf 16107266160) (lf 112159649513604) (lf 112159649513604)) (node (lf 65424767508519) (lf 112162668904506) (lf 65424767508519) (lf 65424767508519)) (node (lf 14698569875) (lf 9150639019429028773972) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 891795196571336726) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945346069) (lf 100059182235672) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325111) (lf 7822320301741961707564) (lf 12819325111) (lf 12819325111)) (node (lf 1558297154224275482) (lf 6272568599774962565128) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 891803991053746214) (lf 3162395) (lf 3162395))) (node (node (lf 1026919682631049378) (lf 1026937269984591896) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 43435608825923) (lf 7379535399074901999670) (lf 43435608825923) (lf 43435608825923)) (node (lf 127008828350631) (lf 666609716973174796) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408201) (lf 891820485338775620) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483134469) (lf 94567328481304) (lf 2483134469) (lf 2483134469)) (node (lf 1369121227842879504) (lf 1053959967663112220) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 130305886871749) (lf 8855401035659521736776) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211025) (lf 7969876226739257507860) (lf 7584211025) (lf 7584211025))) (node (node (lf 3288473613) (lf 1035926879670681652) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322663) (lf 116561923440716) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406084) (lf 9150666044325327929434) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1941725) (lf 7453250302382673575962) (lf 1941725) (lf 1941725))) (node (node (lf 85232590957989897410068490) (lf 15301640216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 8855464070661142249516) (lf 1597507) (lf 1597507)) (node (lf 12913148743045081579550) (lf 747672310303211528) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309863) (lf 7453376411968333201450) (lf 3309863) (lf 3309863))) (node (node (lf 8486322024707295297670) (lf 1053967664244621336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7896134315035445444742) (lf 8412670160794827784246) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642341) (lf 7231817308207136849932) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473749) (lf 972888577166475338) (lf 3473749) (lf 3473749)))) (node (node (node (lf 73735) (lf 136348502523928) (lf 73735) (lf 73735)) (node (lf 12282405043) (lf 109962706092076) (lf 12282405043) (lf 12282405043)) (node (lf 5302214727) (lf 8043735291414593568844) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 7231817313704694988822) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 1116992772475125814) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297269) (lf 131955757547606) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804116066455) (lf 1103492969312894996) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 7453250307880231714852) (lf 3318163) (lf 3318163))) (node (node (lf 6375858207) (lf 981883680853491736) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 8633913994989921583156) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 7453367386077380771848) (lf 15504007363) (lf 15504007363)) (node (lf 3424565) (lf 7969903263730184568880) (lf 3424565) (lf 3424565))) (node (node (lf 8633913991695749628042) (lf 918828887084204060) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933703852101) (lf 9150666024534118629430) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407546245291) (lf 7453313345080875483148) (lf 131407546245291) (lf 131407546245291)) (lf 3277151)))) (node (node (node (node (lf 155659) (lf 3506539) (lf 155659) (lf 155659)) (node (lf 6936768500368374268044) (lf 1053942375476805660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 8855419042361449857082) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 675621313334919188) (lf 15906480301) (lf 15906480301))) (node (node (lf 352267) (lf 12483387450) (lf 352267) (lf 352267)) (node (lf 101716973625493) (lf 131953475846196) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 8634040113371674230868) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 828744801788035094) (lf 8121147447) (lf 8121147447))) (node (node (lf 47830836387863) (lf 1080980468130512980) (lf 47830836387863) (lf 47830836387863)) (node (lf 855786745484361882) (lf 8412526040109193527340) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564384981) (lf 630578719991365640) (lf 14564384981) (lf 14564384981)) (node (lf 3195157) (lf 7969822193439333613606) (lf 3195157) (lf 3195157))) (node (node (lf 55528894275589) (lf 1026930672914726936) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907571875973) (lf 8412679166894570913844) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 5682263784414951669772) (lf 1892455) (lf 1892455)) (node (lf 3457347) (lf 7453376422963449479230) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 7449600047) (lf 981896874993221660) (lf 7449600047) (lf 7449600047)) (node (lf 8634058123378647646346) (lf 9150503904843137646664) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194287) (lf 7453277320681902964756) (lf 16175194287) (lf 16175194287))) (node (node (lf 385041) (lf 954857688331354156) (lf 385041) (lf 385041)) (node (lf 93694038668630720082395158) (lf 126456320278586) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48933972254741) (lf 8855419057754612645974) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121032793) (lf 82470352060438) (lf 8121032793) (lf 8121032793))) (node (node (lf 31337759285257) (lf 128649974218776) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564847) (lf 8486403088396713525292) (lf 1564847) (lf 1564847)) (node (lf 120960977617050) (lf 7453160220494521352200) (lf 120960977617050) (lf 120960977617050)) (node (lf 3293467) (lf 909818390502785062) (lf 3293467) (lf 3293467))) (node (node (lf 1026919682631049348) (lf 1117009263874179096) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 56630687899719) (lf 7527172402059630149686) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 6789077436038792790028) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244363) (lf 107759119499332) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 109960223064088) (lf 4630814725) (lf 4630814725)) (node (lf 11879702701) (lf 1080983764853276700) (lf 11879702701) (lf 11879702701)) (node (lf 130305886822541) (lf 8855419050058031251528) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454063665) (lf 891794095449096212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 1080962875944468532) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 131955086458956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 9150639028225121796196) (lf 1761367) (lf 1761367)) (node (lf 16577847487) (lf 7453340374375221149722) (lf 16577847487) (lf 16577847487))) (node (node (lf 119859250946186) (lf 16643981336) (lf 119859250946186) (lf 119859250946186)) (node (lf 5570617411) (lf 9150666019036560490540) (lf 5570617411) (lf 5570617411)) (node (lf 1810649) (lf 765686710423339016) (lf 1810649) (lf 1810649)) (node (lf 3244331) (lf 909820590197129258) (lf 3244331) (lf 3244331))) (node (node (lf 58827831894059) (lf 1117019159478976536) (lf 58827831894059) (lf 58827831894059)) (node (lf 8486466157489704943750) (lf 8486466144289054965814) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282160193960349040712) (lf 7453223273088327909388) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3408215))) (node (node (node (lf 1122439) (lf 100064886702108) (lf 1122439) (lf 1122439)) (node (lf 12550856883) (lf 119858310889516) (lf 12550856883) (lf 12550856883)) (node (lf 7449731143) (lf 9150539935839179931724) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 693636812966674454) (lf 2007251) (lf 2007251))) (node (node (lf 29139004497941) (lf 981886982677020730) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 128657491050586) (lf 1531963) (lf 1531963)) (node (lf 1108004270018969750) (lf 1103483074916057126) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3211529) (lf 7453313358275015016484) (lf 3211529) (lf 3211529))) (node (node (lf 2886000675) (lf 900819985864507416) (lf 2886000675) (lf 2886000675)) (node (lf 46734412161093) (lf 7822320306140008218676) (lf 46734412161093) (lf 46734412161093)) (node (lf 8634112179769926238370) (lf 7453376393276635529224) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359031) (lf 96764003221552) (lf 3359031) (lf 3359031))) (node (node (lf 24741897609229) (lf 1080958476085461020) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166948361) (lf 8043681238323460374586) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411765419) (lf 7453367388276404027404) (lf 131407411765419) (lf 131407411765419)) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3309935) (lf 548883) (lf 548883)) (node (lf 8707709974640019669132) (lf 1026922976333217820) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99739700883462732043010058) (lf 8855473085556978401338) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856897071) (lf 6789095454835348815892) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1400971) (lf 14630871130) (lf 1400971) (lf 1400971)) (node (lf 9002839869819446395028) (lf 112162400469046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 8634058127770183745620) (lf 14430150867) (lf 14430150867)) (node (lf 2040055) (lf 855766398881218582) (lf 2040055) (lf 2040055))) (node (node (lf 84023517546408279781031942) (lf 1053962168901124186) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548469) (lf 7379517379178834346028) (lf 1548469) (lf 1548469)) (node (lf 16711885013) (lf 6789068426640514777096) (lf 16711885013) (lf 16711885013)) (node (lf 3211543) (lf 7453340380972290916390) (lf 3211543) (lf 3211543))) (node (node (lf 99517413499043) (lf 1117002666804314136) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182341) (lf 8855419039062914973748) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273252903) (lf 6493920523659648335884) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260741) (lf 7969903271426765963326) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 16040468655) (lf 1117004865827602460) (lf 16040468655) (lf 16040468655)) (node (lf 44535388921869) (lf 8486457146985404858440) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943823) (lf 828743700665794580) (lf 16040943823) (lf 16040943823))) (node (node (lf 81605370723245044590002182) (lf 819754097556504628) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 116561655005256) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531272257522401300) (lf 8855473100950141190230) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 136905775325369) (lf 6789140494130157486106) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10330573028832560988180) (lf 12080021528) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12819308721) (lf 9150503889449974857772) (lf 12819308721) (lf 12819308721)) (node (lf 1810651) (lf 7305604282303086018568) (lf 1810651) (lf 1810651)) (node (lf 3490077) (lf 7453277332776530870314) (lf 3490077) (lf 3490077))) (node (node (lf 10847144912192639614982) (lf 1053959967663112216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768226848774) (lf 8412616117599299239990) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720617126) (lf 7969669056758351577100) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490125) (lf 909835981749305414) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221568645) (lf 116557292929048) (lf 13221568645) (lf 13221568645)) (node (lf 131953275027628) (lf 1080989262411497500) (lf 131953275027628) (lf 131953275027628)) (node (lf 1062970472097464460) (lf 8855464086054305038408) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507124990128) (lf 7969903248337021779988) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1812127763) (lf 954863185889493046) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 126458065109076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641470535) (lf 9150666050922397696102) (lf 52232641470535) (lf 52232641470535)) (node (lf 1949886) (lf 7453376403172240179226) (lf 1949886) (lf 1949886))) (node (node (lf 156132597514252) (lf 1026915279751708696) (lf 156132597514252) (lf 156132597514252)) (node (lf 13624713411) (lf 7896026217641687826484) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 7305739390291907379208) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 828759095439196208) (lf 3522861) (lf 3522861))) (node (node (lf 90068884532267569981440010) (lf 12080021532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729259987013) (lf 8486484158687564480566) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 6789167508031340363788) (lf 1925227) (lf 1925227)) (lf 3342681))) (node (node (node (lf 9739988966106397196292) (lf 112159514787868) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6863008549520194945170) (lf 131952938975276) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16040714439) (lf 8855419052257054507084) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 7453232285785140805654) (lf 2023603) (lf 2023603))) (node (node (lf 83417800140907063963435012) (lf 954873081494143048) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 32439015923739) (lf 128658162139236) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882133) (lf 1103492971191943216) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326217) (lf 7453376408669798318116) (lf 3326217) (lf 3326217))) (node (node (lf 15235063971) (lf 1080963973643681816) (lf 15235063971) (lf 15235063971)) (node (lf 97926090784102505085681668) (lf 8486403092794760036404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 891787499989942280) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 855785091249979448) (lf 3391803) (lf 3391803))) (node (node (lf 97318390292645) (lf 900818886352863260) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874249) (lf 8855337977568157040698) (lf 57729796874249) (lf 57729796874249)) (node (lf 1071986469458493610) (lf 891789699013197836) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3457381)))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 1138821) (lf 1138821)) (node (lf 3288719399) (lf 954873077803057180) (lf 3288719399) (lf 3288719399)) (node (lf 120410416455883) (lf 9150666026733141884986) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503516619794991923246) (lf 6493992585651732906004) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 80999653353768227677749252) (lf 15436177510) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339772796967) (lf 128655075131446) (lf 31339772796967) (lf 31339772796967)) (node (lf 14698602707) (lf 9150611997831264501844) (lf 14698602707) (lf 14698602707)) (node (lf 2023655) (lf 7453367393773962166294) (lf 2023655) (lf 2023655))) (node (node (lf 963870385950048390) (lf 1080990363735162982) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11732412989545260630046) (lf 9150404810258172526636) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1794139) (lf 666607517010395144) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 7305793449980110340134) (lf 3326231) (lf 3326231))) (node (node (lf 125906229502117) (lf 1080976068271767576) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 8855473082258443518004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798918) (lf 7305577262904345001996) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227975) (lf 972881980096708670) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 117656804573195) (lf 1409359877) (lf 1409359877)) (node (lf 12819226791) (lf 1053958868151468060) (lf 12819226791) (lf 12819226791)) (node (lf 1495239061920104460) (lf 8043744296414825070664) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8855513644349823500462) (lf 7453340371076686266388) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695879) (lf 954862086377865268) (lf 1695879) (lf 1695879)) (node (lf 135802102669479) (lf 126457259802696) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 9150666042126304673878) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905573990584) (lf 7453232287984164061210) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 50031738724379) (lf 13690830872) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548473) (lf 9150539918246993887276) (lf 1548473) (lf 1548473)) (node (lf 1810637) (lf 6789149491433807593480) (lf 1810637) (lf 1810637)) (node (lf 3162407) (lf 7453340383171314171946) (lf 3162407) (lf 3162407))) (node (node (lf 819750800901554310) (lf 1053962166686400536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127007486189767) (lf 9150485880549023481910) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498697) (lf 6272586616372495335436) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342673) (lf 972886378143219782) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074183301) (lf 126452897726488) (lf 11074183301) (lf 11074183301)) (node (lf 3557187619) (lf 1117024657037197340) (lf 3557187619) (lf 3557187619)) (node (lf 5436465227) (lf 9150620998433449492552) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 972858889681436692) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 1053942377691824182) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 119861129461846) (lf 66524279136281) (lf 66524279136281)) (node (lf 103367511405016791359471638) (lf 1103463281961631756) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195139) (lf 909811794104107034) (lf 3195139) (lf 3195139))) (node (node (lf 4228112411) (lf 819754091852234776) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 7379535397975390371892) (lf 14161600707) (lf 14161600707)) (node (lf 15772459235) (lf 828737105206640648) (lf 15772459235) (lf 15772459235)) (node (lf 3309873) (lf 7453376415266868084784) (lf 3309873) (lf 3309873))) (node (node (lf 6862972516324592599178) (lf 16107044892) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120453641) (lf 8855464076158700388406) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098538) (lf 792710505600253964) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3473755))) (node (node (node (lf 9740205143287027277830) (lf 126452897726492) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1387139475112869908) (lf 109963242962996) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 12396576851988690042896) (lf 8855473095452583051340) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1108019663920054450) (lf 6789167513528898502678) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 117110136283269) (lf 963882479503720524) (lf 117110136283269) (lf 117110136283269)) (node (lf 105016045559979) (lf 131956831289446) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526426882073) (lf 134703328591940) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293453) (lf 7453250308979743342630) (lf 3293453) (lf 3293453))) (node (node (lf 12013887651) (lf 963872580610506776) (lf 12013887651) (lf 12013887651)) (node (lf 125907571876035) (lf 8855355988668131672116) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603338648727093284) (lf 909801898499457032) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3522875) (lf 891813886658396216) (lf 3522875) (lf 3522875))) (node (node (lf 130303739125925) (lf 1026919677798285340) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 7896161328929044070458) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726117) (lf 909804097522712588) (lf 15906726117) (lf 15906726117)) (lf 3457383))))) (node (node (node (node (node (lf 548869) (lf 3391851) (lf 548869) (lf 548869)) (node (lf 130304007577741) (lf 954863182198259740) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514207752328) (lf 8855401027962940342330) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175177901) (lf 6789077440436839301140) (lf 16175177901) (lf 16175177901))) (node (node (lf 13422895236) (lf 12080734260) (lf 13422895236) (lf 13422895236)) (node (lf 101716973740181) (lf 125356405981236) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 8043744303011894837332) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 7453313350578433622038) (lf 2023543) (lf 2023543))) (node (node (lf 954862087049461892) (lf 1117004867103031372) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 855787295844221082) (lf 7379508371979579588652) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12691760790363645214744) (lf 6789032397843495747592) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260687) (lf 7305739406784581795878) (lf 3260687) (lf 3260687))) (node (node (lf 55528894275619) (lf 954873077803057176) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840344261) (lf 8855392017465150701620) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099004218327990436) (lf 74773770780680) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3309887) (lf 101162049732664) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 7449468971) (lf 1053952271081603100) (lf 7449468971) (lf 7449468971)) (node (lf 8043708269824413548682) (lf 8486421118188385828936) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194343) (lf 6494019607249497178132) (lf 16175194343) (lf 16175194343))) (node (node (lf 918828891447050372) (lf 16644104312) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 30239992635415) (lf 116560715481146) (lf 30239992635415) (lf 30239992635415)) (node (lf 8043744303020015894674) (lf 9150666041026793046100) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577650871) (lf 909809593470238742) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759301641) (lf 109955994845208) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819325103) (lf 7896107278036934131756) (lf 12819325103) (lf 12819325103)) (node (lf 1558295504352788506) (lf 6789077433839769534472) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195163) (lf 891803992664358950) (lf 3195163) (lf 3195163))) (node (node (lf 1026915284114751620) (lf 1035944469373550616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56629748359235) (lf 7822257256844736544822) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805726941383) (lf 666609717644263436) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457353) (lf 909834882237677636) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630618117) (lf 98965375057944) (lf 4630618117) (lf 4630618117)) (node (lf 11216124826914795126800) (lf 1080981565829988380) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 112713566560397) (lf 9150548940839411433544) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856716849) (lf 882786897133862932) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957261) (lf 1053941278180196404) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322647) (lf 125358016593996) (lf 135802505322647) (lf 135802505322647)) (node (lf 9003002018649834406036) (lf 8855473108646722584676) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1941693) (lf 7453277323980437848090) (lf 1941693) (lf 1941693))) (node (node (lf 120409073868947) (lf 15435874328) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 9150611975841031946284) (lf 4765294659) (lf 4765294659)) (node (lf 1576312102422429726) (lf 747672311913824264) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3326247) (lf 909820588586516522) (lf 3326247) (lf 3326247))) (node (node (lf 1400875) (lf 1080989262411497496) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 8855392018564662329398) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227529) (lf 7453178237092054122508) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490133) (lf 118754235842640) (lf 3490133) (lf 3490133)))) (node (node (node (lf 188423) (lf 1138716) (lf 188423) (lf 188423)) (node (lf 12550840499) (lf 112161729380396) (lf 12550840499) (lf 12550840499)) (node (lf 6375989323) (lf 8412670172889455689804) (lf 6375989323) (lf 6375989323)) (node (lf 1666396739890462770) (lf 7453178242589612261398) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161240211) (lf 900822184887795719) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 136353804124246) (lf 16711622839) (lf 16711622839)) (node (lf 1108004270019068102) (lf 1103492969715548186) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3514795) (lf 765702103586127908) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 1026919677798285336) (lf 1335331) (lf 1335331)) (node (lf 46734412128323) (lf 8855274923874838855732) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504007331) (lf 882780299124572168) (lf 15504007331) (lf 15504007331)) (node (lf 3473717) (lf 909823888060923952) (lf 3473717) (lf 3473717))) (node (node (lf 1417261) (lf 954857684640038940) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 7527172404258653405242) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307900137643) (lf 828739302619283468) (lf 130307900137643) (lf 130307900137643)) (lf 3293535)))) (node (node (node (node (lf 286731) (lf 3539307) (lf 286731) (lf 286731)) (node (lf 8707709976289488486564) (lf 1080963973643681820) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 50033081294923) (lf 9150566947541339553850) (lf 50033081294923) (lf 50033081294923)) (node (lf 8855504637150434525356) (lf 7969669061156398088212) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 614411) (lf 13422878792) (lf 614411) (lf 614411)) (node (lf 103915996881045) (lf 136351522422836) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839151171) (lf 8855401042256591503444) (lf 5839151171) (lf 5839151171)) (node (lf 7986798679) (lf 8781478923887937257494) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447000599) (lf 981902375839809622) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548475) (lf 8855247897879028072492) (lf 1548475) (lf 1548475)) (node (lf 14564384969) (lf 630578721601978376) (lf 14564384969) (lf 14564384969)) (node (lf 3227925) (lf 828753597209968678) (lf 3227925) (lf 3227925))) (node (node (lf 10773132750418740527108) (lf 1035937872303685656) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377247941) (lf 8855401024664405458996) (lf 125908377247941) (lf 125908377247941)) (node (lf 65428391796839) (lf 6051198665889813790732) (lf 65428391796839) (lf 65428391796839)) (node (lf 3178821) (lf 891817185193279550) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 11879702699) (lf 1026932871938015260) (lf 11879702699) (lf 11879702699)) (node (lf 8634058124478159274122) (lf 7896161336625625464904) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943847) (lf 7010591491709087449108) (lf 16040943847) (lf 16040943847))) (node (node (lf 647185) (lf 963864887586111532) (lf 647185) (lf 647185)) (node (lf 93696104730989123407855638) (lf 131953878499386) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1531272257522516036) (lf 9150566962934502342742) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121032761) (lf 972859989864153110) (lf 8121032761) (lf 8121032761))) (node (node (lf 48929945329673) (lf 131948911755288) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819325111) (lf 8633977040986658373676) (lf 12819325111) (lf 12819325111)) (node (lf 120960977551514) (lf 675614716265152520) (lf 120960977551514) (lf 120960977551514)) (node (lf 3326235) (lf 909818391173873702) (lf 3326235) (lf 3326235))) (node (node (lf 1368103) (lf 981902372551442456) (lf 1368103) (lf 1368103)) (node (lf 56630151012419) (lf 7822320307239519846454) (lf 56630151012419) (lf 56630151012419)) (node (lf 1108016365720846534) (lf 7231799293808627335180) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342667) (lf 972885278631592004) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9463472261) (lf 109960491499544) (lf 9463472261) (lf 9463472261)) (node (lf 132503030849709) (lf 1117012562409111580) (lf 132503030849709) (lf 132503030849709)) (node (lf 1062970472097464516) (lf 9150566955237920948296) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192107185) (lf 7969885233938512265236) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1204243) (lf 837769595577647158) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 136353133035596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775721031) (lf 9150666049822886068324) (lf 52232775721031) (lf 52232775721031)) (node (lf 2015470) (lf 855768597904474138) (lf 2015470) (lf 2015470))) (node (node (lf 981886983751221386) (lf 900814488306286616) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 6644359235) (lf 6863008549512073887796) (lf 6644359235) (lf 6644359235)) (node (lf 1802456) (lf 7305703361494888349704) (lf 1802456) (lf 1802456)) (node (lf 3260715) (lf 93465468338218) (lf 3260715) (lf 3260715))) (node (node (lf 90067113590792198824411146) (lf 1080992560946429976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646665) (lf 8855401025763917086774) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004680) (lf 738667311682322444) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3178841))) (node (node (node (lf 1237127) (lf 102263909990428) (lf 1237127) (lf 1237127)) (node (lf 12282388627) (lf 125355869110316) (lf 12282388627) (lf 12282388627)) (node (lf 7449862223) (lf 8043744298613848326220) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 7453223278585886048278) (lf 2007219) (lf 2007219))) (node (node (lf 46731190542357) (lf 1053944576715079738) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576115755) (lf 131956025983066) (lf 34638576115755) (lf 34638576115755)) (node (lf 1108003719927611542) (lf 1103492970520854566) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227913) (lf 828752498369429540) (lf 3227913) (lf 3227913))) (node (node (lf 11208532131) (lf 954863182198259736) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 7896107282434980642868) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 891787498379329544) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 972874283515314224) (lf 3522871) (lf 3522871))) (node (node (lf 26941055082509) (lf 1116987273641295900) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259970569) (lf 8412616119798322495546) (lf 57729259970569) (lf 57729259970569)) (node (lf 129207851638955) (lf 882782498147827724) (lf 129207851638955) (lf 129207851638955)) (lf 3375461)))) (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 8707709976289488437388) (lf 1080966172666970140) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99740291179273090748661770) (lf 9150620990736868098106) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110620845065368920025317422) (lf 7305604288900155785236) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1663115) (lf 15301959780) (lf 1663115) (lf 1663115)) (node (lf 9002857884217955877012) (lf 119858981978166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698586323) (lf 8855419056655101018196) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 855766399552307222) (lf 16712130791) (lf 16712130791))) (node (node (lf 118209782145171) (lf 1080983766665396314) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548461) (lf 7822239236948668891180) (lf 1548461) (lf 1548461)) (node (lf 136903762026697) (lf 7231790284410349322248) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227927) (lf 7969849215037097885734) (lf 3227927) (lf 3227927))) (node (node (lf 125905692565667) (lf 981896874993221656) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167502018) (lf 9150566944242804670516) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808365607) (lf 6789068428839538032652) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342661) (lf 909831584642318398) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452199) (lf 981901273039798300) (lf 11745452199) (lf 11745452199)) (node (lf 42336231399437) (lf 8634031099575349706824) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 7969822183543728963604) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433739) (lf 900818890580885556) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 117661166649416) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307530437) (lf 9150621006130030886998) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905708437720) (lf 7453223280784909303834) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10330573028832560988168) (lf 12214255640) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564857) (lf 7896161321232462676012) (lf 1564857) (lf 1564857)) (node (lf 14832853205) (lf 7453178234893030866952) (lf 14832853205) (lf 14832853205)) (node (lf 3522845) (lf 792726999885283370) (lf 3522845) (lf 3522845))) (node (node (lf 10847144912193109417990) (lf 1080981565829988376) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768159698950) (lf 8486403093894271664182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 675616916899020812) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178833) (lf 909835982688829510) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000375941) (lf 116557561364504) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 1117018059967332380) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 9150611991234194735176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175186096) (lf 909808495569223700) (lf 16175186096) (lf 16175186096))) (node (node (lf 10134659219) (lf 963870385144250422) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 128657088397396) (lf 1515577) (lf 1515577)) (node (lf 65427317907527) (lf 9150666053121420951658) (lf 65427317907527) (lf 65427317907527)) (node (lf 991345) (lf 909811792493494298) (lf 991345) (lf 991345))) (node (node (lf 1279038238836817932) (lf 1053936877918584856) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161584323) (lf 8412535051706494795828) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 7453313342881852227592) (lf 7181492323) (lf 7181492323)) (node (lf 3178801) (lf 7305766433879904206896) (lf 3178801) (lf 3178801))) (node (node (lf 129204227498147) (lf 13422362652) (lf 129204227498147) (lf 129204227498147)) (node (lf 40136939708425) (lf 8855419040162426601526) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 7453250294686092181516) (lf 61030076604459) (lf 61030076604459)) (lf 3359067))) (node (node (node (lf 79791760533807327459983364) (lf 116557561364508) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1482805) (lf 136350985551916) (lf 1482805) (lf 1482805)) (node (lf 62127843434573) (lf 9150566957436944203852) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859795) (lf 7969741119849947774998) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 963880280480464968) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1414164371814629418) (lf 131956697071716) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 48934106603545) (lf 1103492971728814136) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178765) (lf 972867686445547556) (lf 3178765) (lf 3178765))) (node (node (lf 11476983971) (lf 1116992771199516696) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 8855337974269622157364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603338648727339076) (lf 8781541966586139164680) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3440955) (lf 7453367412465659838520) (lf 3440955) (lf 3440955))) (node (node (lf 97318390292621) (lf 954862082686615580) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745161) (lf 9150485882748046737466) (lf 57730333745161) (lf 57730333745161)) (node (lf 1062978719843958954) (lf 909804095912099852) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3506533)))) (node (node (node (node (lf 1204357) (lf 3473779) (lf 1204357) (lf 1204357)) (node (lf 4228259887) (lf 963880277192015900) (lf 4228259887) (lf 4228259887)) (node (lf 129207314784459) (lf 7822338331533634011208) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192090855) (lf 7231862348601457147924) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 81000833945388945089052676) (lf 15704612970) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638441930791) (lf 131953610063926) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134467) (lf 8855473099850629562452) (lf 14430134467) (lf 14430134467)) (node (lf 2023639) (lf 882787995705966614) (lf 2023639) (lf 2023639))) (node (node (lf 117659959222406) (lf 1080992562758418538) (lf 117659959222406) (lf 117659959222406)) (node (lf 1432179320012783646) (lf 7379535393577343860780) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 52232909840411) (lf 7969660047360073564168) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408153) (lf 882796791798988838) (lf 3408153) (lf 3408153))) (node (node (lf 125905692565637) (lf 1117004865827602456) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 9150620987438333214772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798886) (lf 7453151215494289850380) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260743) (lf 1071961172301643838) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 9328361496) (lf 2483101701) (lf 2483101701)) (node (lf 16040452263) (lf 1080980466318344220) (lf 16040452263) (lf 16040452263)) (node (lf 1495237412451287052) (lf 8412679177889687191624) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974385) (lf 7305793440084505690132) (lf 1974385) (lf 1974385))) (node (node (lf 1695919) (lf 963869285632622644) (lf 1695919) (lf 1695919)) (node (lf 105015642841255) (lf 128656283091016) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510599237829) (lf 8855464095949909688410) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007277) (lf 747682206847385626) (lf 2007277) (lf 2007277))) (node (node (lf 32437673615379) (lf 14227767320) (lf 32437673615379) (lf 32437673615379)) (node (lf 1548465) (lf 8634040091381441675308) (lf 1548465) (lf 1548465)) (node (lf 14832804045) (lf 7231871349203642138632) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 855777394668585002) (lf 3211559) (lf 3211559))) (node (node (lf 1035923583015338118) (lf 1080983764853276696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023060679) (lf 8855355989767643299894) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642343) (lf 6493947545257412608012) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375445) (lf 108858631241798) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 128652189450264) (lf 13221666949) (lf 13221666949)) (node (lf 3959873587) (lf 98967589650476) (lf 3959873587) (lf 3959873587)) (node (lf 5436465223) (lf 8855491107652069310536) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 972858890352525332) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 1080963975187660854) (lf 10403111059) (lf 10403111059)) (node (lf 66524279119897) (lf 125358687682646) (lf 66524279119897) (lf 66524279119897)) (node (lf 119311441748119) (lf 1103492968776024076) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227907) (lf 84669375315994) (lf 3227907) (lf 3227907))) (node (node (lf 6375596059) (lf 900818886352863256) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 7822257255745224917044) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 7305766411889671651336) (lf 15369789635) (lf 15369789635)) (node (lf 3326257) (lf 891809488611885104) (lf 3326257) (lf 3326257))) (node (node (lf 8633859947400709554314) (lf 16643981340) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 9150611981338590085174) (lf 57730333745223) (lf 57730333745223)) (node (lf 1630363545428901930) (lf 792710507210866700) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3490139))) (node (node (node (lf 9195012228) (lf 128652189450268) (lf 9195012228) (lf 9195012228)) (node (lf 11363446580124630417428) (lf 112162266251316) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 101553901283135817486237712) (lf 9150621000632472748108) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2040053) (lf 7453250300183650320406) (lf 2040053) (lf 2040053))) (node (node (lf 98966046916740) (lf 963882479772155980) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015911276715) (lf 136354877866086) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426865737) (lf 134703731048522) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326221) (lf 6789194543922755797030) (lf 3326221) (lf 3326221))) (node (node (lf 15235113123) (lf 1026922976333217816) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 9150503893848021368884) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 972852292208951304) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162431) (lf 891813888269008952) (lf 3162431) (lf 3162431))) (node (node (lf 130303739125901) (lf 1080962874132037660) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502125705) (lf 8412670162993851039802) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726093) (lf 76972793921548) (lf 15906726093) (lf 15906726093)) (lf 3228009))))))
set_option maxRecDepth 524288 in
private def p29933 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x352c064812720c944ae11480692255437686e8744a2671b241a151319e2a3d646b08e911ee20874064912f824e44b60ad82a320c944ae0ae82f320aa0c8c3a088250f0544a633986d2a24f449473a82a11e114496154829f1d0d1ebe3c487ae8e4b20cc3925123a0aa072c80550bd803242f43a2512180660e7a88fc035073d44760b781a6a15b42b40ea4fdf812a3f7a041c06d00a6020a85cc547016a42e43f2511b819a118405a47078e0e02d288cc0531fdd445e0278fee8e5301a43945115804e008403f5111a2220462889c06f0236444600f807e810f0154043510f8c8e11fa886c4111571442e3cc86eaa213206c3fd5079a0f202d2883c22320a91eae41a87aaa20b025411780c08857025c215510380ca02d438088330dd601e40029056a0f702d483d8112885f025c217510180e208c406050ff87d211f287dc15d011643ea87ec2a920c943ee06a82a9214943e601d80a0a1ef429c3a650f388ba01941a590f2a1eb0194879c3dd07651b86064846b0b2a1b82382c705016943c63db847e8e0b1c1485380788e171c2c05a50efa14e1eea370c3e300ca1b82876c7010169415e82b81b2903720dc40d8666a1d701747fb50e980ca00fc03a50e785e60c72872d0a70eb5421e032804107de01da832c065210e1fa43a281b100260014832508780ca1bcc38d9086a0f341e40db478590261e12394c0d502b6023417982a90282433c83e8728a0d3006405a90690db9438e3f487508f2720943c950e182e2084a82cc0d720b11e8e3c487a2a1bf1e1c86ec7e90e59436e82090b2a0ef41dc05a50d982e2068a86bc703016941ae17980b520d6050286ac2350ca1434e03280c3013a01dc868d0a70df5433e06a8110a09701c482541cf811a073a3bac8370ee9433618d90a2a197204c3a750c980da4202863c7bd0f121bfa862c1d1013a430e3a887e90df943060488201213542fe85f80ed01e228f285fc9a901e624b285ec7e90dc542ee11881bca173204c383504b8462412a3ecc8370fb142de38480b48f8320dc3e050b584b609f2804c25b05f11d263a490090489425e0b6909720a942ce12d827aa16304f4851505980de4162857c28d0345428e12d90a2a15b02d4834874aa15720cc3a450a9904a1d02853c8250ddd428603490a0a14b019c05a907b0229428e13d903905f11dce41c8772a1071d2c8418246a14300f403a509f906a1be284ec579205b199c81687eea13701640515099811a01a40b6908b212f074484ac73f212720d43a55079a0f21d02848c069211541de38088330ded1b96048804f01451b6e39e87450db61b9437587a120ed1e7638280b48dc302d438087050db61b84375879d20ef41dc03c508f904a1e72846c7450fd21e82845c16d0365422658081cb155d421e03a80030221092612480b4a10b027412286f9210720d43ac508180a201fa83fc051010141f64128716a0f71c5c83cc8250e09092638482490ebb1b943ae5077800e0eca827c091209d1c4e4198712a0eb01d4828c0b520a21baa839c8130e55402e8058244a0c3418439e507182b60442837c8330e791c9e41a87268f3320cc3cc506d816a41ae3939069906a1c0a0a6c0930299419e06b81188e331c644098742a0cb044403a90638e26418641986eaa0bf20d4386502d907220627e9cfd3205a20220d6c095035941763728744a0b7013c03f4807906e201a82cc2b90231415e3a280b50dca1c220d6c23903c106960d280210359053e049814ea0ab05b40d8414f81be053a829c245016a1d5c828c8330e01413e02b80a2a09b01c411e904b82de06f2824c071047a05bc0df5047804600d40d150458126053a3b7c6270da11ba6374876ea07340e43b9417982f205ec33e5043827a054a820c8290ec720dc3b1503f8d0a0994149503d8d3619fc17386baa07701640d3476d90721db281cc8390ec140de24484b0a06b043c157481d903a199a399c7330f8720ac3e150338d2a1b42390c6950d7319fc35c46e78dce1c82818c6950d6d1dee3ef87ed0ef540be3df87d790721f5a35bc67f0d6d40b6415881ca0571efc3e5c8390f9540a6183830904e2077a810d0210cf9409e13e90258e661d964158764a04709440605021806200cc2b6501f8472077280ec23703bd406e2799019890e12ba80bc01f00660e6280ac307061602540b8823903bd07e60b881f903b9404e1948306a0230a2406d80fe89db0d6c276500f812e11c41ad842e98ff403c2dc85c518fd403e64285bb18f90f7e1ef8d7f07b635c21efd0031b060f7c6b7500d81fe00c40d4500b8e7a40264198756a00f0c4c185477f90661dfa802c3170d95400e1f883d91ae902060368080a0031e7c7ffc8130e313ff6188826705213fee05c80bd006d05ce0b981750cf93fe6039847107893fde14680fe9feb01cc35b86970d320f325a2c6050c1a2d127f9c0dd094d3fc629e84549fdf01b403f4fed80da10040404feb851a04223f1c8330fc53fa606b81009fcf14f422c46bd8a321af27f2c67f0d2a1aea7f1c47d0f3220cc3db44ed812e11c421344e989da19cc2744fe18342066401b4fdf847607827eec17703b9177e20885de8fe320dc3f84fdb8cda3f663068fd78a7a1b2a7eac4110a4d3f4e2aa86669fa3039c0a54fcf8cee19cc2d985af047e06f27e6c499093600da7e5c3ad07f1) (ReplayFast.packedGroup 6 0x78e04a81e2898f1a0c26343c780e60f1a08fc06f023d02160368084814b024405240a9812202a208ec06f0239046e037811a8b071a042c1458b8d02162a2c3c6810b0d1626340858889971a0c26544c58d061312264c68309910a4e342829285331a1414c42918d0a0a4235dc67f0d751c0e0498fd08297024c0a54149812605221e4c07307910f2e03983ca878b01cc1e247018d0a3ff237cc35b1ff11bbe02a8fec874f082436541918c9a3ca205ac191016a3c5479e816d1d9a022c7ac821d20ce38f41d38deb018a07ac021815121890e9e67d91308233057c7cb40b583221e0486780b51d8e3c0479a8ddb0116057411482f302da07543a887e90e5a1e1a05ac72b1d8a375c77e8d4b02ba022c8338e2b043e01bc08c811f0062007c01980b502d23b941d3812f1e92138c7a28f4b0dc23d321d3c1511dfa352c064808b007a034c85086ed106a1be4386809d01ea079c75540b5819201a40ae808b007a034c10f86ef025e3d242718f451e9611ac05a90570e021c0c41988350dd61b7403c83a700311bbe064806902ba022c01e80d3043e428437586ef0de220cc41288130e021b6439e875b0fa602d4888824a8e57087c046872b1d7a34dc6e3816d01921d060f587448e57419c10f806f02ba0bcc3958119043e0234179816d03aa1d2c41a87030e9a20943a086ef0dbe01a40ae8033019e1c248a180c9016a422c22d858d1c96054401e801900f20ebc1e783c71be5392e2c6845b1b3e00ec00c8079075e0f3c1e38e4aa287346c0a88d0a8e5702346e98e2503d6034c0a881d30e560502833c06f20cd44d60378119003e038406b830d16c9433e0c890cf226944ee2b48036a27317fc365513599e244c60378119003e028a88dc3dd1e8d444622d84cd00d201bc00c81b3075e16347a284e3078e1b5c7a483cf0a11433e8678190a1cf032485050cf80de046400f80e101ae0c345b290cea1bf059476d50cf99ce028a84dc5fb0cb1028e04880a50146425c3069099862e083a5b2c09105e60294051860d0a7a0c5c36586850d0619ac67285f7217e2d9284bc091014a028c30682091fad1e1e3c38ff780de04623c3c08b019e035c0a081511c591e0623c81908e9311847a347458e920742384c08d02ba0bcc86f814080ff013c037807e88f301bc888419188f21c2478a8f591d9a3cf488b8deb0322091e88c8ef083230874045816d03d607443a588350eb21d34412873b018a011484c8247032216e47cc47098e123b1c7808f351d06022c0ae82f3045205b415487868e13087c88b8ff70f023b1473f8dd701160574154847788ee1bf688c8ee488ef0314034816903de01140d887450e7a1fa441987090dfa1d5c05a80a1048e11dc7a34781843e02340b687811cce36c417981d50e9620d43ac81eb018a09123c0c16d011a087c0b082a9212e371c0f581d10e9620d43c08320a12f0aa40b0816d011a087c17987869fef087c0368efd1d7a39d46e9808d02ba0bcc06a81eb03a61d443f4872d028205448408e248e2f1834227454182ba01a415490ce88f311e42a08f151eb23b3479e8d611d2244c40ad816d011608740348717024238f482781e71f2e07443a588350e06446c7c9471781aa056c064816d011608740349097213207442c6874d0e96209441a86ef0e2e1c0c85090e900ea01f408980b51c7a3bc401c83cf0752116c7fb8f8d004a00cc1e350978122079c0f4909b1de1150623c85411e023bf46a18ebd05e60574046821f212e432e04681d503a605ac0f38ee3212b016482ac09101453aae13b81a28a8311e403482290a820aa47338e831cfe022c0ae82f302da07543a588350e063aac88d8ea68a8308a403485411a6e3b1c7628e67019202340b6816120aa41943a08121104a38643a6904f03ce07422a0c22901160574865815d0452024479a8e7f1a9633c4064913520ca3ce409481211e9238ac02b904f014a18342a686cb089e0a2c260810888f311e42a090951e023bf46a18ebd1ba6087c04682f302ba07ac0e990978e9620d43818f2d00ca087c88d8f28a12b0aa489c8e668a8311e484b8479212a022c0ae85411e023bf46e9821f05e607ac3c181d28a8305740458069045215046a88f351d06376c179816d01aa030c01d81d50e9a1d2c41288350dbe1c5c3a08703003204540dc80b5068a0ebc266858d08b63d741e6c07307991506114815d01161504865c2f302da1e1e0ea87838e9620d43c083228a8339fc6a580c91e960354114806902ba022c19087830f0e20943f487170e1204542a080b488f33c547ac8ecd1e7a35847488deb00d20874045816d0192056c01d81eb03a21d343a58825106a1bbc381875900f202d412384791f25425689d9095212f3af47638dc71d8a01a4114808903d6425a84ad13b01160574865815d011608a484a8f351d060bcc0b680d5028a437e39581d4a12b08a40ae90df019244ac84a90650252439a8a0c24b227f17047a650e79e922a5c2a6852ea1bf05740458d4b1a5a0bcc87380d521be051284ac22900d2022c73f8db105e641540f5909503a544f631086d4a27744ec75e82a91ccd44ee045815d2272432e7808efd1cea374c10f82f301aa07ac0a281d30e57432c3955139811608a41548e831a5a39fc6d880c905e605b40f5874903a944de3f48786a26b08a40ae912b1cfe)) (q (ReplayFast.packedGroup 6 0x82482a4ff982be3fd623590b69fbb0a8c3c3cb450e321e1a7acd0a700f91d6e10d808d048a1d143ad8005214e01d2725cf2907ea3cba677c3530739205e379875d0489204e0b5803f03a243dc03a4359808a05ac04e90c303a1064604681e906b1002e00c81911ba603140f5821b011a204c77188171c4a0544021809d0df61bdc85390ab03a2002c88c8d4300ea04b4090812f1e1239d479582b9023e138c7968f2302be11ac3d448179ba60cdc78490c91a86204c771805d007603140f5821b048a1d6c85380750266049c7958e7501ae3fa4286811a902703140f5808d06b305ac3a2435786b20d5c33e43a784160e9a39dc07520c61e1a0c8d1171a8633bc3c1873b1e1200f4064812d00ea1bcc3ae821b049606447974783866e006239dcfeb1c4911de34f86ce874b1db43b041d3843607a402480b582d609e40e8818f0e761d3200cc0b50536074c00c8f58836f05441694119843a031402281ef1c95006605a81d3074a3b1408c8dd7018a3cf40ae808b043a01a414d83a9102e3cf46eb80191a9611dc79c803b018a087414d81b1036e059c0b48ee50e56392c0f387831c56035c02e811b0d4e0b3414481a28f0703140ae808b043a01a4096881320a2439a395c1511c56035c3958783023511de062815d011608740348477102f41743a490b688ef087414d81b1036e059c0b48ee508ee00ec062821d0536392c0f38fdd102e38aa7eec03b018a0574045821d00d2204c3ce90b7214e1d748a08078902700ec062821d02ba204c190c6eb0efe0c82409c07900ea3f740978f4888ef05448018e2a87531bf4062821d02d207bc80581b080333cf41658e7f0536022c0ae80c5043a3fe414d80c5043a057404580d508ee352c83281211c5600ec00c81691dca04a47a4858d018a0a6c875881300661d24289850d079242947a584d91e89006603481b10e8641747ff86f3216e045422d84cd00f200641e783a9068a0f147a24477843a11da1d2c1d3043a046405a829b02da3fd46e381eb074a0742801c0d721d53ff68548b449feb05b410e83a503aa074417981eb1bd504660e980b5053604647accf591d8e3cd411282f302da3fb60ea83a58e9a42a40d84119a22e074c05a81191d8a352c10e80c91fda3cf40ae808b19e201a414d8feb1c56034c01e83a502d23b947fa8ff98e9220da7fac05901921d243ce870b214e1ef403c913f0492079c053843109023d1a3a4c7491e953f7622d858d079e0eac7a284e307950e966788feb1c5600f4064821d00d206c439f905d0de642dc22d8ff5025e01e436e8f49079e0d141d28fdd1e893fd60648cf100ea00e40514fed9e7a0574678829b1cfe41940908e2b1fd7015c051411983a6445c08c80b48f071a9c166411982da023410e806905361e0c6b08ecd01922d1439f905d2152424c37981d103ce413c71e80d3007a439c36e8079024204bc7488f951fd604643ce4feb879e0d1422d83a51f1a3f7627183c48f070a6c0b6808d043a01a45a2873f2152424c0ea82f31a6e03243c190df0f391e0e76b84611db51c263c181d485a7034c38442cb859619d41694fd1a11a0eca0e9c0b505363af478a8efd1e020bcc112815d1fa2374c0f5878303a53f4678a8efd016a0a6c75e815d05e608943c190ca9d5701a4891474584361d12725c089210920e60349056906f01a483c46e1843a1b8236dc06b0db51c261128708906b032c87f4833843e092a2a5c46f0a9520ae11490fa904b022486948238cfe3fd2410c05d2019207e22f90f4903b022487c481780ba42ba40ac3f32005204e02e8fea8d7b19fc35e407980ca01e203ac06500e901ee032807a80ef019403b407d80ca01f20a0c08b028106c603481b08143022405041d1811a07420a1c08b028505160458144876701ac1d9409d8112027220bc08f082d0ec603583b0876f01ac1db43b580d60ed20dac069036906e603481b8836701a40d941b780d206da08ac0670229044e03381128223019c0884415811e105220cc08f0831027e044809e83ab02340ea441b811e106a0e9c08d03a5202e03790808fff20ac40e47f390561fca3d8c8370f611cc641b87308dbf209436f47ed904a1ffa3e8c8250fa11cee412873a8e1f209438747a9906643b236cc8330db11e2e41987a88efb1e2c3be476b8f161daa3aac78b0ea91cde3c587368e471e2c39147df8fda1f7a3e3c7ed0f8d1ed63f687b48e6b1fb439a4351902e0d42402c81710151ff640b87fc8f67205c3d947a7902e1e9a3fac8170fe91b8e41c86e2900720e440247898f12200a3f5c7890fd51f563c487d48f7b1e243de47978f121e5a3f4c7e9102920063f488008fcb204c3f247d390261f4a3b8c8130ee11b7641a86dc8f2320d43c84739906a1ce2333c8230ccd206641086668f1b207c33346e39032199a1a8c78d06a1006637180188dbf1b7c00c46dd8dba006236cc6d9003133ee179815d044a0c725a2c069220d1e1e06a806720e11e0602e80fe8ea301c485d474b812a407239ec095203d1cb63048b448e57017480841f9812a07e2213c097084d029e04880a68b0b1a042c242958d0a0a5214bc685052d06f603881bc8853025c214442d812e10b20e2c0710389070603881c0837f01c40df41c380e2070a0f2c09503c9077604a81dc83bf02540ef41e1812a0782386c0951fb9) (ReplayFast.packedGroup 6 0xa7c71944df89be004c111816d011a01a46a88d611a160bcc0ae809103aa1d34849907d21ae150422d8d2d1bb701bc0604d518026088c0b6808d00d2002c03691171bd60bcc0ae81d52126435c22d80c110960cfc1844cf582ba056c74844df89be004a3bfd07d0a81137e005822302da09341a084df1bd63794384c2f302ba0a7c38444df8dca35846ab829f2255004e005833900250066113879c802700646a18efd1e2a137c6e980c30efe00ec75e80130dd6392c03b4cf18f0a1d023bfcebd1dfa00646a184df1ba6030c01d800b00ea05447128f150dd61dfc3a0c34119f60a6c833912680270bcc112872521561d0400981d48f070d04005474587c63cba3a0c2f302ba050226fc00b00323bf475e84df0dc30ce478a44df9a864304771803f044a0bcc865874d214e01d41d4c0cb1e510d16080810901b60a42152c34707610a7602183a88233188c060407f899a046a00ccebd00da432482d8e251ba60544491400b80321e0c0058f011d8e3cd467a8f5300d2088c045807f023235440998127025a3d947418e2d1fd6419c06b8ddb0536046c0618b451ece138c82e815f1fea3d7208ccf531e02046414e84de82333c0479a8f53053a376c780822302310a760278081012201b479a816d0116088c0348cf51fd638b406981311eca1bbc1ff8f5b1ed23d741a3804b0e82420a03fc00b1d8e3c043c18f53003201fc6a88f351fba3a0c14e82a502da022c11180690dc2376c01d80750dd61bb483790ab213e417c5a281d1053607b48338ee91c5a034c0a886d901ee027c1a284a908620d9c7ad806107311b86037816d044601a47b380910116057c370845b08de1d12370d0d70f52424c37581d100ea079c01e904f1c590a7614e82a581963d8a14ec3cf1fba3a0c037816d0116088c034807d0dd61bb4837909f20be2d14848829b054a0a748338e2d01a600f436c85590dc2376c0a880f7013e122c1b3878d06a216547b446e181221d047b44191823600cc1e2407f8016064403f84df9bb6031c7b143a983da02d20c8c00b1e6a3c04763822300fe376c08ccfef00a2014c7168ee902a20d6203fc00b1e6a1e0c7a98f011d8e3f7403f8e828147012413c80f480171e0c00581911d8a3ce404580a30232352c0998127025a3d2473f8e2b01ae1b8408d41198232031410441199d8a445c6eb83a902b604621d4cdd71e723b1426f81199cfe0ea414d90671c56054408c86fc89bf022c10e80690256048c7a48e2b0dde41fc7a08f4d079e0ffc7a38f450872137a104d1171bad028e0c880a3018a03246eb91171a95028e00581911d8a08240518dd719e2057c7a54cf180d208740458d4b007601d437587498e921ea2673c5951e99028e0c8800b1d8a1e0c10480a281f30d443c640a39e72352c07c8cf101450dae2ae85f681f3022c034803900ae016402d80751c563b947a086ed01a605a413c905f0e721b7407c836b032508263c181911e723b1488b8dd71fde00e402880531c563b94069815103de09e404e80f50e1e1bea0c8c00b02da06440f580c52005064600587830322371c764820919ce08747f58e19025a04c469b8ed9009e020437783ff079e3b4476b8edd1daa117c7e842098322371c6738feb0322371c00587831d92445c69b901d1d6e082402c816d043a386487386eb20de42ac5a281d105360a8c0f390791ccd3dae8388b4489bf193422f84de86b307b41ac4dfd84b60bda6fdc439013d1b862718f4b1e8a057c3708f4c9bf30e743048ff080173af40058efc9b9b0d4c1cc4ceb806a0e6a66fc67f0d95336e26c81148e8b03041208f6a8e83164c2ca8f6b20ae3d7226fc7a921e10b1e3be8666858312b407b421186a60f320c8c19119b6002c00c8211019205b4034821b011a1d0416082c71bca04cc0938df91b62419c06b829b02362d142718dfb20ba3fe46f942c782da01a404690591b62056c6fb8dfb08c242dc383905d0fca06c40878548858305b43a08cdf019240746e6805d066e418c83380d7058e0b0414d811b168a4174379807500fa01041e78ded06ae1d146fc84df098219f42bf839c8e8b0fdc6fe42118032064466d800b02da1d046cf821105362d1482e86f321ce1d1409082b91b610846005816d19b600643a0819104220cdc3a247418192086c04687408e8b367c0968de4842300640058337019205b404683330e8a08440f381eb20c63fdc018801f19d533de0af905d1fe93396266858d0799074e29f86ca8323336c064800b02da023400c81d3066e40440648ce5025a33dc0c8908d1dd933960648ce503223884846c059212d422e8538078a10b11d43adc353078d074e0e980590eb6079c82a50799fee00c4675c0e10526068a3adc0c90eb5074e19b901d02da086c6758eed1fd6074c71090e70dd641bc0d8829b22614076064821b03d2204a7fec6e30ec1336e0058cdb1ffa03340628df69ffb05b4046901d20f2342a7e8c3470b2a3f448484d3b9ffa1d3266dccdb019a445c6bc4cdba22e336c0c88d3b00b2028a841d0bd212142061a383b283a73f7473781d31c1541e60f58744a0e31d0c3b882e0a03b446480e50639bca3f746d850578482407e23a80c0a03b05b4108c08d03221d140f58dcc841b0844363820ca023413c0f38744a01b086c84181d0a017068c0ba85f6a00702343a2420980b2))) (q (q (ReplayFast.packedGroup 6 0x446c06180790dd61e6467383b4816b3d1c05a80c7041102d67628f47011601a488b8fef1bae0ce401c805507563cf47a0822902ba10e404f87490ded0126009800b009202d407c80cb01863b5c6fb820506720a72102ccff05c23a9c09081291ca63f048278207040a153436542e19dae088c19b82e11f250a767c187091f2503e607c829d219234da14ec5a701f31e0c024822301f234dc70c8ec922320a7207cc00b067201243c182230dfa446407c80490f06445c37e45a78092002c1a0833921921bf21b3c56b22750c7e18f846108d63ed218fcfc308be3eda18ec5a10b4e19f20dbc785063d02d60db80490026002c05a831d1c32088c034808d06720d047668ec90266049c14f8ed91cce2d1406b905d02363b6c86f84e3216e11ac76a431d825a0d9a05ac00b036e012400980b5044605b4034808d06720d046788f710266049c7ca8e9101ae419c08d829b09c63e5c5a28cf71f19080619f8341209e015c1038201014a0d1429f8683064102d619c834104461ca405a83410e5205b411182f303aa1d3c3c2815d067e0c74184829b224a3fdc00f8b648e533dc40968e3c8e13088c0b687088dc31a8436741b780160124111816d036e43243708d368dfb355c111816d0e123582370c33919e235820dbc00b009205b403481b70dc234dc6bd833902be11840518d608dc3002c0248341044644643708e191d920a7675b829d222e371a370c00b00920d0488c91170672088c07c41b782da35e476b8e53222e0ce46fb81b71f250ea61af835d0cf901260248d430752002c0248d4300261bf471287831e1204cc0938f2b1cea035c08d84e31e461d1400980491a861e0c78481331e56049c73a800b0dfa389406b8f2d0236138c791846b1d7a057c26680650dc2023411280a30e16005c3d183b08dfb04b41a08f088ab30234112906a8147023411282f321590126864800b22323b8c7128ebd02d6445c6e981b70dc1004e05180130092352c0658f468a8341840d9448b846a1b52169c2c705ed012600980a3222e375c0638f468027028c02480cb00263b5a056c2a901a22d1438c81108027002c19c80a30092032c056801305a6002a190c33f0d950b860b682f3226a075414d8d3a85a705b47c982f303aa1d348548b45053e0d047c140498146012469b91171b8e031c76b404980160ce4024800b002605b405180ad068243241904049802605b400580a3015a01241698783222e446407cc0b51c7a37ac7b8829d1de102d60b682f3016a03e2169cd6105a6346a024c341091644641a0848b1aa20b8402491171d0637aa245c16d064335843848d56816b0a7c7f6404982da1ca4190906300921b940f381d1016a1d347b8877f1d0d0c866b08d2d05521e1a170c7411a3509e631586ce8147002c19c827901463b14009800b1e7a08a43c18f39053e44b42458e7f1dca0c84715805d0a82375c01d855900ea1bac37686f120de427c3b881b1013a059c0f381a304ee0b82190c229053e057401e832100e9156639590668a8308a414f848b21823b92245c16921d241840d8427980160ce413c43ab82a24324715435184ca0a4213cc0a31e7a002c6a58ec500260d0479c86fd053e08a40b481b10e863ffc3b8854105c239fc13c880b1c55028e00583390145091e0158ff68147091c051800b00260d441d58ecc875f00c407f43ab9b8e00ec03a86eb20de2d1414f836786823b2219dc33b0d950d46766822302da0d04764829f168a1cfc82e90930de6074403a81e7007a413c70c41f38d3e1b4a0a1c03b07d210e403b813fa1a2027a09dc6f502171ef424140f99cde3792051c2470026088c0b6808d00d2002c67a810b01f205740518deb007601d437586ed20de42ac84f905f168a42440ea829b0d220bd409d813f20ce027c36c8e3d0ab203dc24583670f1a0d442ca8f9881470574111816d011a01a412180991026413c71e80d3007a01d437586ed20de42ac36c905f168a42440ea81d10ab21a4417a813b01ee122c37186670ea61ba415780a303e503e60058013048e33d4111816d011a01a40a183ab03aa0bcc17a8deb007601d437586ed20de1ea484f905f168a424414d869101f2419c71e40f98e4a03e21d5c223011a01a43a69093214e42a486b807500fa424422d804100760f3c1d5858d1bda1d6c6f941438016004c123814319ea088c40983ae892717fc2fb43af812201bc111808d00d2413c71e803d00ea1bac3d4845b018208d47cd846f1f2d050e111816d011a01a417981d50e9a424c86090a72152435c874807500fa424422d8041079e0eac2c68ef30eb63bd207cc0d302a21b640a1809f01ee15641d7849306ce03e2741c16d22560a7c14d8de520ce39be0db8e3299eb33d47378e9122560d048924e6f844644b483282a906823dc2409c1e70402204c778424780160ce41234e4b8c6a1b3a716c01f1fdd38862ae85828e5339bc7ee8eec89bf17ec1acc6210be9091e009800b048e3b3469b822302da445c6e3911906823adc76481ed03a20a7c69d42478026002c26f822302da35441238d6105e605740db872903aa346c696874f20ce1e1414d8322848f088c1ac824702da06dc88c90c91c41354604c822302da05443a08d61228633c617981d519e21d3a3a0c741219238f23a0c22302da0bcc0ae81d50e9e1e141a08741063a) (ReplayFast.packedGroup 6 0x220448f890d122e241405a813d01360e7c48d8dc586e6371284bc3590d3142361ac889ea1070dcc835c8191fdb1f1c25747498c061b2a157c2af11521d247f68884a023181445f4fed9c22215a761c51309893ac62bc8e138fea1d9a708c31701220254129900c9b870964076827c9b7f096413e47498e92223246bc53b0a1a38aa467c61b0fd242da435c1891b711d26123874910d6219c19b8dbf027a14d444a486b868221aa44ec8970b762272460cdab1b760aa46e1486b83961d2415788a9005a079c04b801d012a21ac4608eb1034e02d444f486b83961b140f38097012a024c46b88cf0bee0d6433b853310d614f443a48d7812e007404a802d034e02d4467c5350d311d2612382af1152079c00e802d06820cdc46b8dbf039623047588749119d36fe05b802d037a02540498e611d723b0c154888a91af025c0498867027a14bc44a48cf867a1b2c04b801d012a00b40d380b50c061b5c48f487590ea04f448048c18122024c0f681e91b7d22fe04b809108a922f62aa857890df072c709486b912a21ac36b888090d7024404a8093027a026c7588dbf03d236f242bc6d711491a667f6887e8a4710442ed42e18822148a157c2af10ce0ba442180ed110d0abe170802b003a0ba407f82d7048e0254049885710da21bc41f886b04be09f43b0876d0a2a0abc43c86990d6d0abe12f82ae916b025c04985372021215e446888b05c200ac00e82e901fe3b3c45f42e185d20b5c4238e11119e22d446a825b04fa1da439a87c710da212404b809302a604f446c853505c214c446b848520d5211e46088bd108e03cc42b48bd81de03b445e48c1907e21ac0788876855f1a4c08788c1055d3846433888d0056007417480ff20f622fe12382d705d202dc01681bd2106168412f8095012622fc13e8761211a230408782a9121e04f470848c19c0a0bcc70148bf8126230445f813d021e380a846c25f0eda1dcc17c813d121e40d63499034a107097c049884710b609f409e87611c0638443b982a905f141ee04b809320f314d42975071890e41ae27b84b0a0cb2464831c097012614ba830c693021e13dc07784db205740ac258505b8aaa072c82cc4110bc1415e258901d84fa3ace3b587c89d63024404a80931b723ac40f58eb2a023125c298500f862e024400e8095005a40143a48214a01b181c109500383960bec2ee8ff9900a1de27fac7f50aed1d4e23287529fdb04f448a4359812e02541ac4fdd8b8a22927e8c01d005a069a7e0cfc111151ba637488309f871a147124fc185b6221a7dbc6990d753ed611b8177037d12ee7cd816f0ea21a9411881a704aa068c301855b0b060ce419f8265064219f414982cf09763fa27cdc2311f252b165698ac506de2ad27cbc17d02fe19f27cac08d043642da7c9c16f037d3e36214842f0a7204227b8c22902ca1e720fbc1f7014d111629e84450d953da623a83ca9ecf08bc0fa8f6582e207727abc341066e3d5a7b1cde9008638ea7aec5c90b8a316a7adc5bf0b8616ec62a4f538aaa15ea7a6c4350866366a7a5c7c310113d166d181291b153d062fc85ff084d168634c85110d6d0ace23a86ce855b0ab432f82b286bf0d7c36785a1078d004e2eb80129e7b01740824f398b56071279ad0d101390b0602582c09e5f175c30c4f2d812a08e40604f2ba01e13b4794c5ff0be53c8e033907a9e2b07ac0b681ce9e03018401b4efd8aca3bd6352867c83a3086c0b581e903a13bce236859107653bc6323824a9d9311c47644eed86061cf2774c32504da0c12772cf0d054239da771c5530af13b762a9909c9db714ec3654ed98a761312084c49d0a59040e084801f02053b5e39981569dab19dc2c14ed1892e1312767c5151cfd3b362fd86ca9d930d6c1e34ec78c161b2a762c5770fe6202275ec2810cc615ea75bc6030cb10e862b081970b090e5e1cb802307413a561aa83989d231adc33885849d0f1dac13d4e838cf2162273fc537092e131a73ac267061539be3e087f10aee19842574e67892e1322731c38f099138f61c484ca9c5712542634e25862a1b2a14ac265052937de18a82929be70e3c2c44deda07242d26f5c7c30eed37762ae85f09ba714e420f852a9b8f158401b47b98f221ee26bdc5610abe00da6b0c4970a55093e12780c09aaf0c4c3654d518c5a03026a5c2410c79350e0ec85f29a6f15742c24d2d84b60bea68dc23b19ff05c40ef472986521b4a37ec729224e1bf478a4cf78aaa178267ac607200933c6244852699cf01a43d0908f20ba1e7400781b296cb02440604813803e068a405c35307f60f122cfd1090b3d1e1e02d80a48f0710ac21783551fcd1dfe3c1815b0efd1e0e3c18e6302c63b3a3c1c16102ba0594735477f82be057474a4771a13e1e6a3adc0cb018603246ee475386960f8c3a7c3b3221601e23a6c7130ded1d26342868103511d1602080c907de01e23a0c5630be11cae02780a48e53449c748470981be3fda37ec2a905463dc22e8c49d0a55169e06f8148875719042c8861686d71a7c36842e1893a14d4295429d81b20522104c1a5034e09a41494205818e011c21c80a081f30fc435885d0816b17f41b5404982920534073852a802707a40b5900c8017002c00980491dfa02d46a583411e7204cc093812d1e9239fc71580d7023613342718f4b1e8a11ac1008dd70076)) (q (ReplayFast.packedGroup 6 0x1b8c41350a187aa359a84bc55b0b09422e012801b020141d63069004a0cb00ec83a4e638a7e398a831c41f0be14186014801b0c0a180c1cd45b58d3a16d282bc34b08294046039806d1aaa0f6c6ae474f802e00143a7500b80e601bc0368d3307b634aa7fec2a311113ede30185829e83154c2bb47718ee2027a34dc69b05ce1ae275ac3dd07b6361a172c69b05ca3ad2774cffd04f53b2e4228ee28e3306e438c81149d8b04b40908e889d831d8c13e45b580e601c431385b49d7f0f8c7564eb981e242d43b487c720e1217675990b485ab09b416a485990ba21341d688589d07182c0ce8e8305213ad6038806f04ca0b4274cc07300e23a562ad85b2836b01c4037832b0595064e0b4879b0f421ce482e8801032606d416d85ce9d1f3fbc01081bc800f1bc43cf83dd0762001c03b4e87843a20e236dc6db03653a160f281df04da39f618983069cf7138c08d4e6b868e0f4c1d84e6982d2389611581b29c1711f484587ba9c1311d41e34e05888e380e1aa84269bf31a843684dd582f206f26e2c51f02890c8e0b2822d0645370619b833d060936f61b1867c9b77036c010826901fd36ce11181b89b5f058408a45d18a7210742e84d25872a01742c44d2388e617a41b184289a2714342a74a39900a176a3eec8050fb924ae401876091bf1a24345868d0dae237c4818bce91c70c3c77448df83e611dc120890317c2238c46f8639018115c63b0876b0dc620c42b886b292432484689892b01e228e2689c0ed01e62692490c96713fa03bc5c2491f80e206fc01680c09237026c43f4919861e1b2a48bc627122b1a74367490f892a1a9c33e427f86e212d43e287c90fea1dac2bd866304fd24261b889058aaa15da32ec65d0cbe415a481c6a112030cac36948ff893a14ac76484ee91e3156c2c148e5887623763da87f6916b16142c180611d2922c635384e6915f155476285da915b09ac07d8296914b15543f788030bb5225630985570bb5220e1be838d006d21fe0ac8733096521ee00f912090f3016c05348779a7a3c141eb8f0690db0abc43686b90d2a21b60058e11114a1b5c45448698aaa15e4422ce870ff1150604880950c16067410a43598a8201e2005c00b1119091e79d8de903d63d5205bce991d1e0a7c73d400b855e091c1ac80b710ea002c4578fe510d2025c015801d0126145408088ad108a121c077810f20c2380c705851f0a9a14bc458400b855e21d4123800b10f221b443f81cb1fca00ac00e80950a2a1464080883f0102043c7028e7d025a3492436c87510f2025c017802b003a025405a869510f61aec28a851910ee040441f887301020e7408783711c1234a40968e8480170abc4368875048e220c28e813d1fca024c0488dbb0136025428a85190a9a225400588b5120623fc42981cb021e398245ac097012200bc00e8df908a1002e00e8081012e00bc04a80930baa02d4850800b073a23fc429810f1169220e157886d10ea025c04a809311b6220c0e5800b11ba1a5435d85150a32025c04a80b5048e0244017801d073a239429e8535121e240442d810f115523968508247012200ac00e810120c6243c484890110b6026c077810f1b15237604b809320f22452441c8830d2a153435d48db8636234e34a86d2910721d412f82f70eee1f0c34a90630d76243c28a890910b602e60779070816f0d6405c82af048e22cc44188d30a7a41944598883016e02540168093027a236449081cb1d82398415181bd1d71236629e90a091a7091c05b8097012202540168093120e026c46981cb124241ec48c813d1b76071446ac5630c5e17e2469c091012a024c6de813d20f62462463c31b0edf1a743b748bb862a0a4245ac091012622ac48088f10a3e348c73483e91cc922ae4558db3086636ba455c435086e3a7a44acecb1cd60a8c75f486d816e00b40de4359817223941578247112a0d64424c5151fc90d66436813d1156025c048802f003a025404988d506b214f4469809b1b7a072c46e80b511b60e7c6e2435991aa21b409e867f115600ac00e809306b21a5435d85191092040404080ef1a26049c70148758a223eda05cc885017221b443a8895a0f6236243ac13d0122025404986d711c6423446e81cb1b7a026c46986998a7a40421acc0970122007404a80931d8237040e5809b03da23744698eb50bfe389480540b9848e0abc44280b910ce22d434186990a760d643654699916a215c2fd86050d310d663638315112a1b5c048809310ea22ec80883590136425c7e08dc086b30d6448148bb812e024400e80950126245c466891f027a0b6c8058dc103da3ad243ac6d7012a024c43a8917119a04f416d8ec090eb404443a82db211a231a43ac091012a024c7608dd5013621d244ac6d7012a024c0e5889511760b6c760813d10ea404448b48bb919a404445d40b9910a246c43382af048e418c05c86d72022229205cc6d7017202dc04b8091005e025401680932156241448b809b027a36f46dd81cb038a247c31785631e8217d2855d08d0d332244855869903962252855c0b7012200b4049809b037a36ea850c097012217fc22a509d8c221b52846c5fb06b1246e44285350a7a246c43381cb1122225604b8091012a026c6eb84111129246e442853d0a6a1b1448d4dbb9b8236ac1518dba9237025c048802f003a025404986d7211a) (ReplayFast.packedGroup 6 0x2072743c30f202535ce1338d729bbb17f46ee41f9847207e22a0c3190a811c3611b870c9d07077c11d822f0cad389633a830483e306240f84e0f8a26153a6d9c16f0379360628c90309af303c48384d779162419a6b9c311060935c611881c29adf00c400f81a89adb05bc0e04d5f8cf216ca6a7c55d0bfa16126a4c26706220c1a3a7c473047617b431e46db8e9e1b6a6a3c16d1b6535062438d4109ea40aa6a2c3731ea5350627a848709b9344629d84c6826304c46884d0f938e26741b989aa9227171c4894b458b8e17042e58cc893d30f7416a43df958616fc55e434d869a0f7a0fac30b03ea405240ac34d1b0620546c249e796e630cc0798a22869b432c1a649e59576244e2e58af892230dcc1b88ab2921716e42e385c518b923f662b8f5b18a101d601d807490fb01447f4486593ca27a41b989e690c305c40d348598a6a125c29648558cfa0d5c41ec567006d1d2e0bb874a80eb030c79a80748dbb01341f3857506ed1ad618c8e828bcb076410745b5846206fa2a2c05b20a90f4e68f81271c1d0a9e1f28439018e117c1a382a71fc639aa19dc7bb08f90a9e1f28439008e031c27b83750f7211f2086c59b1c49018e037806d00c604348058d2e821b0434031806f07ba3afa031c10d054e0f5c1ee83e300c63eb2155c53f09910a9e0318fea817b1224257406380c62d1442a810d055602f409083cf054e14546bc80eb00da0cec83088d71222360219dc3cf2176048415384bf21d50a9e014801b073a0a9c2ad8e9921ce1ad428d42a780e201b46bc82a70b2a3512153c90b01de21f205ecb45017a145442a8b45017a1ad41e7810d0052006c1ce8e990a22216205ec3cf0bca42ec42a8865054e42b436b80bd10c10a9e08682ab01d60f3c46b88590b6a0f4a05ec33b0cb102ee0b48e8680c7018c5a283cf021a0f6c1ee90bb00da20f46874063821a0aac068885501d6010c6a080bd11ae018c1ed83dd00da35f475a843509b223f2031c0c7013202241ed845f07ba02ec038806d00c6009c7f8860d0bfe077c6a38d7d1a9a3ad41a582230dba058c86b40bd8556043442a8b451a82031c04483db08be0f741e790bb09e203ac05e807100da018c01488d70a2a351c75a816309b2244c1538d891a92109c214851d0bda15146a687e504461c1a6a0c3cf217600a404c8d4100360e646a4c33d088935061e790ad0052006c7f8839883f30bf40fc41cf839e438c7ca4d3587ae3eb266cc4a70cf92d167d1810c90ab0aac420806d021a01bc42a8d2707ba3b1242ac06d10820aac09090111ab120ae0b184d902250436086807310563dfc1fa8f7c90a339fc1cc482b855620ac086483d80364154052854d10771134802482b868220ac0908337105601cc038883b1e4e3eec7b08f91043a032c862483b80e601c41fa8f251ebe3e3c10e80c9218920ae039806f1d460fd47524759843a431216acfa107d20fbc7dd410d80e601b41558d55021a0b5236ec08d02da1b7216ac07300da01bc69580d100e201cc0368d4100de34ac0128d7306820cdc0b18d4f1abe35bc10e80cd0552118441590a51a6a20ec41e82d50291043603680731ade043440a8d708bcb00a400d853b0eb1043603680731ade0aac0378d2b01a2355466c83cf0052006c428810f021a15346b9833d0d961794306860b07363faa2f2c46100e201cc0368d4110aa179410e82291ead1796876807100e601b46a080bb00c6009c383879d20e61e148548b451a9207740ef82ed0bce17946b68d771b8a0c8c69a83031abd43b605d807300da009c046808f1a9235b42f381de90ab01cc03680cd0682353a428c06d00e635542a688550a2a0cf4428485580e601b46aa8cd910ca2154875c33d0d9521561e7807300da21546b186d720c2218242ac3651fd52146036807319b20f3c428853d1fd642b4365485190aa0f3c039806d0052006c428839906da358a727c67709910aae72782ab1fd701cc0368feb1ac635bc1f38d749fd701b47f590a11ad53fae1ea83d11af10806100904f03fe3faa874c3e71add439e03980710d4616ca857c3d11a5d42861ed90a09a7f350469f83d51a8d393e85783ef07d2393c0398fbaa1bf07bc05050af9c9e0aac0398fa1a15e3e82845c60311e1393e1f183dd07ae0aac7d64e4d8a8a1fac38e43d38dae2182155c3d321160aac7268e4f07c6396a727c06d1a393936155806d07ba0f6c69042ab80e601b472782ab1c99393e84583d29c7f1f243b582829a331c743f5854887c3237c35943d38a9e0f3c0148025003614f429d839907a6040472743d3804a006c080807300da0f4c68c83ed1c7d0f4e1f083d31a2d393e039806d1a3e393c1eb8e44a18714ec0804fa380e601b486590c29223136448885cb12250d3e1a78fa307ee3e921a7c3ed069d434e1eb83e307c23eba868c16d1071433e709857ca1970f841f183dd1f8d42461119090a18b058487e50c387be3614039806d07be0f646c147598a7a0e6239cc7390eb13ee67dc8d70a17b18bc36850bb8052006c3418681073935e60368d829a1b35e421b8d0ca15f0fd47d250ad8052006c1ce86090731422e260908a9f7335a41ea8d84869f0fbc7de42d58d4e0b521a6c34d07e60fd47de434d9f720fdc7dd42ab9a320fd472842a78b3608ac3ce908f076e00541a7834d214a0aac15390ab8d66)))) (q (q (q (ReplayFast.packedGroup 6 0x3f2e23d8fcaa45709d433e522981b6037433e521b8c021b2a275c0e109d5028e0b680a2864f0c9c06049afa43613d428189aea44f128c2145225845e0952911c69505d21aea5bbcb8f09f22dda90fd21f09ea140c4da521b934613f46435205a436481428084f7188d329e65389d109ee32f24a8c95109fe140c4a74951964a14144a8522189fe14144d04b37966e13d42818952966f2cdc27e8950a43f323427e89a8a43b1a8c2d8521b992226b427d8c3aa40b265427989b8a19f2cf45a184f712b53a7e867827a9d3748143f74d299d3e34a41ee8e9aa4330b644a64b9d8b7617145ce407583de01d290bc18914ed48561a983c8a42715542ed4cd58b7a3352908c5c90b8a2b02907c8290d6548362468c8ea41712242438caca413121c56e5207821e3a2a8fcc50f23f147fe1b991fe84ff03c413f5205891a1b8a815c6132055480e34b914e8dbf15540c482590dbd3fb61b885c71fd948068168ebea3ff0dc4616503b86e60dc46114a998912123464847dd8fba3f524b3ca9916ae0b744b3483d82e240ea32fc65f0af115962b2883c8ae31a342b8518ba31600da8fec37f099147ee030839b006a069a8fcc3bf080547de2dd902d1dc547d6863847c839f086c0e751f3819a191c11082488ae3096416d86e320d615c4413827b0aea1aca774c25905b63ba28f2c7f10f8222f48f284b0a3e3103467b51ef9d6612ca8f6c37306e230aa8f5c25905b2456a87ad0f51a8947a681887f723cf13c43e380bc8dbf1b8c3f788bc88d3096434987fe882b1b7c23487ad082947960758183052d478e2aa85dca3c30624434471f8ec61c7a8efc41d0a5d47761dd84e8a3b711cc6de842ea3b333c43ee85daa03f01cc80f51d7806a129a31ec3bb0c79475625990f51209474e1ab839a978b2f144d2810f191147461b980bd21ea15f28e7c3731fd9473611d81de9c7f03c471f51cb847e37528e4c68f090e41aa7dec3ad1f79471e071811ca38b1a7436851c385d21c8224fc49f224147062068365089d46fe2ed91bd8c2245522e7c8010b9d46ee1c68586a2b703c48ad5029865240a28dcc36d203546de30886cea36b18ac32851b38ab6161a8d8c603212d46be301858aa35b1a7c39451a3a346149a21dc43b0f671ecc3e251ab89123f528d4c021006a0e6277ac6810ab63bd28d3cad50b862ad2426c063109922de03188b684e309c418251a588e645528d1c139227546862ab86130bb92d56346868b16a9467e1838309012a09c28cec093012a0c22138c27104e600da814c309060e025433a9028a33702fc12a513ba2761ca28ccc31b0da5465e11781dea0530ca4814830904761b423a4c6810e9146563018cdea32716cc2d8919188ea0f1286fc60921bd463e0b981a290ab1a7442a516f86aa10b27afcf5f0b8a172c6294f5f9996172462f4845861e3d7c8b7465f8cbe2112805c0ed201546363038d56a3171a948c4c5670cf9461618583070472077a54cc2db1531460e34186050a7e2462813c18914d91d963b287f30502460c2bd415784b203b416c902702ad203e407880d0e6e1ed48c251878d4619f28c2c09b087e055c8c1c36501d613228c0c06100ba13227f6cfed120945fe1b889091fdb3fb43fb517d891245ee2438caea2f3181c328502f86e640ba8bbc6750d7145d61b98e6ea2e714f42a7517189b236928b7c3291c49407680e84b4a2db20043d0516b81e6450c7a95141a2821fda8b4c4f12061459e278854ea2cb096434886e29b8f162c2c283931b8d23ce03188f2a2c7096413d51619c260a0a86ad0d50cb1457e35282d0a2bb03c4493515ba03a35e28acc6af0af1455e35183bf09cd455634a86cea2a71844328515185ae1c828a7c5190d6d453602c80a6a297096416d827a9b7b0d846de514988e60302136c30f04da0c9418351478ce614b28a2c0590149450e3fb87f90ed61f1c14086658cca12ca8a0c7c7096944fe308831b0da944ee33a8e869fd703cc7f55135865e1a84369513186e64062896c6a30b5d449e1ad84710851449620180550811389671286d2a247052c8034d779aee13a2890c69f0cf9446e34b85b6a223170c579510b85b62a7a884c5c50b8e3182883c31719bd1dee3bd82faa1ff201467b50fd804606a287dc49f006d43e681c8dfca1ef12cc87ac7c70fed43c61b183550b0543b609e8cf0a1d714f480250e78cee19c427350df870e23c286bc8290ec61f0413e90d38cca12c2865c3650b113d7e1948f5ea18b156c34b85aea17720243b28282a15b3fcc33e4815894219f21a6c34d102940be2448cf1205e12ba850c6690d9541866969039216540ae1d6859ca02b1ffc40485e0a02714642a75011870e1622805c2db1b7d3fae3b58dbe9f471ffc4044fa18efa0bea7c7c2db05be24da71fce3f09693dc60bb823703c93d7e36a86d30d3a1d3a705c5b91d9513860658e0a86bf13841af455982ba1562051c15d014535063458d40800f032c0034ef1819a3bc27aec0691ee13d6e2308548875711b41d540ad82c202b22f2c6010bc9011602290de9eaf08c47474f3987c642821a7d0d3069d37160af8dc4921f1a0c4874f358b763d726fdc0c71bf53c9e11980c09d8b181432c4143818e050a2a5c1650a95209601d88249d8714ec7614e7b81be39ea75fc5b91dc53a6611f8f389a6f180c69b481d8186) (ReplayFast.packedGroup 6 0x23ac19983392642219a475c0971c66025471480931c2a0c2471782f311da23ac20888ee912f224444b4e118dae4a520d4c01d005a06a244ec5131a2122467e8889124ea2272448c8571c221a6494a834110cf007401580ff0122221c43388911086221416f80ed0136365a44ec89d25293f463018e111fa2240c0054fd186120ce432c4857862a4cbc94b90c31fba0d447e18fd10c06215a861c02b003a430a42bc85725294cbe44f800b1fbb38442a08897912e3f7494a532d85c60cac167532b812e02441c384509c3b07b40f58e1ca6531964993c6c50a9d4c9633a86790b5d4036048809520194c8e246916485ab0f8c16a5295a52a22a2990c091012a084c048801d012a00b430581a904194a5634d886d06520c226afc6751abd39d66c785751b350c2604a8093061e0c2244fc09501260c4473a488d913e4a540e5888ca5df1a742b192ee9b8f18246e3531f9d92115213ac035006609d298ec6090b054626246841108d220242ed4e4f862a22b26f9c53f071e393c6f950078d3a46226a1c41d0a5509ce2ae803303b209cc6a180b5200e11cc0a38426a637025404b80b4a633076418980a504294c5e2b081971be54c561b9890492bb25744b780f312494c4e23a8ddaa62303440b18112a61f198c13d530d8d82153a985c553205b40b42bb530998721b5c61d530788be4c167f181e08ee3031c0f084350ee149de0659276a60703cc5155301948203c450052ff8a0626c297ec25b25f7072c17d52f98c02158c2f941db83b2076c0d352f78c4245522dbcf111d1a0aa47ba42bf8b6e4bd415f867ca5eb08f46ea52f386520d0a976c17925d94bc638685b0a5df18bc2d74ceb804233aa976c23d057e06f2975c057014d4ba6305819d212d4b9e3058584a5cb14fc1c784c4a5c71a7431785b0a5c30fe43d280bca05717048154739873e144c1cd418f80ca019c0358d2a82d7032410d816b007e07a41228739031d4b7e2e28a50a5bb14d40a5404f809e029a96dc8d70a76143402f84c485c3123417052538ac6494a96cc0d901ba14b296bc61f0e814b5665b89cd09ee3282969c4f10d623f9456752d1818601e2967c23b03c94b3629f84caa5970dbc2bb52c98a2a1ada960d2c115f22c142dc8afea42f2be490b8a8ea58f1b5c57b52c1a5822bdc2df8af2a58b1b5c54f52c38dae2aba960c5bb0b8a2bf215ec1c3037e0af40bc52bf805e0e6a06ac0d502254af691480fea5773e5c0ee52b98606012295bcf970e794ad601d8076a5671a343458bb09c33104470c52b182924ab600f92aca55f097c17c52ad80660e6a955c08d043607a48294f1b8436092a77dcefb0bae3c6a3cbc7970dfd4aa60bb82370379447606f811a86b711c41ad83cc9cd3069488e826505c60c5402e82928f13164c73487470f1217320c9c59503260eca953c011002e20e2947c5fd251d1876237861ca133181c84c52a58a6a14b2951c0d702394a8611f81c29d8303c47604327861e0c9c6b991050685197e0798dbe8cb7196c32f529f84b20b6c8ad511f80c2447c0d5529d88ba11fa94dc1bb0345433e18882969c1f14ec7074b37966e433a77ec6851df9337e2ff8cdea533158c2d84351862a0d4294bc2e3207d0d461718350a21f0334887470580ca1c1294ac0950122083444246dd88661b72949c16309a248f2735c46b1cd50786232834b076105fe0f081dd02fe17c2948c3330d95336e0b18cdaa51f15742f9528d8c42194a945c6210be51e963e087a49ee70aa47b95289819201e2943c6f100ed4a162b18d42a50717b421452819e0e49fe26c8f0ea4fb096c3714137819604da93dc2570dc5350e3008d428f0710ac30287829d0b08ec7cb8e84a4f316ac91750138a7a404a003c45f000d080635f82009de3088477852538bf6494a8efc53923bd37ce3048df28bcb0c4c2f24045818a0112924c53502110e8630583a09da30c449244eab8a6e3b42689c0d70235114e29d8d12839b0734755445188a61b142284833843e42dc3ae8832a4ef0fa40208076a4eb189c32b527380be405c08052718d3a18ec368526f81e642d2936c3190d9549ae02f8398a4d309ac1495267a086409485a4d518c563542399c48901de12c43999042a4cb1b4c931c32d0181356e1e98e371ab60484745424d842e085412681e4a4c317cc38685b6a48f491c12a44578122025c22b4fb98126025c298434f869e3ee292fc6730cea03a292ec55f0706160a2d4c5a90cf9496e24484b29dfb099477e52599dde37a40f68f3aa4af1dac41886b2a4ab0e0c24c84c8a4a7187c2f948158d462052920c09724814946214855f1169491e11782350be534de9238d36a49f08bc0ee524d8c0616126fdc0471bf5492e0b881e2a493099c1494d3184da0cdc6a482ea87a70f4c09681231a61491e301855d116a45ea922c1cb20c1204e0188812a48701842c1524186aa00da91fc0bf03b948f60688112863f119c18f523b847207925d0cba116210d861b08426a1f701bc07190fb023948ce11e81bea2f715743018ddd0bee05c49194fc9953245ec64c4fbf86a648c25d0cb6903962e8275acfbf1d6a3f2291cc3db07ea355291bc6a7102948d62c28679052148ce2fb862503b948c6134826b006d34ce69984d91ae9223e031888ea45f08fc0df522d915a0a5c1348036916322c4353867b0599)) (q (ReplayFast.packedGroup 6 0x1ea43f487b70c2e17542eb8d9f08e23cac214849d0862440c23f40278b9a00b401381b9011a023c6c98d9f045e11c406041b98456019c2318e3f02ce1e7485481b91f6b0a8c1548d97066a36627c9c2251b253a3e71f8e8f00ed3d6e1e78da508c23d368c68da69de7117423e4eed88ea08d4776929c849302340f482489d1f0fd46d34e758f7a11f271fc0cb0fcd23b61e882a4916308ac47648979f2e07923f6c0c90fcf01346824789807e363a36ec53b09911ac60088d93076e16347da45d3853606f223cc45b1b420fd40658482882f11d41e642bb82c24a620c9c641090503e622f803f07ea45b437a87bd0196192424140cd88ba0d2420b404d809a064c6ce404d81f2369c41f85d31b3603346ca9101009a0d042388da31b2e114470892d2819b090c06680f908f20aec6cb80cd01f2369c02684791fde368c16480210d621aec93c8da10cae36a43208b04819b36946c587890dba163407c80cd1b3205840268da309a21fb43f388119eb636823f6c0f91f6a364c3c48da908de369c3f487ed08e236846cf8641112d1fb63f4913701f23ed46c9808d0f1236a423780cd1b3208b40b080671b4e20fc88a91010382365414d8643064618640e591f31b411e2607c911524f11b766d4846f01f203346cc822d1b1605846d3804d1b4613446d086411021174e3778da300aa02041fe92951b3903e66c88da701f236a488c80851fde363c1e780551cea38fc3c440f99b4e03e46ca81931b3a4d046c9808522320ff46c78e75041a36840f486dd0c9a162c3018a748327013494a8da2809b369c04291191b420ffc6c7804d1b3903e66d380f9010a36841ff81931b3903e611a8d911b4e20fc2e9834106720b2c98980f88ba7368c6d383411fca0ce46cb8d99053e1ac455040f985963fbc00f88b1023503360668fee809b013494a8ef2819b369c02a8d9b00a6363c07c8d97019a36740268da081f308f415b8e8e819b01b441f823d0182368423a8da90c8211c46cf845b0672365432b80cd01f2368c37783ff1b3611447a683e7185503e635883f109061eec3f685d301f215bc2c68f931cea0d4c1fe8055073a235c1e45343879e0fbc1e383531b354d0623a806d012a08ec0604e538046464230dc58d046e364c1188d95047e36a403382191f2a1fa430d87198c86369a1e1cda90c8e02fc1df83c2801b0034007871887870f0c729533f9b524cf62378da4a677362c99cc2c31b314cde7ab8da0a66b3fdc6c5479b899a13643cd533382c6057c6c587091b194cc611e8cdd00620394998867d246e1a8c0e25331806208f42d181bea65f11848c6532b8baa0792990c5931b4d4a7603680c0a5330234112879c9eaf11846d24f0186ae3c02400c05520111ee62ca8da68f3704746c5479188c636a236ecd931b1e365410681e914dd173e2358da48b9b058c6d243d5803e0202026c347230e117c41f83d5032615d46ca80cd0c9a173c2ca8d91047e01341d885cd08e6367c47787b90db917366ed91711b1501362ba804d068e1e6c3c886dd1b3e1e8c37a87a11002461c8b68d0507aa064c2398d950c9a3d5c2e6516d819601e27abc5911b5216546c8823f00e220fc06045cfa2da0eca0c9c3d5252a368c3778d9b068e461c22f91191b1e39d402683411b2e064c6c88f571fde0a54010922f0b1a46cc1d98a87128a1e8416f85ce87ab4a546d186ef1b360d1c6d4864122320f5294ac3a309e249d42018084a4eb01547f7518d819a1934241518787ba0f641e88d051de7368c3778d9a8e9f08ec23985ed0e9e10a421580350a5207948c681de87ab16446cd8e7507aa3bcc8b6d16d0b99440e1e783db0df23672868c3fd010d20e6034870b10721ebc00b841aa18702348685009879e0202776c83f1b4d02ee10e8069107242dc05d824902ce05b43f48d8f03ce364c30b81f91dda1cf42ea82ff230923b62c9835911d93f760b28da49fa336347e0c15f1b490d66000800f06b13cbe047845d22053bc61fe80808ebf369c085cef107b6191c066845f02161d7a774c3371b31394e1168463078a0f1c266858d1b4a0594408c61b1eb61f944084e3f8c8236826f6cded201138f6148903f1c5f01740804e2989ca19f270ccf4d1c8538467088e53086e3682708c4390866367a48ec061073d243602f810691df10cc94e48ed8456440a475c09103520852466c935127e03cc49148c581960fcc24188c3a1de01da45cd0c708fd225e1138f2e9123187c94c488d802a0ec2440c361084e09d433e40ad824202b2439c0e50291219e7e1810290c70f741e88d6a90bf22d41cb45238aae148a42dc495230d215e09e900290a71554427c68d1dd1212e24384f50961115e3048456908f122407784b088af14fc1c78456907f4a5442b8891107e211c708886305be225c304932b11f2170c282891d0ab6425c98e818306ca0e3c71f890c908f4a5446685c50b9616fc46188b921be231241fc857110e215c83d9295012e00ac00e8095012603fc44b931b108e219c7e082df11c620fc425885b10a6217c09e8e18908f0074015885701fe224494a8847110a22042e5884f01da21ca440c86301da2202442c53b0a2638f2433d31b003a00ac42b80ff252a1aa40488095005a024c4338d31067a0d0499081a3111a389c70d8d9303de2212433c01d0056215c07f907b252a) (ReplayFast.packedGroup 6 0x22c0518227002e36a411a8241047608fc6ca8d991b2636443f682f300d2043408b8d9d1b4a159c6cf8dc508ce41b208bc0a3002e36a411f8d91022e08ec6c9816d01661ee40d941178146005c6d4823f1b2201a406f8d8d0482366411d8d9305e605b411a8d950fda089c05f808b0166033c019873f2152424c393879d03aa051423285d5022d043605180171b5208fc6c8823b1b2605b411a8d950fda09046cc80bf01be363407180e1016633742c6831d1b3a139486e81b2802f028c00b8d95045e08c46c98d91036e1cfc086858d212104360db873f0146005c6ca82311b2208bc6c9816d059204346ce42c98146005c6ca82330c2202fc019836b079906de06f8d8d0146005c6ca82331b3208bc6c982f3046236440b68227017e02cc067803321261c9c0ea81450baa175c08bc51d085e367a00bc0a3017e038c07080330062337400b8d91036e367419283cd022e07020dbc0df1b1a028c00b8d91047a366411b8d9305e6089c3f6808b016638b4682806508da06dc38340178fda369423780170fcd06463af8da0802f089c03480df1b1a022c059879d211e42dc82e81911b3a166c0868837002e0a6c1db84cd023d064611380a3017e0b241e781911b4e138c1fb8da2859322c46d3422781be3f42051c02b004a028c0604225866a365a051c2271b2216b41128d930146366406f8d8d01c60bf46ce847108ea36942998d9f1b52057c28f85d705922bb217ec2271b2216b41128d9308b601a406f8d8d011602cc17e8da908e636946cf815f0a3e42e217ec45b01be36340598da50b36057c861422581be36347e0845b014636641138d9100d2037c6c6808b0166007c66e8707216e1e7438590730fd2423c3d782251b520cbc2388d9d1b42166c18683471b360bf42ea83ab1b4d0bf60678033006207940ef82ed05fa051428e842d0c1a106622186ca861b116c1d9881f06190cbe06f8d8d011602cc22d82271b2201a438390730e161ebc11280a31b32033c0188d9f059207941768dc51b490c368048d048593367c22d808b016601a438587af0f3a429c2ea8ddd0592147c6d242c988b600cc00f841b08320d2c1a484311b3a366c1cd83cf07fa0fec682849d00f9089622d80cf006211d42398d9d1b4a367c28f8dc506960892051c2271b2201a406f8d8d0116038405980cf00620c6c0ae830d0b5a16a483980a308b611d4239870b1b3a36946cf87af0a3e37141a582f3065e106a051c5a920e60c342d680df1b1a057418d82271b22022c07180e1016600c466e80a30b1a0c746ce84e51b260b242ea85ed1b4a367c235851f107113960ae80b3019e00cc0b682f3218642440a284650e7e14746cf9093085e17540ea40a3861a16b406f8d8d011602cc0ae82271b2201a401980e101c6187438587af0b5241cc18d80cf006233746d280a31b3e147c6e282f31b260b242f585d50cfa106c1a58d9d09ca105a051cd8d014610bc21485390a59028e03485d50bda028c6c9461d99ba369423584671b3a367c2b3c4170ace38a22d4c5ad01be36340ae82271b2201a404580b3266e1c1a186c5ad06190cbe2ea82c91b250c366d480df1b1a05741138d9100d2022c059933d0e0e1f9418684cd01be36340ae88111b490c3606f8d8d011602cc0ae82271b2201a499e90b70fd241746d293210636089c6c880e101be02cc018861d0baa0b246c98d470536047a164c1e51cfa077a113c0df1b1a022c07180e1016633742d4829b05920b0c33e8d9902ba0cbc6ce806b044e151c2b18da9061a3dc42368d930b5a42dc89b8cfa8b5b38fc6d0432f8b5203840718cdd059219f401885a5037d0c962d285ad0cf9089620d82ed265502ce1128da9065e18bc0598219044f00c40df4225865e02cc10c80310c2208b41138d991b2608940de81bf0e82180419281dc844b02cc10c8031037a0cbc1138d930bde08b46cc8611044a02cc10c8031058a16bc0df426f824e1cea112c32f016633741128d9f04de36a411687891b3109be01980311d3216ac2f4826f1d1d1e2601582211b2a08946cf8471004a3c9a112c32f01660864018840d1d0a09bc1128d9905861e247958da9044e364c39e86010e8206fa795c0330b56105c250933101d10896137832f016600cc66e822d044a36a46c985ab0bd63a3e91b84168f131f9c6d080b11d0a02cc1618d8b0536033c15b8d97024e04447ff86f11da21034018878924f236a23c4c32f003e00c430882271bba364c0ec8e8f03561e22742c0b3043216a601881bc865f02cc10c8031037a02cc2d48da9044e364c7b8822d065e3662397cf2b022916a60598219019e00c42d4847508e636846ce8da51b3e1cbc0e2829b230e3a146c584d919b63cae80081e09d0b00c405982190e5e071466e80df01c60b241618d991d0a3e4a186c26f01be0b0c186472f8c7216a610c85a3804a00ac06045478b4616a2186ce7d0e960c32059c02500563644114821d1b3236547938d91045636a42398d9f1b4a088c6c982291b3202cc0588219019e00c431a81e505da0c0c6c6851f1b8a1cbc3f585468e8f1b342f5867c8c2f1b3c33885f08acf11cc2f48f8c893b368c0998479866e365a0dcc593045606cc3a387bd08f1009e018933508c638fc2b3858d0c2200d466e80670b9a009c6c8823102ee16b46ea8d931b4e02341138641216e))) (q (q (ReplayFast.packedGroup 6 0x4566cc80af85524cd2051c3dd22d901e61f980a2800b013468280050b1a02bc002883f0b2616546d48d9d004f08d480f4005800a2264002807300e201bc6af80270d4a0d041684027800a01c46c8806f1b16009c7fe8d96804f001419a804d1a0a01c46c880731b3a16b46cc82290b9e045a002c1151b5220fc0028d91027644140608d930b5a08cc04690911b3242a499e8f5d1b49001600281151b5220fc88080271b3a4c946d0804d1a0a0f8c41f800119ba01e46c7904b02de1a947808d9b01ce01043d186f522d9009e22d8001078236840a280391ff606ec0134145809a34146d083f50c8238fc0514005809a341400280af9b2208c47cd8d8f00f236740578da081f305e40df4079809a341407c8da0800b04546d4883f009a3414115813b220a03046c985ad046642446cc874320de1e143f286eb000a36742368116800b01346829343009a341403e8079008200146cd8f4506a60fec1e3413b84560134682845b0b5a045c6ce84711b4236946cf864107ea3cbc0dc815f02ca05b46c68d991b260c0c7b381691b1d045e1f186da822b20fc0268d05046a36840608e3f08b611d42398d9d1b3e3694879808f0f42423c82e86390ea600fc6c78f9b1b223d748488d991b2618d47b381f906060bfc0fa411388e608d494e41118002046a03fd08f00fe0ec2073c45f07a24202072cda908e6367c6d291870696023c0b3806b1c7e116c00081af02de05dc6c78d93043607a40728249216e1e740e7864d21c6423c0e883b1076617643cd84d709aa13642cf8d8b05de4ce2072c0b32665004e6ca864d0fda11d42388da91b3e06fc0b781771b1e004c6c940b382c6059499d40af9b4a118471f8f9b1b1e00fc48f84751b52369c1fa8641014704ec03c4017843a1fb400090a7215201f408a8f4505363fda008c55d0b110016000811b1fee133414d8da50646152c89582ed0a3a0012006c601042d00168228d8c800300046ce85cf1b4a00c40068d91014608f42e9800d1b22028c11e80171b16058c0008d9d09b200146c680e701ca02cc067803119ba336c38e87a30b5a4294046808f0022364c6cf83b7060616347b881c50bde0b1433e40a39b3200046ce80cf002e362c0518cdb0e3a1e8c83e800d1b22058c26c8067016616b485292990d61028e0068d91036636543f6829b002e362c0b180310382186c0de400d802e362c00682a901463662006c0011b3a02bc6d4859b002e362c0b184d90166033c2d6800d2149028e0518d95002e362c1518224815f028c6ca80171b16058c0008d9d09b202cc06782350b5a02bc7da90a4815f00146c68033006202340478d93015e367a086c5ed259d028e3f680171b16058c0008d9d09b202cc3dc80a2815f11cc2f681e5028e10ba051cce7254e0eda002c0a3000a36a4012802b046a16b406080051b52005c6c5815b011600046ce80670166116c239870b1b3e36946d087a3069613648c383b0814736543f680171b16056c059808b00ce02bc38587eb1b4a00046ce80171b1613640ad8548800b16b40008d9d000a06446ca4005802e362c0028d911f6a00046ce846d002e362c0ad80b3011600146c8859b106d0016018800501461fb42da8d94814700140578031021a028a057c0010b9e3672051c0011b3a005c6c5808b02b6033c0599171214900160008d9d0b9e005c0008139000a08fc2d68d8b02b6022c6ce80670166033c3838fff028a336c6d24005a4be4c942d7867701d100060008d91002e362c051800480034cdc00080050536005c6c58067006216ac3a892a9037a36a46d38d951b2608f432187ed1b3205847ca875d1e3500066d08da51c7e005c6c5816308c21f9c01980af078e0f3c1e684cd002e362c05980cf0222044c7918fff00024a1a088c0050536005c6c581271b2e04446c882a91dd1044601881c0815f001414d80171b1600c405f81c51b22028e15482a308f23662002c0171b16019c05980cf0066001422d847108ea36946cf8da11b52058c0478e3f0e1642943de84cd09a2368c05183c9079e0fec6cd8da70c8223ba051c0051b4a005c6c5845b02c6368471f80b308e2367c04780670e161ef423a8da9003e0ef40408d051b4e0fd40c940059b42369471f8033000a0f1c2c683c50942133400b8d8b0166033c66e816308c24294045800d1b1a36440728324800b005c1e781111ffe1bc40ea8d05000a36440578d95022e3d141fd80a31b35045e3f6807c815f00c408b8231036d00160ea8d0502223ffc378871b20ba0f3c0598115000a3654057811683ab044438e87bd1b423d6c6ca81171dda1e42002c3cf0166001403c4115a512001600281b08223005c6c585cd044e36641e780171b1602cc0678033004a00ac08a8111099a01341e68d050b1a3d14093880b1b2e366c6d08da71e4e010471f8f571b2a07543268d910e0a16ac15b865711c1089e1e780171b1602cc067803302c236bc08884cd079a16340268d051e8a202c6cd8da11b4e3d5c0208e3f022e07546ca8d910c9a16ac3828657114507561ac8836822f005c6c580670166033c01985a3046208cc1178d911b32364c0b0808d022e16b43ce41b7a67a36a42d581be836708c40a2c0310ba5045e83e90a9022a33946a3410d85360702051c7451b4d01a611f933e802f02cc067803319ba037c07080e31b1a) (ReplayFast.packedGroup 6 0x348c29547ed9d660a023f5c62108ed1fa633a866f0cf6225a298c3ab0a61152e2b1854a8fcf087478a47e587b6218a3dcc68310b51ebe350932c8f5314d42a747a188c6443a3cdc46520ad1e5e21980cc8bb314ec2ec422b8cd608aa10dc53d04351e4622f88ec83f707ec41e40af863202ba089c09702251e2629f91fc8f0b14d46a1475f8ac64b8a3abc0c325691d4e12990988e8b00ec9684743824a4a4a39fc4cf1cd51cee2fd928a8e5f14dc6b047278bfa388238fc69f04f11c6e2fd92d68e33125496d424d862e0932385c6970b6115262a492048e0f0b6c90c4705861e40a236dc5c922210d761a9835d09911ac6726923c8c8f1be422a415b861e467a06ac15b01a9190e11d85ed19fd18f60b288ce845719c433c822a8c4b14f43048387089d187611e81c28b5b154c2dd84f50b59186e18d90348c331a7c369915709ce0cb431e46178d2e431474a9097047e36ca2d6c5ad203117ae12f90348bb3145426345d38df21c5a2e7c60d1aad173627e92068b6b1a0c76d45af827a37222d6cff50f8916762a985bd0b3916ae07984b48b5303cc0a945a383123b8a2bcc5791c26137a2cfc08900ca030c8324567818218d42b386c50c2d159e297852b009219cc394454b8c5e1d042fc86010e1915262a484f9244115262a484fd0a0630ba2a4c98709ea2622272c8131e79137e12d8280859f0adc46940f9859e0b4411e80f889af0c5417482910cea1aea26ac4110fba176a24ec32b032100462fe801089270c3c979447f84be206a23cc45f08fd11b602383750f2e027a233c1890fe21d8c9878578885f47b461c836f18d5106e1b983c287a7193c36543cd8aa61a3c33343c384b63a7a1e0d26303e50ef634e86390d9d0ede2dd8eca876701cc7df43ab8a5641121c8cd67086a3592197c8ab1d390c96192832f158d0e161d483c486d70084018810086b300c401a91a91b8e0e721a5cb7316d60dcc5b6432f958a0c941b68aba864b244456243238c421b82186c69d0da50c0e0e591a085fb0dcc8ea42f383b209cc89142ef8bba3fe417b42c98c02441a162c2651dfa462a161cd7b033a0452124c0d90295090e02b80a4846f03b416c81350e3e36fa115c3a9079108a625284a31fc1089e2fb821508e638120fcc1f90b72170455d41f9957a171c5794005800a2d140fc85c90b86331a0fccb4503f2333a112c5ff20c5086e334907483f315bc5a28cd483eb107c26f41f18062007c0d341e99af6161a0f2c60103b20c4c10a41d5a5ba1b2a0bbc1770d6507463028fd6839f188436841c18c0e094c32c41198c4a04620dfc5870b1619e4363829683770dcc2bb41b987220aaa0dbc55b237506ce18a835100ba4a5a0d8c1c705ed05de0bb868b0d1a1a1c23b86d106562f2a0c9c3bf1d2905de0bb862711bd0646342831504ca0d44171929706860b3402e84ba82f30cac0f941778d121a344818bd482db05b407780f113fd05b651f80ed170d05a60b48a3701da2e0a0b4c0ef01e227ea038c09700e208fc8a440138026377c6e781e91bb1059e52e80ed174504b636383428247048c7068e89025a34ba091c1231a3a049c71a4123824604846ac41619ab601a40b08e07025e349a0b0c129024a34520a2c6811d8d04ee12d818925fa072c0f88151050104c6079885d096904ae342926c822f0e1496641158c161622088c70f01ed042e27a913081cb09648ad40bb8c0207642fb40b3883e124a057c19b01fa0a5a034c3d3025604cc098404d88c205943d4401784820302009c0131e6e07b4775401383de07ac773400f862a4a5a002c8fd1e6a242c631400384ce433a000c001000a04440008003000b17346c540039b424cdc0098d9d00063644002804d1a0a138c6d183f3002e1eec7a640019b424cdc0098d9d00e600140018d91043a013468287ed000203946c980691b3601041f480af0e0a1bac047800f20de367c0d8847105363cb408a406981ca364c04a8da1266e004c6ce8073000a000c6c8821d009a34143f6806506a601a43ce808f1b3e11c479680c11b3208ec6d480b30b1a0f0c1ac83cf0df102ce0018d912642226a034c0e51b2602546d080131b3a01cc00280b300d20f1c79680c1078a366411d83c280d302cc6d093370026367400280031b221fb423a84711b52367c323808f02160f242c6806901763662085c4cd000a000c6c8821d0fda01346828065266e004c6ce84711b3e023c38587eb0a923692072cda1266e004c6ce80050006364410e804d1a0a1fb4032808d21863e543ce858d0fd2429c0578d9b06a602cc7648e091b3e36a42eb86470c3102ce0268d05000a000c6c88da1214e02bc6cd80131b3a0f3c1fd8016815f01041f4916c80d34cdc00280031b2208743f68001106e0a6c05740138b9e013468280050fda000c6c8821d0f72045c6d340038006001411f8da90e32086411b8d93047a36643f6806900261d5c78d4013811a1fb40268d0500ca3f743d440039b4201c400287ed0486013468280651b4e20fc32683f50182116c09d80131b3a042c6d480e508e607146d28d9f053602cc04780031b160b0c4198d988007136439781e100061e8c37a80a2827701346828da707ea00143268243027636742d583bd0cae2b0209dc58d08b6013468283f5000a042c6d484731b3e43cc84787bb231900166ca80051b4d)) (q (ReplayFast.packedGroup 6 0xb2459184e70bc64552273cfc316d6286c0c480f30af110be33f86950cfa18bc88d92ed2065041e8d2842706c6008c01a86950cfe041c6188be90592139c5928c331f8628740538b6d0356026c09e886a820f10340838c49189a312c81d87550fee1ed421f82c91652026c5104107881a10bc08383730bde075662d903109e202f43e287f503aa3d022f7c373206213c481785ed817a04f43e287f50eaa2892083d1a5084e0d8c01180330d2a19fc164810709cf178c8e186e11101041e5958fc31446279c08380a7199510be2448bef17ea2fc41b985b90aa61d5481687f70d221f1c5d280bd09e240f21a5cd3b02fa13b4977817d09da340c984834b000a0e5c24484e717ea318c62d8c55085e1a242a98ed31e860bd481644e7800a0e5c33583731da6136e26d84e68b371b5c62e44e786e62fdc5f885ad0eaa2fac3fb869f23ce139a1a5c5ed0bde179c9848005072e12241a58c6318b6315421785ad0aa61a2467e8c45205a095c890434b800a0e5c33583731da63e947d9834b0e1a3c842cd8bf109b704f46c6434b86e633f4802417d872e05f446a8ce90592263c6118be71856307c5918c25184e16e42a984db130a470c1a5818901e215e24c7c8d50592263c6248c31189a312c81d87398eaa1fdc3e390311316144439c8c3c931f23541cb8d09131e2fa461c8c35164a154c8188511185e123434791c316da096c0c49200931f0dcc56084db891240c427880bd0f8a1efc3fa87cb0eaa1444620898f12062edc349810f023e136c732851f1d39342634a8bef18662dce8e18b73131a1ade07886b699d305f469d88d51a1105f60be8ce90cfe1a548198f970c6e0b240ee4ce99a7605f46818ce91b231a7485e4d8f86e61d1a178cbf518c6316c17886892615363636b8a2a9aeb1b5c5fb4d5b8dae28a20bec23902fa1afc30092bb0d3a1a546848d3b985a1b5c6154d0999d2340e6268d018dae313a674c005072e1d1c47b8ce90dae30e2674c3730cd51d1e7d88fa90a3e3b4a335cc570dae31520bec239072e19ac0ee817f02fa18bc3a3867f19d119ae1648397200a19ac2f8862f19d300146808ce91a0633f428f8c49207630c247fc539083e02cc95c852e91ef30ec8ff8c568bd314d433b86710a5617a436748f392be06244c648d193ea062451148b7813626121b3c01b06cd229e9818c3a908b18bc94245678846159a3a7c6370da107560fc8ac0828f1ca4334867306520c3436a830f1c4a44ec0a385350a56075442286050e9d228628d869f02121c2447f48678d8e219a447c62f122922263048fe690e318147f347e79a761f9a1c8c3911a1121361eb8f1e9083155c81542e5833a182c91a41b58c120392082c5ff01cb14f47e140738c0a074a037cd75052d01b608788aa80c7140c07785b08053040414b401b80360b5c0da8721114e222416e8840804b121c7f6401b911e009400d88a70dae2282012c07300da1024014854d06720cfc36a86d30cd20f4a00dc0e510ea039435e884d1b1a23cc03188f701ca009400d810505ca2344087810100c601bc70380ef10e10416479806311ee01cc0378025003604146ad88b681cb363403182e705d216846c088f711e6234445b80e51099363644785178a2e40c26b2c26713451ce627b9018805301b403984071aca00a400d8ec51d6e1ce229bc5371ccd362e96485150ce634426c3c51d084d35d633d84c89acb01cc03684088ccb199413e4d618c262a2a6afc0ab00ed356e0788e071c62136471c4d578cf60a4a6a3c3730b59350e150829f1cf134d629d854e92e325c478c44cb81d6132a3aac5530b7215da09dc7ef0ff21dcc3aa876b027534ce3498c469a5f11cc36749e995862be42de8afe8fcb1f946c18d351f7516ce33c86750cf616cc8e593248fd308e43f447e593d21f946ba4d27870e4c7268ec0ef109534567cf8f990bae3cfa682c72b0dca1c5e29e871699f73d7c666910919ad339e04980c093cb339c90889e515ed339e58289131585332e04d8000873b0e741cc8609212d076e39381da8b5716ac07987ec98f3332c65f8c9b235631e2672c411205d028622e843508fa431c050408f811a02240478dd699bb22f43fa882d07c1336e7e684c899ab181c32c4cc7847e06f25ead233178748bc6fc4ba78cfa2d3e25284a3006d22ae455832f1b6210e47534b4588961e1a576c50509f226da562cd331b0d167e090859e946f11cc941487389a20352180c30110e527ee86d86b283a71a0c0e949a386520c16187830493133ecc7a185d71f5125c61518e9692df01541cf49658ce619c429686c50be5247e16c8eb8922305b449780f312d1243604d8db69217242c486897709ea25c2486c4f70a062f42485c96f178613f45e448fd9c3a0002477cf4f1bfe07ac7b647a5a4c604b22d8c373228206ea2a2c6750cf216c222ac4550a8a113a1fcc4f320361e941fc48ed88e6380a470c5bd0aa64b2a42dc13925491ade35b84f110b61ae2467ceb3206d22c692b90b48e8318bc3a048a3803a4afa44dc387002122660e392f88b5304f493790250b51225e5a78a0301e62e9a431d017121905a60b489a301e6259242ec4951db1216e16b883d90ba40da41cc839260203bc0768b88907326b449880f312d5059e0b389d0906f21cc81081489067300450b80f316cd207e95684c89023) (q (ReplayFast.packedGroup 6 0x2ca45108b71031203cc12d85ab09be0d943b488710e6a02640ac44e7820e0b4c302853d1f8615e42f7852518ae2ccc5bc88a70312139a292c489020e0b4c2bc85ef1576149448185ed0ae20b6c2a9883d01e6191648b8a248bdb2c542f68a048a4b181429e8fc313ea1ccc29245ef97de2fb45fb8b1f142617b45ae8685062a07422f6c18901e640dc3e287c90fea1dac14082830cc645622cdc2530c0a4a322c7c2df05b625b22bcc1c105a515ce42380ef1dad0c8e30282f98c421942177c53d22cd0b4e08382ef06462fa4619898705a62db4618834b164a062412d853d093a30bc2468a1d027a03b414087610ed61dcc1e692fd05f230d461b831b1b210d2e33f834a85a730c434a82e9062a240c3698baf063615cc592825f0a7a21d466f8c2f186e12341694573862a19fc7ec432385de0c8c3904525929e257c49388f301e6139e46784de8647041c1778aa306460b5c29e849d127629f475c8ab6893b14442a742d38d2615540e582d2885f04f44238deb255d0d2e18b8fd88647470c17742f78df24982177d309020e19ac21781b1189e318c24482ef16f2096c17b8b3303120d2c19186d286971a1c34e8c5d0aa64802191c903177a062418d8a2b114e04f426f9039255d0bde18b8fd916f2313c51588a7027a05340818ce085df1a1418a8903177a3f64599825f091214f436585ff18c215540e582ef063607cc4ca8c470a921a4c3718a2b0f7e211a177c25f05ee0bbc3bb86110ffe11dc69942c993f620a42b98e6e83631b5c560417d8d421272083cab3156a05f408392f709ce06c455c837306960b2434d8bb885931224164832289cf31245f78c530912104448b890318a22ed42ab825f0d221ffc40491be8647245c62c42c98aa6097c348916920d506c65f6834b17e505f6083817d18462f9c60f8917064612246128c2d184e154c2dd8689036230a440c86e305921f1c41386110dc22eb436786750d3e308427a884b0d6603ac16b82db1bee2daa191c25f12062eb2164c7ff0dc620243f791e3117a071c0e581830ea62c8a0d8cc2d184e1a24612855309120c8c5d6825f0ffe1ddc1918bad04be188489e86cf063619c40d8873a82fb041c164891702f9103e12f868d0ffd05f655d817d1862313c62585530b762884031898a82fb2aec292817d186e30ec61a85bb0d12103c3708baf04be15e42aa84110ffe1e3440487f50bc2416c77181c7164a060c3a9440f803630dc2aa841111ea184431592131012103c24683c1185d05f624484e718c231742aa817d0b3618442c786e122f22ef4599825f1f46416a2cdc5550822484c4048903177a097c34887fe82fb15542448373120a05f43f786870d421b8c12f8bbc89cf152c24483730b3612bc8e7817d0c2213d4350869f09ce31022cdc37318b2154c34485ad205a310c12f8179177114962928ab48af3123423b8c2e8a4b0c8c1b984890a4a31745de855304be1a444f4902c8a4b0c8c2fd86210a4a152e2dd8abc8a4b12241b984e7176e097c346902d0aa217c423b840d188213d4817813d1449139e1b985530d1216b4816825f08ee2ec217ac555082212241b98ce5226241ac3e282f521fd12be20888ae8593041c5f78be917da2fdc1b982c917e6053c1b985ad0b762fac34f817c85932fa4310847717d616b40a7c91717e1041e5598ab90592053c55181070aaa0d2c50e813d095e12342d08c2e895f13547ea86110fc240cc370877d06364abc5d7440f8ffe097c4818bae869710441b9903109e202f43e28805237a484a083c107157d0b26083814f154631246198c53059246ac3f0877d0696184481986e106364abc5da434ba3561f843be869509121354331919905f10b2609e8a22829f34ec9848107072e053c34e866b0592313462f89e502fb10441b9817c859334040838397029e19ac1b982c919f610441de842b0c923e9a164c37303f2104448288af0c8a23920fcc6d718c105f68db88ae829f0014164866b06e6053c6268c5f18c6316c20885ad115e31143088476829f34042cd848906e61d540a7813903f1053e769817d029e3a82164cbf317de2fb45fa8bf108220dcc30988ae820f0534083417d8fee1f1c3f787d7091233c405e85250966103c26881631a321d0a083c1070cee05f415f82c90c5e152c38542c995662ad4083817d069612141648ac106e640c427884af0f8a1fd43aa8abc86c700c48eb434b97de0d8c5f4417d869605f2217cd7517e90d2e977875f05e313b42a5417d9a764c240838005072e19ac1b982bf02fa1d1c62642bf8ce6392c1b041f99da607e46318c5b05e21a242a98f8b205a0cac12f8bba83f33b4c36b8c4f027a28aa0eac63508ed041e08386c5057e07542b1874109da10ba0eac2bf0d2a07546118be7183e1c8417489850d6e2daa0eacab5057e0d2c1b981f903aa31320fcc2bf06960dcc0fc8739189507e60fc82bf06960d8c1b9839720623b4c27885ec89b70e5c3a3436386e62fb45fa8bf123d21d521a5c2bf17de0b26624869516e50afe08386c10d8a0b2434e85630c5e1d0436884ed057d0b2669d9309000a0e5c1a584ed0cd60dcc7698d0309b60b221a5c005072e19ac1b98ed302fa3134164cbf5027a28a20becd8f1a01041e0be84ed069619fc34a91a5084e0d8c33e8257085e041c5f38c2b183e309461385b90aa6) (ReplayFast.packedGroup 6 0x97c0c482db076e0cc462542f78bf6188434e856305ee1c6a198c497254a44f409c90cc82ff14ec3418ecd19ea2dc424b92a502fe44f42d380a916d6257c198809b05ba043c6d6440f88a64acc5a88bb303122d9448b84f1176e2fa42dd89fa879b30bc4fa88d1140a096c16d83b70c890b8622992b30d0614ec67a8b0713c62ca458a82db16ca245c2788b2d129e16ec07688b084c7240c55d813702aa041c3418c2f0a7633d422992b305c20f34131840f027a14942468b6f1886062416d92448a4b04f412f89170cce2a2c62c818905b60eda207c9f5143e2344513848d10a5098e09b8c2f1576041c22981550a761a0c67a82e1079a097c959840f027a14942468b6f03120b6c1db82632145149609e810708a630bc48b852505ba0b6c4af452584be17840c4884f0a4a41822f0c98d0e622dd2207cc2f0bf618844fa8a1f11a20b6c246884f076e15443a08a24879b4acc5a88bb104b606242468917176e154c8fb42e1a5662c1c5938b15091a0b6c48b8b2d0aa616ec170916509e217820aac1070d0630bc29d8cf508a60c540be81d11d9a05541e6840f04be1a0c29d8cf502fa0c5476683cd0fba072c3bd8ab88fbb1a0c29d83151d9a2afa3d8c1cb0ef7125c952872f0272103417d8ff919ed103e29d8c25175a2ee45d981cb092e4a943978139081a203c67b43cd88a64acc4a78b29164e2cbc58a84fd05ba125c95289170e5e04e4596840d0b761acc4148775100e4abc89f921282ab1a0c67a817d2566055420783cd143e3084621813d20b61f742088485101d0f3612f848d079a04f448b877b0ccf15540e586668ef7264462c84fd05ba1cc62a985bb2155178641386b2879b286c1e68a26887b072c80a440f984a2ec45d68bb9027a12343ee415593c62c9c5918b2f162a04f42468fd50aaa103c3ed4137820e1a0c617853b19ea2aec58f8a13026e2d740c4891712062fc45d28bb5029f09641db4137820e1a0c617853b19ea2c7c2298beb0d160c540be81d11d9a2e9c4bc8ba517ce2fcc27e809b026e2fb424b92a5122e04e45f885bb0d6620a43988154826f043c47388e9026e053a1e6cfd320b50da6208848d027a1dec29342e18d16096c2a985bb0799098e4638c4084c347c439741c9821e2ef209bc48d0822155434584fd0b761acc414882f0fe21ec43ec880710361b9c45e8f41087a3f5417085e124260984131818b06d204dc231815f039241a23eec7dd20b5199e7d08666986313f45f543a5874a17aa617c10713ce309e28a9030984b240c5024bef827204f442c8c4e8e831d0434e82f697d32d4416f896c976b25e416f8b5c975f2a4c16e893a974f25e416e890317492dce34e872896cb125c73f829d25492d3e12d91e0886f0ce4369439191560e440938437169e10d42198de0969f3ddc21c8de487230e4468684330872342a21bcde71f0610dc7bc4b2b866e1c82592c32b001621aa511cd85024e3aba510c32b05d5279e56086d71585263e5fb85cf214526365bc895f09fa2dba48fcc57131a13f461f44cb989e262c27e8c3c879b0f34816876b06ca132c85a45cf8b9e2de247dc0051f11173e0c48b32820f041c19488d30b9d23e629c915c8b9f173c55a48f586d60a5a2e7c1070b9e23ce19483090e9523960a5824903e2000a46ac71f07811d2e42a86d48b9f041c8d685490b9e041c8d689e50a36040c3a585391cbd1d2e6ad8a2a8b9f041c8d68329061e1a144818d651a92146c2a4870911aa14f47eb85cf0bfe1d2c4f28f331f3a3abc1548bbb0dae2ef246ac107235a0ca4481851b0a92352438488d51aca0e5c4f292a91f5e3ccc7ce8eaf06e60aa45d648d5987e2ed44c6810f13ca3aba00dc01b19b522be00d8ce6914f006c5d348a180362d3a3d2c01b0f49056e00d815a83d3006c0f44229803608a2161c01b05850d6600d83588acb006c2b242c580360b1208cc01b02310f0600d83c0802f006c00b4883803635ea440c01b24c909c600d827090d7006c931432780360c9a42ac01b1aa120de00d92409033006c91847e1803648b23dac01b10a91df600d8dc68eab006c4414747803644123a1c01b1e4d093e00d824e8e73006c5b247338036408a385c01b1fc1030600d80c0806f006c01b46b780363f32331c01b1f9d159e31086ce8a7303cc077895e883f443455f42258c1a04aa083c1070a6a14e40838663044a006c34a82790cfe41ec3698917083e08e43028f270cb1107e0a484a5106d08e695292270a5d089629c92f70cc507d63e3884a82ff006c3028621211a159c0bf824f0ca905fe3028621083e07d4112817f0ce208e40e746638a72041c29a89170cc5159e00d80bf0acd19ae2a9868f240117be15c811e8a7314e408385350092006c34a86d320f646949314539820e17bc33588fb0a7119ae36b85ef020e23e429cc5390bda198e48188a10a9d17be98485ef158119268ba920e8bdf041c3d4866b0dae30b447b89e509e214d42f78915111e184463088af239e1034242852a8bdf240c29a88a08bdb006c34e83bd24c90126024907885a714e448b8903114245ca083cab51546041c169869b238614f424e8a9314fa24ec48f8ab685a72ad408382ef05a516ae07982db107915e60b8873a8a4b15440e3873a89cf19d433c8269039e1cf439d42d3820e0b4c2bc85ef0c0a14f47e184e71892)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x155c801464f8ce6220217ac2f50c7b383c09842f585ea180c8da86a28c57155c208843c89cb097c80142f58c561ecc17a84e50cae18b43bd44e58c9e0cd436a42f5922e1f7418a88111aca139431e883f1f86194429a861111aa0bd44278ac690233a0c0b8819289cb20fc27288d50c711f7631589030d520bac3d9462b8c5610fe21f86d48f6720fc35187a50c9e1f72351c83f0e66196231ec83f0c0a170e76291b50e6516ae34485aa8ae719e4134826b0eaa3eda272c5bb15aa140c4a34029806a00cc01181a700510c06180829d052511be7c78a7905ba24d221fc3390cad107e237863c84c30a4414981f11c5d064e13488f482af1a8c0c94131960e172c21f8b070262070413081570c06275c5ba8ab3157e1a34272855714ca026c35683150b6a3f0c8d385351572107c244843d15461c1446381390ae510f612f843c89cb10fc1308b071566275c09881c102ae180c596809b0d5a0c542da8fc3234e14d462588c70ae604e409e870517e1055e0ab843f838210fc098853b09ca180c7e145ab8d161a345e6443f84c21394301843e8a97026c58f443f8b8604c458391a714e2276c56486ad15f60db404d8fc30a6a2bac20880bd0f6610fa130c60501ca04c658385cb160e04c44744157960e152a098c1310d06055c3038b6a82af2044130815714c9098640889d682af28942d58abb157a180c04d81310a7620443418b0708a624640ab8260957b20445594abb90222dd2512ca250b76204455d4a2590222c1c55e45ab826220442d5810690232c1c4748b070b960704583813109ca20442d5860304b214ec2e18683160e2bec53889db1592026c48c8453155a2b840e5836915d6055e24b92a50272055c46348118b86240c54d45ab8c060e3c7628fe7218246ba098cb070b96070409842138a6a0b4a107c213041d1496079901c89cb2c1c36d41318d5a2c1c4748b070b962c1c8d38903160e04c427285250b762dd455d86030d020b6c187891903a2275c29a8ab30cbe2ae420f876109121f5c8d14525976e149461a8a2501e6197c3b487c7235a051c4259037195513963568b0711d22c1c2e584e5160e469a272c5c302622c1c4818a9b05b609642e186db13b61a0430180f3203a0db448c853d15910b4e338881082631ab458388e902622dd412c82db0db6172c30191a7107e275c079865f203a1da41b287c7235e3edc81b881309ca19dc338888304f2016400088891566494404d8a1b165104c658388e9234e172c48185c31536276c16d8aad09fe1aa409885ab06da2bac1698ac896eb240c5494b71863216d25b7c69d077a19f41e285b296d714ec8024b65a3260f145aec0bf037906be34e8c7118ea043c24684dd07461b4c74a831b035e0ab25a8c903153d2cbe18086d2964f156c4c84b23870609a431d42d585aa3ce48748d6287c748e46ac83e31ef92c7e0778000962b1a043048fd6960f20fc2f64a8989421c2a513c05f0201287e0818000943714d429841f5a4de03cc0fa8768942706640d086b71d85281629d801a902319dc40886ce87030e0498e49e3a51e02d44d9c635084d269e9148100934b156c74a8353232523a64748a7c93230e3c98e498f8ab61a0441f91b3036e0a5c1ab88a71fe526368448a7492f32b542df8ad892c72b6427a8ae48b9f161c2c586770b9d258641f8587037e157c2b0863a8b97172c35483df1581172e2e585c315f9257e49d8391156523a62e18a8891cf20fc3aa88830b05234623a87408427451410948c79276170c4a34891871e3b5497246398c724bfc644404f90f2013c205485d90ba322c27e89a690bb140c27a89b290b714d4365484f95562bcc4ec8af515d22b4c2ab8411027a476217ac5bb109e2b245568afb15d60bd456a4853806a008c0d3484f8b762b8236dc6db0a97152c36d8aba903f14dc9588858901f0ae416847ed8d6e19f2386d2530c3e22448bc870c8fbb20fc39986568f63409c542477b907e03023bcc5fb0c3e19423bbc3652031194e36386528edf1afc32c4765a23a35223a0c409224a3fba15cc2650572046c06b829285eb1a2c17a473189f214144a0463b81fa18ea38cc6770b4a13ba381c7190e051c6e36286528e070e6c42e46678cce258427e8b808ccf13d428189628c8b0364822463b81f600da31cc4fd09ea2692319c475002d18c631d86390181178624380f30fda12c22e7c6c50989169e06c81008a4b2edc16d8b74881f30c44bc43cd8a1a2172198c53d0449098e3188633018109865518a6515722adc55f89d7156604de12f81cb06d1041e0838c27185e041c09b8331185e041c1318137826e2fdc62b8c2f020e1a0c29d8453120633d46238bbd1666097c5158bef04c20c545bc85cf079a1dbc62e8553081e313c24b8765227a1ddc97e8c60881f097c349848d0cce44f463043cd96f21a0c29d8cf50636263c170c2d9132909865f78453188e14ec34181d11d9a30b463081cb06d20bec6278779100a098209bc137185e041c1708331a3060c3c341853b028e3b3438282f78e06052c124881e85c3041c617813704c70c3c0bfc6070b6905563ed8fd4826f2aec09b815504c6240c0838c2f05c20f34207825f02fe0bdc12f818905b609ec1db87610ee6245c62c8c4b25fa125c42d42f795161ec45b8417f8d0614ec67a845305ee0cc40bf8b6e8663) (ReplayFast.packedGroup 6 0x3a947c8821f0b3d2c9683f8083010e01ba58fc31515c20f8c58f8a7194e22c941fa83e71aa52c966ae83e91ef52c7e342921506a60f148c880bf1a6a1304149903f0a8906e6260837f03711f8617183150fc2000c1574ae1a0fe020c14c41d38c12074a55fc51524451d4618a904b0ea222ec6dd829887c70f8c6ae8f8707ba3dfa489c63b052510ee21d84f12446152221dd1c308762b0a484c10f17bd22b6648810f179110ee55f91c30a360c5457082e3115a0ef43d4811f15b6242458a842b0876244c583caa1021e2b9a489ca9b1d51242648980251d5e24240878b1e921328444848bde95372b3c2088af0887726e44cf89c108f60db48dc8411087522b628d88ad162a1ea456d8b0715aa0454573810f15362842583c9b9139a267c4e085c1075a11ec1b692e0915b146c48988ad004a04545838b1f949224246594b07890e043c7f68bde804b26e401289c8915b146c4d68c91115a2f22570cabf2386146c18a8ae1077a1a7458f86b502fa2c1a58fc9131f112c1e39483150d6a002c4404ae19f122b562e08afe957f470c5824a9b81721f143fe884115352426077837122822422048c091012e1142148c291052601747f44abda3ba21aa2d2c5a505a12aee8e18b0295670f8c4274a719f0e35641f78f788d6b1ad40ce87ed8fda0a621fcc36d07f116c607784578b72154c2d8401b9be6115c1c7853f0c12116402c801b262e41524d8c50509f226c2532c7f1100e24148e0921291d7295409e8cbe80f3118403c40958c0e02544754a399fd61fe2512cd1b0da9150692a806f072a1f821c6cc8f09f230e21bec19d0a820c6435a829106fa0e3440c4a138d3a159433e49e98aaa40b20dcc1b9052526d67078106863b0c74277498f821e29aa4bec93f0c9224f24bdd04d255235ca488c41114721f1247cc9cf01de296a0b6c91102da26aa456c10f02290b0e29c88f913e9045608f8eae815f0c6445682c3022a19e4057435f8fd20d7a0dcc67b03711c66338871892f30ca459246db8db627a21acc02d06b11df61c0877c8acb19d42b248f585b2370a3f4c69f05651ebe13287ae8703157c1c042ff85fe1fa2113c2270be50b1634282c4914f099471e4079819601e2193c89f064d0d6601083589143180498c485d90ba4b52161c541058509c68ce827090831a3c420484f9ef63dfc1e88f868fdb017c1a247b3a54604741358df68f131554243927b23c91abe30485848d571aac27a850312f91aae4bd84fd17f9198e28284f913690e2e33d8287071516ce14e88588ae31b5c4b145658cf62cbc95243bf8d3a0efa242c685015e474a186c30d1d850efe2b287ec87730a3400d438b8f1206e21bdc2dd19b906e6134863b037220621b0cf511f123dac799432f991a043c4d4430d87160dec31d86b711390b4e337829282631b5c09842ad8332064a0dbc25f25f506be54f82dd129504c6098883f061a23d40d78389142625820d7c6ad11ea0c3434287b30262240c41f81af125e283c52d8571036a156c97481b70b661a741de8a33014e2dcc4f6898f0cfa285c92581991142198c0e58a4d06c20efc1dc8411148e129c7a48dd71e8e043c07183fb08720cba0d7c7b316a223d451286ab0d5a1abc0d78131061a06d418a87b312f203bc481883f05a6229c0c98485109e19c45729071021e1efc6a0876d0559229e3d98acd12f203bc1868131120620fc0ce8199014e29d4427809b15ca00040878101051a035c6d642ad821e1ca4369831b0bd60ab42ca8c14909f143c23b884f0c3243ec8ee448592f203bc342883f0b0e064c1b2837d0eaa12d440c87c9052e1c8c914869f15ca043c09a42d381de0e340d0858b0b0e1b142a8867105a60e8c572920b20e21efc371872904be2aba1d1c50f0a9d06be47a8a250d561ab4357830d0d0a1ecc09889030ab6437c97481b70b66029c0d78ca31692320434e80ef013619f400080dd020106be0db92e90b661a1441f898f0332437c053855b0d3a2dcc33e88a7090a198c1d183bf07723fcc0d78c6b1676300464b8137191d06be077800109621efc3b687cb035e026c5a0810f09b928963d9894a931f1a142ad869d0cfa0c5445d81930c7a263a2e6c2dd0b9925d608e92a3093634424b4c5130f5123d63d986a9160e4b023d2cbc70a0625d22d9c685107e16ca0dbc1a1036d16ce2d983b9103118f619b81f2861b1ecc18685bf8dae2a322b8c9dd0b7e276a1ddc8f50b7e4b7a186c63d0dae0c343d9813112061aa408183bb12f2442c5a882eb1222197c3b487c710962b942878e370a06252a1ddc9030f660c340988a3f141e24bc48882db04b2140c94f901d148e213c1b2850f0776100a186c6d70f662b6448181310f6615c435482eb1f1e25a412c883f12221ab480e836511e20ef43d28339061925a60818bc7141e25d448885031c6e143c34e8729179e07d45d445718dae1ab43d98b5104b2240c885813112d227745808ad90a4a15541b2857123f22b924b4c25919362954079865f203a1da41b287c723f2212c658457189ea121c2b848f594b216ec52a48918c122242474c0f31095231e5c784fd12d1213e0f98d4b08ed2046345868d179d055e1df83a10ab6055c663912c8fbb09645d445458cf619d46ea85448d131a343448bda8f67070417a42e586320b92337c66f0b651dee2dd89b08d47)) (q (ReplayFast.packedGroup 6 0x3da41ae89890eb60fa47b68f311dbe3ab410e912e832b20644894133833606540ce8025062a1a140ed81330c1a228c956839b0d6e0b141a982cb1a220a243da42cb89820b4a0edc19b032a06740998315004a1b140ed82a99aae13220edc68501f60a2408382d50d3a0e12099cb71004904a60998f0d025239ca099c133024e39da08ac6f9232217e2062c0c50b2616547c040c59e0e16447894025810a031408a81db04020094136c5fb023219420edc2cb0a92146c0128d4f062a1fb445d8701053219d408383450e1a0d3c01183c8822b009406285fb022a05ae1a08658822b009406285fb0cb2076c06281c1004a0c543428ecd0bf609447b3816b24a6045428d8f69069a041c3938d37088645ea0b5c31506161ae47b281050cea19c42fb88b504c1045694785f30cf20982062c02504ee03141a8826d0a3615246a789e51b0a3bdc172833706823e747b7816b1ea24aa479983df055204521efd2c515410b9618a80c504da152428d80251a9e27943f688b7020e3ebc49f8371128909b606282ca83f73c1c1ee8f0a818b0b9434281db004a09b4185897b0a36152414683df04ce370419b8341018a17f448c8d310e4e4b740829016818b27940fd8f331b0a3abc72f8e011ede3e7447780c50eb1076e0128267062a076a185c267062a0ba40edced100ba040408280d924e6076c18543df8bde1d92172c02505ca06640ce855d0bfa10640ee823b0be2041445a42e5a3860b942a4828d05c6146c4f28d851cbe23bc1ef42e5804a0c543f282e5033215742fe92470bd610623f2d1c30a92146c4f288b707bf0f7c4a646e98476077220cc7270bfa157418a8685016a106442f45eb8e7a0d0a012c085004900a635986e90bd5009601482cb004a1c040018d310327051c1244025804a064c75b802500520b2c0c985490a361f9408345d794c2263c4994193804a00a418a81930ea60d042eb860324691d4e3a992cf22f11f9632c8605072e0c9425d45d780520b2c01285490a36041c1a685d7072e0d4c30291910ca1175e1a686f909760c9430284510ca2394c82a44bb9f5e3eac1fa8d6885970ba442642a180be269a014c083004a0c5415085d705960a141a086571d6e00a48c8834d020d0b2e15085d7264e1f9415085d72446152401283150d0a19643288339129e068425d82cb124e25841a68bbd12da0bd445b4961a3223da41a9908a929f098413481a7020e008c8c8834c8baf009418a851b05d21ae42a68675232a0982150c1c1004907b67708dd103da3be205bcefb054202dc2eb8e70924f249c4a78f731d15253e151829f1d25249e7728f1689f713ec69f4025804a093455d48b78fca288c7c448a58dae273a0fcc1f918bd21368bb88ba887726a44e289bd23a2266a156c94907222b2a126c6d7160108ae825904d0685009604280250d52152428d8315109a0ab411588a508760c54973860b028a19c4394824c88770c54098843b03c63d4436b898c914b08ac42680250d521524098851b1b0a06840ce857f0b0205f40da811f24e60e64053885f1d5e397c1a98e011f8a0484452422b909a009435485490a3622dc2c391b304560d3c0d848b7909a009435485490262146c6c281a1033a05f40da80a71c021dfc5d78f89051a397c477894f116e249a477c121022922967e3834d086a2612426c0250d52146c083884d004a1aa42a481310a361dfe6c2877f1f5d21368b9839684db003c0d985a704d9203e019802302011dfe1f48fc68877099c001918500be169a126cb4504990f7e36b894a86c30d847c440698dae2efa012c31508760b5c3bf806911760a6433c83450a3615243f2805f00a2161c407802486c33abc79982a306c101a63bf843b05ae0c54342851b0a921f9442681a115c225340348a230512040401980dd036a405c45283c9069e0f7c63148a58ab63bd45b7484d81061dfc012843b05ae1f942a4851b101f279451147e5862a1ecc1328290804b1524012899487530b5408342cd862a099435283a9059900964e8802513590ea613286a5101d0e161d48ffb07091dfe8a8843a8b3f229445e44fb89f60fa41ee8f1c89f72134792444d807a00ec00042d585aa1f921ebc3e907ae3a8a1dcc05f00c20a621d5c3ab07d20fd46f843ab9bfe0fbc6f7435d9afa35342eb8d888417253427d8ae684030b8c44f82ae811f25345738aa1011e043c752408f95ce0eb457f406d862a10ec55f853b163e2c94171808f04161f947e1821f1c9e01bc08e87e50df20804228894d15ce2a840368ace84473da419b86d4843f0a34264835d0ce619dc1e483c5232602fc6d9420b907e27944b0819903420ee2047c08f242a0d4c1de83c4811f14ec7e18315164a0d34260808f07060e542c087e0811f0c5429d8b25069a130404782970cea063e19b86d2811f0c5429d8b250d0a0a14030808f031e0cc40ca92ad11460efa0c7c061069a12dc80381a6811f01844f283150a762c941a684c1096e3f0c1718d6d089a079c198820b040607f40ca92ad106e04746b285310756063c04783370efe3ad418f859f0eb6087c7988f6d1e9e088c829444d85c601841a684c1096e14ec7e183150d0a183c0f88861089a111408e8d650a620eac19b83410efe3ad418f859f043e3ab44778fbb09b22d0a2cfcd7d158a34e428f8cae843f0f747b08e511bea) (ReplayFast.packedGroup 6 0x6fc0e4c81f22dd06fe43c853b1d9a0d9429881bf066a0f4c36841bf8cae004c3088a6714da29bc2578a72811f19bc1a982f480df01b405b8025062a01bc146853b099212643a481bf020d01be18a8025016e0804036808f020e01b405b806f037f0d04156406f816e029c01282231c9e0c54342806f006a03f41438201077d05d62a780a78a760092047c0a7011d0456583894c814f180c2b08588811f180c2c486790abe07ea036c08f00da07a40ba806d004a02dc171808f04d200d401082e90fc2041c2608031023a00841d0838f1a9e029c0fc81bf0f52132c1248e87022a2fdc5de8a2b188e30b409b8b32837f06fc09889951456311c6168b33013607246da41bf868206fa0bac06d011e05d40f4c199020d05d605b8031004208040f48106822b103c36b8bbb18562cc45148137188901b601280b7011e00d408a8199051a05d40b7820919d614fc03684c70ce6464c90a834c80db00940478115033208246758365016e0ba44f2826905ae1a1427884b7020a05cc03686870d66279480382a88413009408a80b705c614ec10f82d4837f38047b78ef71d5e07bc2eb4115811e045401280b7006a00843f084c10986153a08ac0251a6a088c05b808f0042009401a87e1097209a43429006811f023c1288106811f009405b81150402023c030828d0d6e34441288115011e018405b81a7004a0a1417489e506ca0b5c27881bf0c1a1804242806d0d0e1acc1548025011e02dc100811500c209440df8285034e18349568685077d023e01280b704020c5410482cb011e18ec688408f804a02dc08a82ff242a0b8c727811d05d209444f2836505ae0dfc105808e85ff009405b82e3062a0bfc01180fd052e19d433c8b650cdd0bfe1658025016e08047278115006e0d4c1a642cb804a02dc1718e4f023a0454174825113ca0d9410082d7062a13c4260829707160b2c01182f5242a023a17ac6790cea19bc8c98b5d10150b2e1008315052e0e2c1718e4f023a0d9417482d7076619bc047c08f059616ac35942cb905a1e9c41487f105963d04169c6d715f90b2e5798af7158e3f2c56f42a9905a1ff441487f105523d044828afa85532bcc57b8adf10822bd2128c115004a02dc1c18395040218ec3f085810d6e34440dfc025097e3f0a08ac0b70402009408a8e4f037e041c1288223816e088c16a41bf837e03f40f44251816e045418a80250402393c342853b00de03f414383be841319ec24c81fb8c760a5a08ac0b705c6009429d821f051a080450281a1075101b605b82d700da2aea05bc31515c2009418a8115053203f445d8351016e353c08381fb098206541a783b3069907ee08a835104121c0405b8d4f020e22ec13486790cea19ec0fd82d50df21d7c7b483cb247e17e208ac0b7004a0c54128811500c208241a782cb05a504560128251016e0c543938195069e07c4429853b055203f44308367022a0ea2169c10523f509460be8209816e00940cac685026718045b540b7816e1c041a8831505320094099834f1176082459184c109ae041c07e8269032a0d4c0f186750cf61ecc13b81fb0cde082c36d82d28413009405b853b02660d441a7831504a20d0c1048749020e195c31982d48413009405b88bb062a04cc14c904f0cf214ec1044251804a02dc45d853b062a19d41a8868505ea1d2412883d3020e151416a827907950bd609980b7117619d4369832d04a908262c3836083f70c54342875125ea0d0a0e6c1fb1a7906e64558a3517f62cd463b81cb027a398205bc133039a0d3c0dc80250a760c5405b806104120b2c8b991fa84131d2410440b7862a073411581b9004a14ec05b8ed90ce619dc24c86bb0e92464c36d810704161dfa05bc1b9062a04cc012853b055207343d98685016e041c29d8748816f413c29d80b70e92214c15642e59a520f5c17242ad85aa464432b40b78616094467f822b0a2a21c429d83d314e20ce439782ad059a1bf454d80b705ea0a7c68a42cd85fe24da0e6c1b9004a14ec0998315001e073426091730e9247ea0e6c025037214ec18a8749004a06e4099800f209e21c407d81b31cd2214c43082cd11c60f242d9842d05aa046c4af41b9826600940e680611a6a14ec18a84c1001e0a4c1a7881903723f0c1c1860e839b009429d8133062a0aa407d904f039a3b6424c817d069e1c2c193434f913e002a193c53b06c10736012834f0f660c5429d82a909721454099904f051208ac1b0819911120c9c1c289e714e20b5437c83cb1ed202fc3978255055a07340988ad5160907364c4835d07d2073475682a31e610e1609980250a760d84342855b0d3a19f2193c1df03c602fc19343619f86183c22886f907510d3e099817c839b1d6c1d581cd02620fbc1fa8a9b1f4d07364c483e91eda3cc47a781cd0fcd0bfe1c88a9485cb42bc69542d385a63e22165c19905730e0c0ca420980c213041044133804a0c54342813311760a6433a8b6b066210dc0edc12d04860bfc10641338382009429d8133033a0c54342827710921b6c5b58331074e07f4101812d2092041c10581db05ca0ae44ba41db804a076c956811b0595076e08381db06171be416a420b8e62082a172c8fb05a7288c1b042cba42a212436d84c1001e041c1f1808f058b1b5c0d741db862a009429d82a91a26212436d872f055a09240838a7105aa))) (q (q (ReplayFast.packedGroup 6 0x49e0c888470741029e52d8cdd14a901ce18a8297016a07c4822811d25820e540c1829305ae453403980a71216082442e8127135a260c4dc89c922fa0e12093caf1024e2a6427b8cb3149231cc2a980ef0375029e18a829305ae0a5c0c18395016a4b040f89045229a01cc053835d1391029e8a6821e80e70a642d586b30dae029c414807306ce07e43e083a101de04f46358325167502d61ca831505260a5c16b81b5229a02d40d08abb064e087c011c931139a260c4bb89c10046256a0d0c1a105331b5c10441a1826216ac35988290f821f6436b8299034222944df8411133906861d081a1108e296c2088a328343328c2088c6a816b0e5418a829305ae06d414b914d034206640098d6d0d0a17f41cd86371eca278c05a8033081a36f408e904511ce1b341d482090dae0b9409384f715cd0ea68a68d6d0752087c172c99f1262260c4bb89c105ca256a10fc21f13bd0ea62d586b310521f043ec86d705330a644d589bf130243b4497429987420a646478847148d0a6624682990a4e04f44ee43a1995a325c68e8a4c87374a3c39e86d4872b383c00942ad8ace0ab43388578863b1a7418e84768617333c0f4830a8573203c1b582b88047097c09e8022872345f4259438d853a14b20e4c1c9255a286a1c5c1db11ed0e1612f866a83d307a466643838bee17c431b8f6486ff278c1aa80b486f726cc2fb4367949a28fc51991d114a90d864c18c1717f6300c6098a190b6230721afcb3d18da026c520435d92ee260c12f835792ee267c4e689b9135a1a442a9848721050d3e4848cb2864f335c6428be5197a2d3452e8cc5026e3072192c09b1b950c2e4e48c9d1966333427b8c9d1982332481b8f4b23410c067ef81ad0da10bfe24481ba85f3077439e874e85eb17cc2fa8569084d0b9604d82e485d3108431a85f08147413c22c403f807e028a172c13d11810b8e4f1873d03ba18dc36a42cd91fa386a165c35719b1015e02b8100857315b485642ad8bf618842b386550ce2493c39d42a98d5226c448f42a3871a13d427f8c44854331f465a810b193d0a7e2fd82f8853330040fc84b0851317a46e988ff225108ae34e822a850f17fc7eb426f89e213a42a4423198c230b42088c4e83770dcc87b81ba8457158c9788f288413258c65341c5817e07120fcca17180203bc4c041b3836627420dfc0fd037d07a660981cb168d076e0ed8c9d06da0dc463d41db86de0dc4636412b8a9a04aa0dfc6b7061906ce5f2810f1979069e45e8ebf19a506460988ca3178e0dec64d41279482300c59e8c6d193222b404d813d1b55029e05386d7024e327c6478bc71936300464b85531dc6097c74d4127a41612c43e287c70fea20bc1f080af05ba2f72057c57d1dc60dcc63e40a78dae01ce68789b7139626ac2d689c68073100422c40258cea392a009c0850025008e30986a2802706fc012831500260d4400781b300461a9c13286850662067401c88a70522128427782a901f100e624283cc80470c540df80230686009400986a704ca06cc00783510d0a00e4168816f00e648cc2ad87b9134d01ce0098351004a1a9c0df8265007239a41684039862a00941a886a704ca06cc3428291092a0f3448781730afe069a011c02500261a9c1328351037e0ce40118191079a0cc40ce848480471a9c13281b3001e0d4418a8685134e0a4416887191f35004e0118013055a2354012402380260094129834f11a9004e0df802510ea0c5400980390662067411589e5020e088c0118397064a3c847508f7b1ad60a8c093893680471434011834c807306fc0128315069e00e41a1822300e60a4c33d867509de1fa44354073862a06fc111834f00260094144805d209e08ac03981b50332029c0809273006603643939249085a0a244af828700de0d7c0f440a785720f32039c45304c100e619c81f8802706fc18a82991176004c19880390486085c30081da80730ce400981bf062a0a6401c81450d6a130c0574039837e22ec33a83150cf6009414c906709de1c0414e80130662090c34282090cf221d44f28023134e0a8419280391ef637c47698ea11ad63e2c790829f018609ba011c50d079a0d4c3814013837e22ec13486790cea19ec18a82990e02009443a834f00460d0c18d83010e7a419c827924909de08c41e68587020e27940098073014d008e0df8315053222ec34286750cf608248cd834f0cf2009483384ef04aa08c411a83cd134e008c90e83c6855b0c5444f900d00150aa61328685134e0a442d24287956613ec17282a305990a1636b89dc84a31b5c53a423187720eca111d06724d23fda10fcadb14ee152c5674209846237520fdc55f1c1107e60f9802483d31a14890849f1511023e1a68dcd00df023c03783f707d60fc46b341bf8c7a00920bac94512fa253205bce111c323902053c93314da29a44e98a61085e298a047c06f011e0fb41f28d82811f35ac1f98fac80e7254459e850112b501be25d806f07ce0fa46c2406f9afe0fbc7e3406d84f210aa012c315004a01b429d8b2480db009418a806d00de029c25f8749004a01bc047806d062a070403991fa814f01bc0478061016e0a340368025062a029c263849900e61d241cd408f80de01b405b820105d20b8c01283150d0a393c29d8ecd02ea130425b82970006150433a826907161d4c0f1808f0db6) (ReplayFast.packedGroup 6 0x49e98d811c804b1a142a3922e804748cc368400f801e000e0118003113e0092001c02302560cc4133800304ce268c0b883110d0a06d41438147024d04ae0118267134605ac0ba819d03fa44643428b6b0d0a246419482671d0e004c96e812b006621ec5b986d5082e10120b5c02302ea0ca444f816b023a1b520bac02304ce000e0ba80028303277c567809b14ed05d60c98e8682d728946b9413798f633042088ccc824f099c18888e52309047631b86350181045614f813081fb0cb49384023804621b4012c315002607cc287863d04462af2011c023122e009205ec4970426284a012c025004622a42f6402580460094031d07b0bd9009605e8571004a0cc4011888f25d202f409886d7102206bc1f088290fe21f043ec8063022a05d407e8555120a11fc687920b241a0e8207ecca3198623e481b40bd804617b415780130a26047c2f6888b108617344494063982223ac63c40258046002c2f6402380460704012404f95ae2bd45658afb1a8e2b8a012c395009e018c0128b0315fe2a845588ae715b6277c2ab825f090e1b8c3df80b91299018e96280230662013c1ca824d026216ac00980fd023a4b1c2aa80b5017a276c5648063128d02f605e84870dae2b9205ec25f13d202f41b982dd1279047608e8aaa81fb093409883190d0a182c1be885b05ae4b0c05a80fd017a0b4a07ec489241102f62ab847f0dae20a44b183e0816b1b5c56c404f80460c64342860110b602d401183190d0a0a1c07e8137009e4b040b58af9017a2f245f18a1117ca2f0448585b112ed02f60128fc904be049c42e85530dc640b43df8adb06e612b405e899e824f0d740938b0482d73024601898309ee0d8209bc0fd0d0a008c18c8287016a013c0b5813682eb05d4324806882eb1b5c5e3416b82d61b5c566416b8dae2b645728d4715f904de02792c6823b2a9c5568aa91a8e2a9208ac6b30dae20a4600917517f103f6011819d1a9d02d60ca8022809f18848bc4025804a2f443478be2804b1a443498cb680470c5405a86850046009408281d1009e09ac08e92c104d2078c08a404f8d0a0c5401281d1058a02d43428315004a074496081050026002c01182690cf60c3414c85ab02e900960118565004a04dc012800b0026008c134867b061a159405a84e7258209ac822801304ae047407e819102d613c4027818082d70d5c093cacf15fe2b6c2d889de804b008c0058675004a09e44404025804a002c009802304d219ec186856502d5009600580230cea009444040b5836a02d40118565026e002c01180130cf609ac13487551d86159405a857302d502d6011800b04d6004c13487550e4d029e5a1809b18e5008e18a8023014e0e541304023814e008c009800b117601740cc81bf0b4e040405a80dd254902d601180130016029c45d8199037e06d44078127016a04dc0b5c2c50341049e2ae85fd07360e0c51b89e281fb049c4e440a7840205ac05340bda0e20e441b98c72814f008c053801304024a8c14582d70d0a4b0405e80fd020a383c1b582b903c61a1c0d381159576045453b8ab103963a020d3d2c1053205d61f08829104e1b5c57b8b0115b21e2457240fd80461a1414580a7040202f4960828d25464bac07e8175030102f629a92d9017905d62d58023014e4b0416b80eb05320f8441487c102ea1b5c1d0903715b103f697592c100261a147278513017a191407e8180824f295c6608c13069e049a0c0c115159e29dc48689de81fb1b5c4a58acd15de2b945578a7513ba026c27e85ae814f008c1458685162a080407e8181034e180c3a491b5014d069e16b829d034e068409b41a78a6a0e3411c852f0ce634ba0c0c36b101e2c542fe885b05c503f60098201051a0a2c3428e4f01fa3b6c0df8389110617f47618673060206040e192a1034d04de53b8af11606277c5738aa1156204dc56741a7847a1b42011c0231bed02b679d8e3b1d1a3c446ae80ad1ee9008e011886d02d70cdc3a540a790aa1ccc38d402390da008c18a82970d0a029c0f880bd90b602f4307814923be193c95240bd817a179c2f186cf0292259205ec5350091029e4368023062a0a5c114831500261a1429a885b0a5616041ad9119080d008e18a8293052e0e5401180a7016a07c4822811d10a61a140e8914d055a2474925842d160604540dc40b58c06215432840a785ae1a1405a81f110a604742d5818303a245341568131085a24740538b37121618e442e89af0d56487c12f85551dc6072c3f7877310061b8c17d852119ed029e09885ab0d6620a43f887c1014e05ac24480bd108e10ec45e8999138625cc4aa862b12fd02f624481310d6620a43e080bd0fe221940d388bd142a28bc528862b1415069e0988a530c9228c20b5c16b117a2f144558c6682d72a74634832f1155029e09886b310521fc40b580a7087626ec98a8996814f04c435988290f821fc40b581a701de12d41b280a6834f292c3248a2c814f02dc053416b992a22f464940b58c0605aa053cc65109631ba039c7270261008e1ca831505260a5c0c182d7016a07c4960811d208a01cc082853d014e2aec0c891670045064660e8cc514ba06cc093c13d1cd9008e960802315e22a6409389df108e03bc3e2830b0fea069a093cc031792328464883851939029e14c85ab0d6620a436b87c1014e049c4e38cdd139d)) (q (ReplayFast.packedGroup 6 0x13c0858199037608a40c1806904b21b5c4348c808333223c0858115009e06640ddc2db00d10666114818300d209641db86d718f904ee09d88bc822b013c0dd810b845202be0e081a4809f013c0578229034a07040cc40af8216045411481830dae1aa405786830a7606940998287200a080c10981bf032a0edc4348cd103fa1a748cc419584b61f72057c22903061b5c0d281c111be070c057819504b2458c43487670ed61fd4418857d0d660dcc651862f108a07220cac195178d02be64f8be1147202ba0e1c6d7076e3b8c12c87f70ff22f1c3e3876b06e6070a08ac229034a1b5c0e08a8c8217042c098811500c60eea085c9d5040227540858229030609c413a82590d1a458c434876b1062114c10486b284e3060c2298a090d1609c450688bd0fea20b435984fd1249042e085820185b60b7c492410b8452060c145810b04b2458c4348767147a1fd4100428b8452060c0858259076e458c36b87670fea15f41b98a3b0ef228fa085ca0706e60f0c2be8a030fee46b43e3810b14110a1e341853b19ea069213ac22904e304cc0d241e38cee078a135c40d038e17da134c2530bc9099e3508265823a1b3a130c3730965095e07684fd0d1622c2128c6a9000508f64e585a312b108a6481822880c73644977875f00c60ca4178417582ea3fda11cc1e51c6d007600e80c08453067401442278ad20ba20dac6c910cd0556116841e817b451c367402981f200a4027c6a902620a7c44792c08053240c05e802901f24b1c02782270dae2a7c55789dd159a06d40998453037e2c045728aef0aaa123409e846902a906d64ee8ad9034e0dcc3b381b50fea19842bb4227809e0c5c19491ad028e053c36a86110dae2bbc54f8acd15ca2c042aa918883fb296c60c90b11985072609984770daa0c6c114825b21660edc3b087690ee61f1c6fe88990541053e0ec8e24817b0704014c9030392089c014814f03fa08e434180bd029a09440c486d7155e27745668aef013604f40548db8847309440c486d715b22abc20d8acc8453301c27a8c00829f00a40e4814f03fb00a4027c6a9001e16fa014c917044e00a412681c90d52003c11c831b009e114c0fe818923c208f41db8afa83fb298c5308a6b03fa0e94499404f844e00a412681c901f206cc114818923c208f4027424d84b2096c548422994c629ac4e981f514d100a611381c90d52003c53d8a7f04721aa40078a790d1a0c6c1148453150624d427e802884531aa40078a790d1a2a0432481b3045108e61138238847b44f484d83351ddd08e6005874a84531aa40078666844f0724354800f065223cc1118d910b7e053e36b8a75153e2bf40c4814e839303e40e492c684470c3c19481470e0a084c0a58031003e00cc8cb82708393240c48b80f9039223cc1118a6f15562b1c57a89d904b6072c113845315be0da40df8ae8844f276456981b303ea2b7a111c6a901f20724479800f161a2dec4fe8a8b16ae2d8c0e5825f0446114c5c68369037e2e4a111c0f90d520724479800f16c62d5c12f8a8b1732155c3448b85043e06cc5c6421f89ea121c8554213801e0bac24941c981f24b1c31085fb08ee0724109821f0b6a0cfc329421f81f2087c4ec8adf03ea2b4a10fca1517fe301427a819284271aa407c800f150d0726194913c837f125c4b485b3039206fa099c6830265082649684fd148908061b9857c83fb24cc4e98a5f201629820fcc2751b79079636b816c8143031c05041e3857e17c20e1c0f30cc906fe2d9853681f3240c07c41bb8dae2df20dcc6d7170d03e60ce80f8832703cc32e90d70d6503e60c980f8836711dc8d6800b10a9064e301924d038219c48da89790da503e60c9812b01f21b5c0d98bc716b2283c0cac0f311be1e9435988290ec61f040ca41b383261b5c56c812b0dae2a346a786d713ba1a3407c865f0ed620c43598503139e064c6a786d713ba03e4346865f0ed620c435984f101e61da43e3884b0ec21f5c0dc8ae508ee153c30c86c5036619dc86541b989fe13c461582a30f5231348d684891faa04f45fa41998dae06620dac0f323de197a0d9c25901e6197c29287690a061f1c25987a9091226fa0d3cad90cbe27720c9c1930712144c2e741a1862e05120cec12b08dd06668858a8c8327066436b812b01f2064c30186810a760c820c9ca8d13ba064c076894a83272b0454f8a8d08a62bb40c9419b971604f44fc41999d6e1b5c09580f912962b0454f8a8d13ba14140768192832b36fc13e90d3178d064e12c82db04fa41041f0419195da311427e899282fb0c4c0ec822682eb12840ba417b9142016c0f241758d3e13ac890416f9a5a0bec12f8b5882571aa400740f99a9e04c2012c1630d61008e9478ddd03ba02fc701400f8d0a000c13280f9004604ac0ba819b001e0a3418c86a108a6269c14886770639008e001817d004605bc8248bc28047000c011817d004a0dac5ea4025800605f407c8295056e07ca011c17d01f2000c3508265121e12540bd8025004505f600780f900061a84132812b063205d414682d108a60a4207dcbfb0822303a07cc00f0006099434280fb01f205d4147805d051a040414880dd22be151c48a40f981f6003c00186a104ca1a140ba828f00ba0a34080829101ba03e20bac351000505ae17c81e281f7003c07d800302361eba095c17d0005) (ReplayFast.packedGroup 6 0x40dc280899e84d3326463b836d189d0906016801d0a9e14d469a82411932293c62780f3031a1f2425a85011381090669a802d107206343e4925b15b508560cf8083011d06360c1876b0502240c12c8aa080f30e2c52b8cc1193a122407984b30f921dac140890304b22f7a016c01d0a9e14d436486c51a6a45cc308802d034e0e2c03c8a5718f62e6c6608c9d091203cc43f84b3123602643e287c9168e08544028737038e410c2ef8c1304d2333203cc1a7151e45cc69a801d005a069c1c583971a6a18fc0818839010a387c7238e431c8a345c0c68078834f153c362865906823f92016c54f0d8a3a448b98d35003a153c29a86c5236218446a791af0b0a0d9404390850aa2439c1a68fc916f230b45158c3b189e31840798911096500762a7802d034e1b1432c8235081600747f741a788ea100a016c8d10a9e1b1432c91730f0e00b411482350e820d4c41180c10e8e0d040e0883f034e4964459402da65209040309119081208d423a80c1038200b40d142718076010c69040a19f0e3d8c7c280a11bd1090688c840a80d319b433486cf0da60904034419383260b32135c021075d023648180028033023400c423f8b6e350c4b841d997ca000c5ee417d9206163c48182e1177905ee0098a7d1276240c16c8a92816743e485a40118c1615740ec801102fa02cc0bd40bf8ab61a5c8c98db3017e08fc1e290c484bf1a942ad8381164e4c741c9919325360e7212bc6af01f1094e1ee823c837f088c5618aa1151e06044a682d9037d094622f8482847b113403b422ba38e14b2111c01305d5087e89e860321e210a423986d4842708fc15e8547056a19ba0a7c313029d0826304901084031be490a844e822f144c08b41fd88ba10cc41a41f587a211e20f7c7130f321364235888d105507561b181728393052495241c3829646120dfcde31a0e0f746f341bb80ca01ac6aa41b99ed21b3a0dbcdf301f106ce783846b1e1d069e443884305be22a20cdc60b0d0243aa0ccc3891d85064e00088fd03de389a0c5c93d06e624fa0c2c13d172d05be20e804882db43d413040b586e202d209dc1890275045627991c8820b121c279917e816b0eb434790190f8a1ff436786110b3901a629e8fb90f0a0302031c03521f9013e0d2802880070944237804f000604c408280030262171402786a900c601a418b85ff0a7a04cc365810302da0bac671406984a63b12031c04f000615bc2e48107026216ec2e2883f02160a7c0e48063173a305452c8cb503ea383c64f40638c5e08aa001c6a90006013c031868300d218345b5406980c601a42ea86a9022a114c0b78223016905be345868d03fa2c6205ac6d700c601a402781150a7e02d40ca91e114e9045603485d50d52088c027806900c6114c70786d714f22d5429f8555086202d44658b0f171e2ddc4648b6707c233740e5825f1052062c0c2881b100e123c248848d0bba105467b40b58c0a45cc27886b31052454c532406380c6013c0b78063009e02bc0e1804f00c6051c0cc80af861e06fc0e84063809e018c29e80af022a070483a80b5032613c4986411580c6070414240af80c6013c29e860d00d2155408a81c1201e02bc0dc868d0dae2d9c0d38b8e822b070436b8b5880c7013c08a81c3022a013c00580690aaa018c0cd81b70d1a09648f08a690326087c28181b312a506de0db91e10312096c45e889722c106de58d8b130b522c5a0cdc19b04b247844e9419b93c22d3c5014115809e14f400580690aaa066c17783e1022a20a44038049081a10742ed886b2139066e0348555009e002c05781bb16aa29e4031819b16122d7c5c08b8304be04f424681b6833715540cd825f14f5066e10f8b6116162e2c0cd8489036f0b1c0db41bb96aa27cc4f889f713f2069e12f821e815f14f42a783c109e21c7c2e8811480d3013c034860d015e1a0c29f900482df086c39440af80d202bc0b7804f0a7a1b5c0e08ca314b6459c0c9416f862e053c027859b11b2042c36b88df032a05bc2b883e1032620a45e38763034d05be51f8a17148e13d410f82c907c102be03480af1515053e194814e815f02bc0dd804e821707541e040af8b36013a034c069015e15bc085816f08a6383c08382010dae2d22100c4670dae20a465c84f907c105be027853f0d0617fc48c845302de1b5c59089ed1682095c4ac416f83121b5c0ca827b076e1d9c44787f5182a296465a82570479042e03480af1516114c08586d7118d042e341804f0a7e17fc48c828908a62d541f088290eea1f6436b810b16ce2d645c78b95091a04f423f852702de1544135406980d2013c0579183001615bc229826d1c1e2a74083868d0cc61acc414876308ce36fc4ab80ed13d507f60c4865a80d302bc545804f230601a20e4c30f0a7a44e40dfc6690e5102be057804f037e070e0e182ef0dae2cec0c989ec8387013c29e84671052237c8b386b2837f02bc0278a8b03770a240ccc2ef022b1b5c1f08b87172a20a424487c102da12c2085c6d713fd02be085804f022a066454e80af13d62ce48d6819309ea2cfa057c68d08ce20a405741998646013a08ac04f0d3209b4545410b809e01a454590bf153a1a346df876b106202be17786b280d3002c136406390aa1a6429e86050caa115420e8732809f15bc09580690262013c11486a9015e018c63f4069822a)))) (q (q (q (ReplayFast.packedGroup 6 0x17c04e8f0b025e374401d80db1e1a00ac1f987570dea1ef409f84351e12025c23881dd118a05740b6c1a71e250576788918d1dfe08d4060413f8056036c78683f30eae1bd43de80c303ba11f2097c0db1e1a00ac785815d1a7a032c1f9813f025d05761fe907e82ab021c69e412f9e16090c06d8f0d01960fcc097413f9eb21eea06ec6eb0e2621cc78740db99da03740ae8155027e3c1402f84c106a6289c677926b01b614f43048647263e156c40a413f9e16432469e81dd027d0576121853d209e03740ae85130a1a13042e9415d848614f48278225020503768648d3d1e0e055478581cd08be032c09f8f0509820574218847d01ba1eea0aec13f1e0a032c015878724d637441aa87571e121bd421a8e7482ab1464289800f020504fe01580b124ee43bc41a412f8862111c0d441299e1634f41f981cd09c63c32092c757018604fa03dcd3d005601ea06ac74d01a9037669e802b1eb102c6218843904863742055d0871e21014601592770dea1ef437887d30a0e07f4266805080ff432469e40518df23c22022c77b137100ae0158f0a807f040c07f80dd098900ae015803f222e34f201fc03f0056153429e8f0d048605b201fc0451e0e117c0158ced0226014469e81cd015601fc02880ab016233b40158113008a3c1c0f39005074e081c77f8817007d01460228f0708be00ac67681131a7a0734065805100ff413c05490551c4610c400f805b024211f47828e730f760d1c03f405199da00ac0898d3d01960114783845f00d60e9c8028ee103fe081c02841138e5641d437240519dfe4aac77c40458056445c01580511c46090c827860d1a7a0114676811308924012089d04f0e2e090a028c0511a7901160158ced008a388c028c121025e39cc78684e302b50116121904f089620ea015c02b1ce601440228f051ba205747868129024a34f4711907f1e220f3c1fe811306723c0a089cf0709a607740338f0f1e0e031c044815502263c2421a930482ab3c4c062864102a9057667680451e0a01440158e730dde34f40908e230982017c19f854d064204041a28581040607c2015c02b02b7240c08f402b808a3c144818ff720ce007c711802b09c63c34097809d9de234f2015cdd11206419c71180430e123aec0a880511fee077400f84cd018e3c1c035802b1e121dc41e78081039900ae8338e2300861c2475d81511fee033c019801f006200ac781815d0ab23be4117815b013900ae7fb802b0e861a7c69740cd846a11cc6ed405387ea3c42028cf11008a3c1493a8d3d1dfe37441fa87450dea1ef49978f0e808f031c45c809e808b01141e783e9010a34f2022cdd1008e01140ee8d3d087201440f382050dfe1ef441a405186723c0c0ee8d3d00ca10e40638089106a1edc02882550432014a028c33f018e022467680511e2608b4029c04d1e1d01461e9854d005901160238d3d1dfe37440be84390df61eb43dd881d008a1e840f381eb1dc23c4c77c81710c8608ec0ef8f090baa0332023cdd11fde007c02980511dc2388c7888575010a10e402381dd04d209bc783879307fe0de42568f0c84df10e4063833a84d310e4023834706ee1e3c3cc8f0f0f2213642668241823639ca0eec4611e1d043621c846c813b02240ee810d03ce3c4c04e822d20ed087e8fa809e842b1bbc78641fb899a1e420d4cef31e11069e3208f10807f34f401f8ee082fb429c3a2416d825e388a08cc3f11e21023e0f0806f899e3c3a031c9030006259a017c921000620e2016d031001e0006017806f023245cc2a7802d04524514362801d010614d469a90d50002018c0b680c108ea040c047416d805620fc79e8e5e80c711cc69184271f6e018a000c54f0d8a435401686a9003a14d469a91730002025c276847302da10aa000c54f0d8a435401686a9003a34d40be8001107e05b4098417d8a9e1b14017806f003a041c84581fb0b0500062a786c521aa00bc8b9802d04521aa400e8d3500021c9c0d4816c800345cc69a854f0a6a00740168229010645140378119005e18fc08180011c9202dc72b8e5b1a4209c47288c231852104c15388c4805f01bc08c91730a9e00b411491450d8a007404186a90a6a34d431f886300c223b41cc8001005e0d4c86a808f02da04c47288e571cb63484138845f086a23142818c1e82db188c6ed826e811f000472e8e591a3e395418f844d086a1382037c01d22e600b411480831a6a01bc030808e80df45cc016801d0452020c03741199a6a007403cc07913ea14e45b64079858628740768986805b069c0168183003a34d48b980790ade0e2c0b6817d120e28d4636916b0232320a0bec16d1a6a45cc00e80790ade0e2c0168183107205f20c6ca1101e62f220bec17d031a098433091430af5063661d818d0ff21dac140890304b22f220c6cf5311c2329430f8ca082fb1f143e487f50ed63af20b6c079005a060c00e854f0a6a34d48b98b9716fe2e245bc817d091209840b687c515161fd430f88e1173d01e6016801d0a9e14d469a917300f22e6c5008b9716fe2e245bc848906da05f448d8215162105f669a883880f334d40168183003a153c29a917300f220e469a8adb22e634d400e8241005a060c0c68c2d1456040c0be82830ed21cd40ac80990872384471a8337043d06368b98d350a9e14d400e824104d200b41b6818d0f92) (ReplayFast.packedGroup 6 0x31c021802b024a1d5c21a90a71e1220dc0b88f0f1df2118406683391e263c0c0b28018808b005400b80611fdd005e00a9275008e005c012cd3d0076388c01180d11ce6033c01588250252046a011c015008e3c2c01d8e23008600ac0118f0d00a20d5401280451a7a04943ab882508621bb482f80f70952014c00b806108120e62029c03b1c46010c0158f0b002a008c7868051004a011469e87570dda417c07a827701ee12a441281e7024a10c40239127002e018488f857f00a63bfc0f590d91df1014e2fe9246802f079c04c8017244a07b2022c01521a23c2c00a80231e1a0144012803b1c46010c0158f0700a603dc38887d50089014e78380231e1a01bc7858051002a0d54029843109523c444b780550c823c4c23984292232353a02acf0b1e0e117c00a80231e1a014401280c70056120c3dd87d10d5a1422029cf0b1e0e117c00a80231e1a014401280c70076388c021821e804b0f640128f0680a3008c78680151e1600ec711804300563c2421a80511a7a200401d8e2300863c2c7848435018e027c37f87bd1de501461f9812480473c2c01d8e23008600ac0288d3d00463c2421a80530249008e0288d3d002a3c2c063803b1c46010c04c802b000e031478381cd04a6049441286eb0dda10c40f387130e4a417c07b84a91e1e20ac739811b223a00c443d80e31d76057c0a092a505da008c8b740518dde0056785803b1c46010c0158f05028637ec69e86fb211e1c3c00a83d107ca3c1c786810100ea03dc2548050802b3c2c7828dfb0df61c3c847802b028634f401d8e23008601547868015095212ac03a80f500d63c1c080805080d737ec37d8793211e1bdc21c808900d603741a3879101ce0ddc36c868f030e16e412e8edc80eb00ec71180d101a639cc75d8e7b223a07ec78340159bf61bec38780c70086043400a80f680ab37ec37d870f018e12b416080150219011e78580c70076388c021802b00ea3c340238f0507ca12b46fd810d0df60054088404780ea3c3431f8f0b0076388c02180551e1210d422e8119008d015606a835300ea3c3431f8f0b0076388c021802b004a3c3c2308047118a10c469e84ed00aa0ff442840d580ea00ec71180431e163c1c22f8f0d0c7e00ac46292751a7901d631f8f0b0076388c021807501aa040478380dd0dde3c1206ec45f01b90406063803b1c46010c01583ff09c63c3c739804d01a21c5484f905f1bf6027c07b8f05086212a402a8dcc81ab01d431f8f0b018e00ec711804301aa3c1c1ff86f91e1210d422e809f0dfe1ef424040d58c7e3c2c01d8e230086117c06a8f0501bb10e41e8804681ab1bbc03ac63f1e16031c01d8e23008600ac69e81431e0a01d43ab81250dea10d43de8f09000e03141288f06818b0fec37c40759e16014c69e404d8076388c01584cd09c64c4473940179a7a3b8401580751dfd001e26680970056022402683cf07f610047838d3d03763c2c78880cb0eae117c375879907620ed400a80c5000e11cc7398f0f002e376a026c4cd0076388c015804d004a138c7878e7302c648f47ff86f10eae1bbc69e404d9e1601340aa402391da008a026cf0701aa031c015803b1c46010c03b86eb1e1e01ac044809701ba11cc0608017802e08640268f0281bb3c1c22f84cd005600ec7118043018e01dc3758799076a031478840078056001c06dcfff01b320ac78740d59e0e0f6410a81cc804b0f3c7878025010e0352012c3cf06aa1be406c84ed0a3a14a478584cd0076388c015846101b6009473940db879e00ec27181291c5601541cc40d9879e1be42668471088e3c2c6e880c708c2035c73980870251035e044803b1c4600ac06881631e46086445740d59a7a0f3c37c84cd0076388c01e802b1d76035c21884471e1604a46e880c71ce6054406a809e81af3b241aa84710df23e342b184ed10b204241cb86c5116902c60af8f0e80af034426c8d191055014602890d100a20d4c785803b1c4600ac69e803d0196015c1e2845b1e2202761fa88c3004d015e7858d3d019600ec711803d00560f3c1fd80771e223f9437a883f0f7a009c22d84630422030478982630c5204c411a8f111dfe19345824027907e120c8c686411dfe009c789405180a23c147858f0f08c2015c69e808f87fe021202bc02b07d249dc065807f0dea3c243de809706b620d424184311e22015c893407fa4ee43bc0fe405180a239cc01d8e231e0a3c34256802b1e1e13444d040578c82098c7894051a2263c147858f0d07ca00ec71184ad1a7a01062058050807700ec78280411ce6035c78580b100fe21f469e813f00ad01fe1e68d12808300ec78280db1e1a00ac03f80d91d76023c8648d3d0082037403d408f80763c1406d8f0d07d63c4203fc03b1e0a036c786807f079e0fb483f8d3c80ff3c3c0478ebb01b63c3401584d110e61c747ff87d50de2141c254807f00561d5c02bc0571ba1023e01d80db04920a74755810302020174380405f83de3c3a01dc03b1e1501160378506807700ec78380db1e1a00ac1ec80450f76429c02f8f09011e37443ab807e811f111c121404580763c1c022880f01b63c341ec845f219234f4065847d08621024935405f81b63c341ec908f011d011602f84a91e0e036c78683d908be00ac0378ab70a0e1af41c487cf1e221e6402283b480bf12f406d8d768077)) (q (ReplayFast.packedGroup 6 0x176476789750cf62bbc7038153067a04e409e8307155d01be901801280d3275c0348017157205ec037884912762ad407780691fca13c434a80130e5229f441e8aa280df275c034801305ce29f4549893b11ea1d84034876d04b20b5c49d85a1156e236c81a4069958601a40d84019817e0e04823860b24ba0062034c02d020d009634b89a50b0d00460128010809302fc84b4039814e292200bd07b0a6a051c481806900de21ac2f683c1002e012406088d30da61b54038862d0c6e08d411d800f0ce619a4952829d029200c400f803320aa10a42a780811c1e00e4044c387111100e627881ab011604b401c808881170cf401790a10326022c03a895a8117000c36b872c811300ac96080ac8103020428d82ab00361114002833d008602b2037c0691206051c29a816f009202a423891a51a5e003c33981c9003e01bc0408813045206fa037ce0f102608a40c0804480d3051c29a8317028a01bc04480690a56022c2118473234a052436a800f0062007c0528339247635bc106408b8a6a41ec03483170116486c334888080d314d40349074811714d40a3806f011214ac214803302910226252814880df0c5c29a92a50a5e02f433684a31fb611cc037842880ff11ec470836f11ba110203dc4df12062eaa03bcd61174501d65888b43163a096416c810f04fa1da4373813480df0c5c90d406b920606ba033c38900e500fe1c4853b110a144c02e803e80cb0ef434a914f25921c842d0867f0ab64554032825f00ce46cc4d29017056a0b2a033c813208e129c1e282132325019634a914f0e42168430588f1059e2692030c6950d3e146a02fc9030445016e12c811480af490c2c24055801e014e48182ea809b06345ad402d8c060134301802d0ca1014607d8c1a809b153432c8681064100062a680008087010c02082d700971c844a640478d5200ae020802a808b20e450f404392060672020c04122a2240c021846f1541010e8a8800e8083454416c82dd007b003c547403b81de03b45a9402b920611bc4b5870712ed009e44d80f8804b157405d8197033e09cc21280368047156c2c1880b0c2d006647890970c2e01846e640178e1208aa00ac53d0451002612d8856800f3c2c788803b1c46005469e803d0012001c784802b08ba032c04e40158012434400a8f0d1e16001c784803b1c4600ac782804b06920f9421984ad06ea1e3c3ca878b0fa61e5c2ea8f110262142a00ac08f00133c2c0048f07000e3c246768015002e37440638435260e0f6c78840178e56044c2258d04802b3c2c0038f091e0e119469e81cd002d00260048014802f001c784803b1c4600ac01e80cb00fe01dc78286f50f7a11f421884350f0e3742004c4cd0012001c784803b1c4600ac08d911d003e038c0708ebb1bee3c3c2998fef0a3e07344c589290a2605a200acf0700de3c32004cf071ce649fc00b80151ce6001c7848f070032078400487150f561e6c28e8f0f0a3e3aec1e783d5029500267838e730076388c0688008803300ec71180d10056036c3cf40179ce63c1c0038f090076388c0158d3d007a00640e6801703c100669408e72802b005478540178f3e1e8c7ff86f51abe48f200ac431000e3c2421a84331ba21e1c782400980560362003c0971e1600247838471018200ac7858015002e002478384711e22056c73980071e0a34f493b86f30eba429c06580650432006477f864d049500660ee82330e8e3c0c15d8ef8801300ac0038f05002e34f493b86f50f7a1bac3cc90a70196019400a80091ba2039c0118e730236447400f8ebb011602c422f80071e0a025c3ce8219018211cc78980190c2a088477c81f51dfe10c40fb4023802a008c01580071e0a005c69e92770dd61c4c06c40238076388c06780d1048100560038f05005600543759277002e34f200ac4cd000e3c1400a87990e261e44783804d1e1d005e00491171ba100260038f050012133400b8f071e16031c21c879108be0f447f14017802e023c00a4017801202640038f05002a00ac69e80c3002e3c3c0268fff0de202aa00bcd3d099a001c782803b00563c1c43b823d0dd61e640d982a4801300ec71180171d7605440044017802a44747398f0f02c600ec71180d100ce02240038f05009600ac78580c7002e118478384710df222bc1e783ff0432414403d401787a2117c41584d90e3a1e8c1524007802a00ec711802b002e374400380c51e0e3c2c00480c702a23aec3778d3d039a08f4375911d00be39ca00bc05b088e029200acf0f002e37442068f0b002a1cac224854e802b34f40658014802f008c2388f0d0076388c785800902a23aec00b8e731e1e031c23084d101ad008e783803b1c463c2c00481511d76005c739803b1c4600ac787845f02c6015a00bc0df25ba153a00acf0d1e1200ec7118d3d007a00ac78583f308c201dc46286eb0f32005c00a8f05095a1cfc0208f06802f3c24239816c802b3c347858d3d07e61184015803b1c4600f403b86f50f7a11f42188e030a3a34f47868f0b07e600ec711802b007a01dc37586f50f7a1f8c23080151e0e133c2a14015804e3c42004cf0b008e002477f8f110c9a2772004c0450076388c01180d11ce60054023802503ce00241e781cd02520d4c8cd83c48013011469e8015002e018401d8e230046034c75d809301a239cc00480cf1e16) (ReplayFast.packedGroup 6 0x3e4016869d0ce219d400b86a9001e411c40991190056052c7438023007e02ac7b281710dd20cb436a40ab81f2060c016800f13c604c404581e50171008e35482eb0056172c02b8e8d1aba03fc71d81210045019634f808b00062c540578043061e060c01686a10d3a1a1c338800f00ca02ac359408f8dae023a057c0030ce2095a053ca8d05b6283a032cd270b95018e34f834100dd00de0538227006d000e4818002809f003c032400380064b1c0e0800f00c6032c06680af009d0336481800b0196215421f40cb8dae01aa064c00f07c202ae41486d70ec6023a031c00f00c5023e0478a8c8043083c9678021014a02aa063c259008636fc3b0876d0c361b4a062c6811a4a4af205fc00f231d02368238813094d01f604180870b11019e07988cf050100660078a85128640c428a85a10032019c5744019a062009c1e7801900fa240c54b407d804e010c2788add04b21a4c0878ad1090e3b043e684dd075a2baa033cc2700ce2b440078029150a40c4278802700fa010c13f407d801e1ec2033c06b184e2b444818029152e009c1b885c7184e15bc01383cf0b42047c1a583971d42043c56e402780fa009c0338cc51b022b02039c02d1369019e03e8027005a041c6c08af0804f009c0168107005a003c0338229122e01960328e0f0205019e00e808d00cd007600784770a1e0072033c18300ce00b40078c0b1726292c654825b00e6324c27a85e080e700b4007828680cf00b400791ad1206000c5e98b93149632a48a587690f8e23a47078c92804f003c5ca8ac10182009c194830f1206000c5eb8cbf162a03e40c181f3195a29348a587690ed61f1c41888e9192e019c0458176804f240c0078b95018202fc0018cbf0a7a009c03983a31959030648182db17ad02fe0078b951206000c65f80f900e632b431e84530a1e293464b80f3137e040c2818e3680e730340078b95030642cc3b588310ed21f1c05f817700ce01cc3bb8c96817f13f44df40278d02009c06080f90cf219c431291db0d9d01f603e86d715e101f66c08068800f001c7aa821d1eaa3574064824521ca01f2054c063154101ee0358613160501368b1804d00f5023e0ca80a880df005c34e86a1011e02fc34a811f0e9601bc960823f03b21b5c550406f86861a8405f874b00861a5433a8673001e01bc0148af115ce030c5ad8a11007603b412a9267045e0c145d540c38052043c54789df04b208dc8ad820b15b60664034406f86861a7435080bf0e96047c04786950086003c061806f0076022c49340c38916095201dc06f034214ec4858103007638da060c20901f102fe184886c8003000467a40bda16624ac82d40bb96fe280404d8b1080bb0a34081853b04d601740d081a281731b5c54688df24ae0a0a05acac10dae2bfc630823116f2184c2ab90bb0bb5004600882f28163124c5d540ad830a2da2055d0e1042d029e01a86010ad6075c05340a984f62a32053c37b0be5027e67186ca813b47ac014403b92ba00ec50380f113e1025e0e389a281270f241e580350389023e30e8d710685022e046808f0dae022a047ce0f011e023431c408f805a15c2045c191005a0aa2037c54d0341019603286950d4219a408b806f03a20cfc762406f801e4b0404540658a7a01bc36388bf011e09e4032408fa29e045c047408b8056022a037c117229e01bc0e8808fa582003c015890301170bac0178e3a80df003c8a7802b00de09e496086d3066e33e2037c53d0d7e22fc8a7806e81031e0c7f8406f8d7e003c01580652582014c67c406590aa030436882330ca9003e8e1800e8097192c0354025a1ce13a498681748033004c2ad80fd0d3600642c3802506b206f2024c31703a500a60259169009600a461380491199012e032894c8053010c0378023128a00a40c5893f096a1f243b58049126a42d46df8939226a24da014c023128a00a4046894c8053362c011804900520b5c031804a805300a44a68049011500a6011806f00922084014406f80ca2534037834b126501be032894d0d2a01bc394893880df01944a68049126a096c011894503121a54491853d002e12744a18941091a01bc03580810cd604ec4a3888f129101be4918017128604f434a82ed029a079c024884304da309c4a48301119a040c4374065804602344a2404980ca01bc02440658092251c6c0806900ca24fc01189450d2a16844a084f3016902062e3914f00d10196009812b0a2e2532024c12b1299008e016806b010236040118947009224f4016806b011e250434a806908f60eb42e083f9259224fa011c08f0045012600b808f0c12404c049894700de01941c08048812718240728017011e404c03486090a7a1634100809312820eb43408fd7128624640da8923119a24e40a6813d1c2d024e28a8890811f00b403585a101031b5c4a640238ab600b403586d7129a1a5490180fd077a1a6c0099031259200640118587004a18248d481bc80234c6c008407181e604f48cc8dec80d7252c035808100d601c413b808b984e040a035c06b15b2114c045406b93ba003c54680ed160a01ac281808b235a005c557883d15dd022e4ee800f15ca2c144818a9f021e13f411b8a8c80e301c434d8a9e80e327742d080710103470c546407195ca043c14d82d904b223d407687610ed21db439a87c7206a02e418d8ad90a2a))) (q (q (ReplayFast.packedGroup 6 0x46011801119f200240258cf2804b000c41c4009868219fc342802b12060022011c67f0d0a014a004c6c10d021b0c33f86830d7e1a140818008803f000c90b40118cfe1a140154009805e027a002c605002e1fac39c80808003000c0078695151e000c34a80170012000400285fd0d3e008c35086710cea003c3938d4f00ae0d941bf818321b20044021804d0ed21f1c1c880f313bd002600286711a4e001400086950d3e1a84338800f0052018408f85fd00fa0bac0818160800b000414f80090d2a1a7457f80230d421a7c00f8107000a0eb4012838b072e406c7d287c51ed2024c3fa8fb31e423d042cb8036804b002434a869d15fe007c08380050002008c34f853d0bfe080428d8024803f005c1e7802700121a5434f8fc90d3a2bfc00080230d421a1c3348029008603c46bc84f70f7e007c0198bdf17ca115c5e040338f961db412c9323021e0ac42cc84dc803f010c75c853d0bfe24648f58baa80131a5434f8ae680031a7434a8003001200049608023002e000401986950d42000c34e8aff0012007c34f8fc90d0e19d4014803d01e232ec659803b05fa086c639403d800600a40218d791d721f143df880522ca2a745f28bab012e468201dcbd1197632cc36f8b42804b13cc7de40018002009401cc6050d32170a012c6a10006002408380330d2a1a7457f801f002e1a7c7e480230d0e0e2c012803797be016c659400180661a5435080030d3a2bfc004801f002e1a7c7e48687079e013c0138001006e33345ef8cb3026e096423490150fb6468c0f440378d2a1a840018017001200cc34f8fc900462a84000869d009e1a540018aff003e003c8b287ef242e2c0c6a28ace800319a4007800122f100ce34a8031800600f2012c5bd205a096454e810517a100260048695005a2c12004c695001e002401280310066086c58840338d2a1a7c00b8fc90d3a2bfc350803304362c72019c5570d0e096440d878d0ff6201444a840d0c4a086c5a18841166500c634a821b1695009634a869f004a32ec01186a1153a003c04e8a8a804b1a5400b869f1f921a7457f800f0d421a1c5478557002e009412c878d100a2a6c44a4025802e2f640188bc08013005c34a869f1f921a7457f802d001e1a84343867500122d6c5cb80771516155c0128b7f0822135421e81391d0e2da2012c557002e003c58a830f140202b42728b688013005c34a869f1f921a7457f86a10d0e009454e8bd90c2600c45e08b150d2a1a7457f85570d420c3c5088009175500c630985570a461044404880d0ffe1f7c12d91a31755009600b86950d3e3f2434e8aff0d0e19d412c80251606155c3c688052342225418181c713460142012c259002e1a5434f8fc90d3a2bfc3438b15004a32ec2ab878d100a0c0c1878c08804b0274011c6950043000c56d401f8aa6155c66640158e5200340018017000e0ca448191ad00520c3c00786730cea268c74382490296007c01980a5085a005441c80450042018c011839f016e2dfc5e08c7323d631b2011c00f004a0682010c003001e0d7c05d803909ee47ac03a8bc10136284200ac017029600c412485b50a76227417b86d50c164732006cb2b11a5001e4478003001e00540108023053e4b0401b8021001e00ac0f380150042008c14f92c1007e0ca419583390c3a00ec0018aff001e2a3c0358acf15f209347058183001a0264395824300fe277c71d80ed000d00fe01d834300c610da01dc003001e0c5c01bc1a5242e010c777402380aa008634a87290d364554436811c802b4c6c2ae85fd0006003c00b802d024e099c08581e3002a0f3c6c0802700520bac0158ae701862a3c508803b01da491c93380b0802b049c6ee855d0bfa1a0400a92910da9005629d88b480070054011800303360c5c3058037235a11dc0f98339004100de00180230342240c00786a905d614ec08180470a9a00b40458238802b008c00181a1002a067c29d819b062e182c00b86a9001e4c6c0a78903007e053408582eb0206047c037925f006e21aa01fc00326360992012c2eb2265008e0018025004600d658a833303e5008e001803504ae008c48080030cf219dc02c8017004a00d401f814d00161df408f80e880b3000c012800f006a040c304853f036e0e3c0514035800600940078813006a1e0400d4035801e000c012860900461a0400b81d503460e4c02c8fe6804b008c0018681002e003c07c803f00ca00942fe855d07060afc0fc817302d6278a012c02508a6022c001802d007e04c403280f90306019a012c003005a005c01f813100ca03e40c1802300ba0acc01a802509e2019e02180c880bb00fc032800b10d6017201ac00f11be00d202ec003005a00fc03280f90306008c3408017001e07cc033855b00b9019e2d5803480cb0cac01186d280bb003c40981d5011a48aa01fc0230e5100d604586d7151a065401a80a701820b6c0338bc6806b2a340458131017227ec41940238006019407c86a10d3a1a7c3438675002e1aa4007909500461b1436385fd0b0204c404580430d6620a401a842d00ba00fc0819119079e010c20384170daa0ca419b8339035a091c050405d8086060c016869d0d3e19cc0078083079201e426480eb00ba213c05a4079801e040c030877f00f2397a01ac76301f2060c01680350066070c04740238d3e1a8408f800300ca) (ReplayFast.packedGroup 5 0x16d448180010d9e1b4c00b80430146040c70a8e390a3e38cc239801c8007000c01380108007000c96080110142154c0098063007e008c17f80208047003c02b803f0266114c026807b00ba462448180548023003c00980030142154c960801f1dc61fe43b5801f0006016402b802305020964008402383123ac402340198086040c28d85491c6d004e0098d810032003c01240138032004c0068024803300146138029072a03ac707802b0126235c29d8033004600dc0168019010a048a01bc033012203ac01986dd0ce6383c46b85ed010a0112019cc27005201041ca80eb1c1e00ac04988d70a76021c481811f02c212dc0918019005a00dc731801f034a2794777402d810203b403f402b9c1e309c02f401d807a361a00bc51d0299004648180a8800b00e40068063002e10c4015800104f200142fd862103c6073c17a81c1065200ca002c02b00021b3c0068017002201340158411000a026c0168003001e184490988090f8600941308020800b0034026802d0006007448b847700d2001405086110b7a167a015c01700220034016800300561844313862101420134208921310121fcc470807280571944303802b04f225e4368402b8dc2194430385fb005a01cc006869d01421a1c33a801700220134001855508a6003c47087ef1006416401581c71346027c01d9323091a49f403a403b8116023403081890179001602680690ade003c00b8477122e114c0088611014216f401d8005012e12bc04081890105001623b862d0e3e001201dc069122e02842de80170022114c34f856f0c0e0c5c04a803b029a01b404b84da812b33540168313001e029404a824e814b09e40bf80008147003c510400380062be203dc00300f502860018afe813f000c5d0409b80063f2204bc00303b5024e0018166811f000c648408d80063022045c0031721020e0018b348103000c5bf407f800628d203ec00313dd01e60018bc880ef000c454407580062eaa037c0031805019e0018a1880cb000c558406380062b3a030c003168501760018ae680b7000c5884059800629da02bc003151d01560018aa080a7000c524405180062842027c003148101360018b0280134604004404b86da01a2013c60d0a7a009a023c1890505011603481b905a900fe00b80108013002405f403d801207e201dc0091fad00de00490748067002495b402f80122462013c0092009008e689811b0936132200cc47b00d10046481800315e2003c54280112062144428a8d8100d213c400c8bcb1486321c6568259008600b4292837119510066014801923d62a5a00cd0310a2a2b42008c63f0031002600880090edd)) (q (ReplayFast.packedGroup 3 0x5c0ac80150505005e033913500a1005604c8089002d004e01f80410002013c933806f226a031c03c401185de001e002806b001e001c18b8057003a182c2da80110002004c01f80150042240c00f4021809e010c933401f807e005400f804300e1007e029809d00a1004600280110c160c5c2da8013007e00540f981790636055c02190b51bda1da409e87c700fe013c025925a803b001400180770bd9001e0218007003a013401880150396004c01f90b501661d9c18d8805060602848e286110bbe018a00ec013007e0054007805b24ce01f200ac01500c9005e013801e8023000c0cd860b062e0054009800f007e) (q (ReplayFast.packedGroup 2 0x19dc33880090b15000e00280028003003c02b8007000a009c009800108ee05e40058631006a000a000c013007e0044014804100020234047807100a5004e003853d000a00bc5b986090005004626680110002003c012818f00310046003801100520104007802500263ae46bc87c90e461cdc3b58135021e) (ReplayFast.packedGroup 1 0x34000800f0006001c00e869d0ab61824062801a8007000c00080070c12264429f838f0092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29933 : (runProg 6 (evenMask 217) (s29933,get4 s29933 0) p29933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h96 h104 h111 h112 h116 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u96 (R u80 Z794 80) 96) 112)
  have u78 := (R u112 (R u96 (R u80 Z800 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z804 80) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29933 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1114,(R Z4950 u78 78),Z1114,Z1114⟩,⟨Z1859,Z5548,Z1859,Z1859⟩,⟨(R u126 Z2807 126),(R Z7032 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4112 u78 78),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5078 u20 20) u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2054 u48 48),Z5747,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7236 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4524,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1485,(R (R Z5187 u20 20) u84 84),Z1485,Z1485⟩,⟨Z2257,(R Z6666 u116 116),Z2257,Z2257⟩,⟨Z3382,Z7582,Z3382,Z3382⟩⟩,⟨⟨Z859,(R Z4823 u76 76),Z859,Z859⟩,⟨Z1744,Z5373,Z1744,Z1744⟩,⟨Z2605,(R (R Z6875 u104 104) u111 111),Z2605,Z2605⟩,⟨Z3608,Z7753,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3840,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1139 7),(R Z4994 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1909,Z5654,Z1909,Z1909⟩,⟨(R u127 Z2853 127),Z7089,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z270,(R (R Z4178 u20 20) u84 84),Z270,Z270⟩,⟨Z1347,(R (R Z5100 u20 20) u84 84),Z1347,Z1347⟩,⟨(R u121 Z2125 121),Z5781,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7270 u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z548,Z4716,Z548,Z548⟩,⟨(R (R Z1578 u32 32) u63 63),Z5232,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2313,(R Z6746 u116 116),Z2313,Z2313⟩,⟨Z3437,(R Z7610 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z910,(R Z4859 u76 76),Z910,Z910⟩,⟨Z1764,Z5413,Z1764,Z1764⟩,⟨Z2651,(R Z6896 u104 104),Z2651,Z2651⟩,⟨Z3649,(R Z7798 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1175 71),(R Z5019 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5675,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2884,Z7146,Z2884,Z2884⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),Z4284,(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1379,(R (R Z5135 u20 20) u84 84),Z1379,Z1379⟩,⟨Z2177,Z5826,Z2177,Z2177⟩,⟨(R u126 Z3205 126),Z7333,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z620,(R (R (R Z4759 u20 20) u76 76) u84 84),Z620,Z620⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5282,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2412,Z6811,Z2412,Z2412⟩,⟨Z3501,Z7661,Z3501,Z3501⟩⟩,⟨⟨(R Z967 u84 84),(R Z4881 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1803,Z5462,Z1803,Z1803⟩,⟨Z2672,Z6922,Z2672,Z2672⟩,⟨Z3708,(R Z7833 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4038 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1250 57),(R (R Z5058 u20 20) u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u7 Z1986 7),Z5703,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),Z7176,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4359,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R Z5160 u20 20) u84 84),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2223,Z6106,Z2223,Z2223⟩,⟨Z3322,Z7491,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z722 7),(R Z4789 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z5331,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z6850,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3563,(R Z7716 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z1073,(R Z4922 u78 78),Z1073,Z1073⟩,⟨Z1827,Z5500,Z1827,Z1827⟩,⟨(R (R Z2744 u54 54) u61 61),Z6993,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3805,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1119,(R Z4957 u78 78),Z1119,Z1119⟩,⟨(R (R Z1869 u104 104) u116 116),Z5557,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u126 Z2815 126),Z7045,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4130 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1322,(R (R Z5083 u20 20) u84 84),Z1322,Z1322⟩,⟨(R u57 Z2089 57),Z5755,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),(R Z7252 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),Z4560,(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R Z1497 u125 125),Z5198,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2267 u48 48),Z6723,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3388,Z7591,Z3388,Z3388⟩⟩,⟨⟨Z882,(R Z4840 u76 76),Z882,Z882⟩,⟨Z1752,Z5380,Z1752,Z1752⟩,⟨Z2611,(R Z6883 u116 116),Z2611,Z2611⟩,⟨Z3613,(R Z7764 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1146 7),(R Z4999 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1920,Z5659,Z1920,Z1920⟩,⟨Z2858,Z7108,Z2858,Z2858⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4184 u20 20) u84 84),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1358,(R (R Z5106 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2136,Z5790,Z2136,Z2136⟩,⟨Z3071,Z7279,Z3071,Z3071⟩⟩,⟨⟨Z555,(R (R Z4743 u76 76) u78 78),Z555,Z555⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5250,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2330,Z6756,Z2330,Z2330⟩,⟨Z3445,(R Z7618 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R Z914 u84 84),(R Z4864 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1770,Z5428,Z1770,Z1770⟩,⟨Z2657,Z6900,Z2657,Z2657⟩,⟨Z3661,(R Z7806 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3992 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1206 u32 32),(R Z5027 u78 78),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z1959,Z5681,Z1959,Z1959⟩,⟨(R u64 Z2895 64),(R Z7150 u116 116),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4301,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1387,(R (R Z5143 u20 20) u84 84),Z1387,Z1387⟩,⟨Z2187,Z5855,Z2187,Z2187⟩,⟨(R u126 Z3209 126),Z7356,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4764 u20 20) u76 76) u84 84),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u1 Z1666 1),Z5307,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6822,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3517,Z7674,Z3517,Z3517⟩⟩,⟨⟨Z1027,(R Z4892 u76 76),Z1027,Z1027⟩,⟨Z1815,Z5471,Z1815,Z1815⟩,⟨Z2680,Z6928,Z2680,Z2680⟩,⟨Z3715,(R (R (R Z7846 u104 104) u111 111) u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4056 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1270 121),(R (R Z5063 u20 20) u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1993 7),Z5713,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),(R Z7183 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z436,Z4375,Z436,Z436⟩,⟨(R u96 Z1433 96),(R (R Z5166 u20 20) u84 84),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2237 u111 111),(R Z6286 u116 116),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3339,Z7516,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z814 1),(R Z4796 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1718,Z5338,Z1718,Z1718⟩,⟨(R u121 Z2550 121),Z6859,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3569,(R Z7721 u116 116),Z3569,Z3569⟩⟩,⟨⟨Z1077,(R Z4931 u78 78),Z1077,Z1077⟩,⟨Z1831,Z5522,Z1831,Z1831⟩,⟨Z2757,(R Z6999 u116 116),Z2757,Z2757⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3822,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1125,(R Z4964 u78 78),Z1125,Z1125⟩,⟨Z1879,Z5574,Z1879,Z1879⟩,⟨Z2825,Z7055,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4148 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1336,(R (R Z5088 u20 20) u84 84),Z1336,Z1336⟩,⟨(R u57 Z2099 57),Z5759,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3033 57),Z7259,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z514,Z4610,Z514,Z514⟩,⟨(R u126 Z1533 126),Z5206,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u112 Z2274 112),Z6731,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3420,(R Z7595 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R Z887 u20 20),(R Z4845 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1756,Z5388,Z1756,Z1756⟩,⟨Z2619,Z6888,Z2619,Z2619⟩,⟨Z3633,(R Z7780 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1161 71),(R Z5008 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1924,Z5664,Z1924,Z1924⟩,⟨Z2863,Z7130,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z314 7),Z4224,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1365,(R (R Z5113 u20 20) u84 84),Z1365,Z1365⟩,⟨(R (R Z2159 u46 46) u58 58),Z5804,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3091,Z7308,Z3091,Z3091⟩⟩,⟨⟨Z562,(R (R Z4749 u76 76) u78 78),Z562,Z562⟩,⟨(R u96 Z1633 96),Z5255,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2346 u125 125),Z6760,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3452,(R (R Z7625 u104 104) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R Z938 u20 20),(R Z4870 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1787,Z5445,Z1787,Z1787⟩,⟨(R Z2661 u116 116),Z6911,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3672,(R (R Z7815 u111 111) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4006 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 Z1217 96),(R Z5042 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z1972 u104 104),Z5693,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7156 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4322,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,(R (R Z5149 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2196,Z5863,Z2196,Z2196⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7371,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z657,(R Z4774 u76 76),Z657,Z657⟩,⟨Z1680,Z5315,Z1680,Z1680⟩,⟨Z2507,Z6833,Z2507,Z2507⟩,⟨Z3524,(R Z7683 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z1046,(R Z4901 u76 76),Z1046,Z1046⟩,⟨Z1819,Z5479,Z1819,Z1819⟩,⟨(R Z2691 u20 20),Z6961,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3727⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4074 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1279 121),(R (R Z5068 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2016 71),Z5722,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z7215,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z456,Z4472,Z456,Z456⟩,⟨Z1459,(R (R Z5170 u20 20) u84 84),Z1459,Z1459⟩,⟨Z2242,Z6470,Z2242,Z2242⟩,⟨Z3355,Z7533,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z843 65),(R Z4804 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1726,Z5355,Z1726,Z1726⟩,⟨Z2563,Z6865,Z2563,Z2563⟩,⟨Z3585,Z7735,Z3585,Z3585⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z4937 u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1835,Z5527,Z1835,Z1835⟩,⟨(R Z2766 u125 125),(R Z7014 u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,(R Z4977 u78 78),Z1129,Z1129⟩,⟨Z1895,Z5581,Z1895,Z1895⟩,⟨(R Z2849 u63 63),Z7062,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z247,(R (R Z4170 u20 20) u84 84),Z247,Z247⟩,⟨Z1340,(R (R Z5096 u20 20) u84 84),Z1340,Z1340⟩,⟨(R u121 Z2117 121),Z5766,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3047 121),Z7264,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4644,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u126 Z1544 126),Z5213,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u112 Z2285 112),Z6741,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3427,(R Z7603 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z899,(R Z4853 u76 76),Z899,Z899⟩,⟨Z1760,Z5403,Z1760,Z1760⟩,⟨Z2629,Z6892,Z2629,Z2629⟩,⟨Z3642,(R Z7785 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R u71 Z1169 71),(R Z5015 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1937,Z5669,Z1937,Z1937⟩,⟨(R u127 Z2868 127),(R Z7134 u111 111),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4268,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,(R (R Z5130 u20 20) u84 84),Z1373,Z1373⟩,⟨Z2166,Z5811,Z2166,Z2166⟩,⟨(R (R Z3119 u116 116) u128 128),Z7320,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z599,(R (R (R Z4754 u20 20) u76 76) u84 84),Z599,Z599⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5273,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u126 Z2382 126),(R Z6777 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3489,Z7646,Z3489,Z3489⟩⟩,⟨⟨Z943,(R Z4874 u76 76),Z943,Z943⟩,⟨Z1794,Z5450,Z1794,Z1794⟩,⟨Z2667,Z6918,Z2667,Z2667⟩,⟨Z3690,(R Z7823 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4014 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1239 57),(R Z5048 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1976 u104 104),Z5698,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7163 u104 104),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4340,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1397,(R (R Z5154 u20 20) u84 84),Z1397,Z1397⟩,⟨Z2207,Z6002,Z2207,Z2207⟩,⟨Z3317,Z7384,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4781 u76 76),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1695 65),Z5324,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2521 57),(R Z6843 u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3546,Z7699,Z3546,Z3546⟩⟩,⟨⟨Z1058,(R (R (R Z4915 u20 20) u78 78) u84 84),Z1058,Z1058⟩,⟨Z1823,Z5486,Z1823,Z1823⟩,⟨Z2738,(R Z6980 u116 116),Z2738,Z2738⟩,Z3735⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4088 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1302,(R (R Z5073 u20 20) u84 84),Z1302,Z1302⟩,⟨Z2036,Z5740,Z2036,Z2036⟩,⟨(R u121 Z2962 121),(R Z7225 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z464,Z4504,Z464,Z464⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5181 u20 20) u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2250,(R Z6562 u116 116),Z2250,Z2250⟩,⟨Z3373,Z7568,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z851 65),(R Z4814 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1738,Z5361,Z1738,Z1738⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6869 u104 104),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3594,(R Z7743 u104 104),Z3594,Z3594⟩⟩,⟨⟨Z1107,(R Z4943 u78 78),Z1107,Z1107⟩,⟨Z1839,Z5539,Z1839,Z1839⟩,⟨(R Z2771 u125 125),Z7023,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1115,(R Z4952 u78 78),Z1115,Z1115⟩,⟨(R (R Z1865 u104 104) u116 116),Z5549,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u126 Z2809 126),Z7037,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4116 u78 78),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5079 u20 20) u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2055 u48 48),Z5748,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7242,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),Z4540,(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨Z1487,(R (R Z5188 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2258,(R (R Z6702 u111 111) u116 116),Z2258,Z2258⟩,⟨Z3384,Z7588,Z3384,Z3384⟩⟩,⟨⟨Z864,(R Z4824 u76 76),Z864,Z864⟩,⟨Z1746,Z5374,Z1746,Z1746⟩,⟨(R Z2607 u116 116),(R (R Z6876 u104 104) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3609,(R Z7754 u104 104),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3841,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1141 7),(R Z4996 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1911,Z5655,Z1911,Z1911⟩,⟨Z2854,Z7097,Z2854,Z2854⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4179 u20 20) u84 84),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1349,(R (R Z5103 u20 20) u84 84),Z1349,Z1349⟩,⟨(R u121 Z2126 121),Z5783,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3058 121),(R Z7273 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z549,(R (R (R (R Z4733 u20 20) u76 76) u78 78) u84 84),Z549,Z549⟩,⟨(R Z1579 u63 63),Z5247,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6748,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3439,Z7612,Z3439,Z3439⟩⟩,⟨⟨(R Z911 u84 84),(R Z4860 u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1765,Z5415,Z1765,Z1765⟩,⟨Z2652,Z6897,Z2652,Z2652⟩,⟨Z3651,Z7799,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1182,(R Z5021 u78 78),Z1182,Z1182⟩,⟨Z1955,Z5676,Z1955,Z1955⟩,⟨Z2885,(R Z7147 u104 104),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z335 7),Z4292,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1384,(R (R Z5136 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2180,Z5832,Z2180,Z2180⟩,⟨(R u126 Z3206 126),Z7334,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z621,(R (R (R Z4760 u20 20) u76 76) u84 84),Z621,Z621⟩,⟨(R (R u96 Z1654 96) u128 128),Z5283,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R Z2422 u48 48) u63 63),Z6812,(R (R Z2422 u48 48) u63 63),(R (R Z2422 u48 48) u63 63)⟩,⟨Z3503,(R Z7665 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R Z968 u84 84),(R Z4889 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1805,Z5464,Z1805,Z1805⟩,⟨Z2674,Z6923,Z2674,Z2674⟩,⟨Z3710,(R (R Z7834 u104 104) u111 111),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z88,(R Z4040 u76 76),Z88,Z88⟩,⟨(R u57 Z1251 57),(R (R Z5059 u20 20) u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u7 Z1987 7),Z5705,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),Z7179,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4360,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1421 96),(R (R Z5161 u20 20) u84 84),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2224,Z6130,Z2224,Z2224⟩,⟨Z3325,Z7495,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z723 7),(R Z4790 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z5334,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),Z6856,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3564,(R Z7718 u104 104),Z3564,Z3564⟩⟩,⟨⟨Z1074,(R Z4925 u78 78),Z1074,Z1074⟩,⟨Z1828,Z5501,Z1828,Z1828⟩,⟨Z2748,Z6994,Z2748,Z2748⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3806,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1121,(R Z4960 u78 78),Z1121,Z1121⟩,⟨(R (R Z1870 u104 104) u116 116),Z5560,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u126 Z2816 126),Z7047,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4132 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1326,(R (R Z5084 u20 20) u84 84),Z1326,Z1326⟩,⟨(R u57 Z2091 57),Z5756,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3021 57),Z7253,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z493,Z4570,Z493,Z493⟩,⟨(R Z1498 u125 125),Z5199,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2268 u48 48),Z6725,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3390,(R Z7592 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z883,(R Z4841 u76 76),Z883,Z883⟩,⟨Z1753,Z5382,Z1753,Z1753⟩,⟨(R Z2612 u116 116),Z6884,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3620,(R Z7774 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1148 7),(R Z5000 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1921,Z5660,Z1921,Z1921⟩,⟨(R u127 Z2859 127),Z7112,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4196,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1361,(R (R Z5109 u20 20) u84 84),Z1361,Z1361⟩,⟨Z2145,Z5791,Z2145,Z2145⟩,⟨(R u64 Z3076 64),(R Z7280 u111 111),(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨Z556,(R (R Z4745 u76 76) u78 78),Z556,Z556⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5252,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R (R Z2342 u111 111) u125 125),Z6757,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3446,Z7619,Z3446,Z3446⟩⟩,⟨⟨Z915,(R Z4865 u76 76),Z915,Z915⟩,⟨Z1771,Z5429,Z1771,Z1771⟩,⟨Z2658,Z6901,Z2658,Z2658⟩,⟨Z3663,(R Z7808 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3996 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5030 u78 78),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z1968,Z5682,Z1968,Z1968⟩,⟨(R u64 Z2896 64),Z7152,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4303,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1388,(R (R Z5144 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2188,Z5857,Z2188,Z2188⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7359 u111 111),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R (R Z4765 u20 20) u76 76) u84 84),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u1 Z1672 1),Z5308,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2427 u63 63),Z6823,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3519,(R Z7675 u111 111),Z3519,Z3519⟩⟩,⟨⟨Z1032,(R Z4895 u76 76),Z1032,Z1032⟩,⟨Z1816,Z5473,Z1816,Z1816⟩,⟨Z2683,(R Z6930 u116 116),Z2683,Z2683⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4060 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1271 121),(R (R Z5064 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1995 7),Z5714,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),(R Z7185 u111 111),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z440,Z4380,Z440,Z440⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5167 u20 20) u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2239,Z6378,Z2239,Z2239⟩,⟨Z3351,(R Z7520 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z817 1),(R Z4797 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1720,Z5352,Z1720,Z1720⟩,⟨(R u121 Z2551 121),(R Z6861 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3570,Z7722,Z3570,Z3570⟩⟩,⟨⟨Z1079,(R Z4933 u78 78),Z1079,Z1079⟩,⟨Z1832,Z5523,Z1832,Z1832⟩,⟨Z2758,Z7003,Z2758,Z2758⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1126,(R Z4967 u78 78),Z1126,Z1126⟩,⟨Z1885,Z5575,Z1885,Z1885⟩,⟨Z2826,Z7056,Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4156 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1337,(R (R Z5090 u20 20) u84 84),Z1337,Z1337⟩,⟨(R u57 Z2100 57),Z5762,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3034 57),Z7261,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z515,Z4614,Z515,Z515⟩,⟨(R u126 Z1535 126),Z5208,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u112 Z2279 112),Z6732,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3422,Z7596,Z3422,Z3422⟩⟩,⟨⟨(R Z888 u20 20),(R Z4846 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1757,Z5391,Z1757,Z1757⟩,⟨Z2620,Z6889,Z2620,Z2620⟩,⟨Z3635,(R Z7782 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1163 71),(R Z5009 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1925,Z5666,Z1925,Z1925⟩,⟨Z2864,Z7131,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z316 7),Z4248,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1366,(R (R Z5127 u20 20) u84 84),Z1366,Z1366⟩,⟨(R (R Z2161 u46 46) u58 58),Z5805,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3095 u58 58),Z7309,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z566,(R (R (R Z4751 u20 20) u76 76) u84 84),Z566,Z566⟩,⟨(R u96 (R u80 Z1635 80) 96),Z5256,(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z6762 u116 116),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3454,(R Z7628 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R Z940 u20 20),(R Z4871 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1788,Z5446,Z1788,Z1788⟩,⟨(R Z2663 u116 116),(R Z6912 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3675,(R Z7817 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4008 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1223 96),(R Z5043 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z1973 u104 104),Z5694,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7158 u104 104),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4328,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,(R (R Z5151 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2198,Z5864,Z2198,Z2198⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z7375 u116 116),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4775 u76 76),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z5317,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z6840,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3527,Z7691,Z3527,Z3527⟩⟩,⟨⟨Z1047,(R (R (R Z4904 u20 20) u78 78) u84 84),Z1047,Z1047⟩,⟨Z1820,Z5482,Z1820,Z1820⟩,⟨(R Z2692 u20 20),Z6965,(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4076 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1280 121),(R (R Z5069 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2019 71),Z5723,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z7217,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z459,Z4474,Z459,Z459⟩,⟨Z1461,(R (R Z5178 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2244,Z6494,Z2244,Z2244⟩,⟨Z3357,Z7540,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z845 65),(R Z4807 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,Z5357,Z1729,Z1729⟩,⟨Z2570,(R Z6866 u111 111),Z2570,Z2570⟩,⟨Z3589,Z7737,Z3589,Z3589⟩⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z4938 u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1836,Z5528,Z1836,Z1836⟩,⟨(R Z2767 u125 125),Z7016,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3835,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1132 7),(R Z4991 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1897,Z5582,Z1897,Z1897⟩,⟨(R Z2850 u63 63),Z7083,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z267,(R (R Z4171 u20 20) u84 84),Z267,Z267⟩,⟨Z1341,(R (R Z5097 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u121 Z2119 121),Z5776,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),Z7265,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4684,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1553,Z5214,Z1553,Z1553⟩,⟨(R Z2292 u76 76),Z6742,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3428,Z7604,Z3428,Z3428⟩⟩,⟨⟨Z907,(R Z4855 u76 76),Z907,Z907⟩,⟨Z1761,Z5406,Z1761,Z1761⟩,⟨Z2632,Z6893,Z2632,Z2632⟩,⟨Z3644,Z7786,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3915,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1171 71),(R Z5016 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5670,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 Z2869 127),(R Z7135 u116 116),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4272,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1375,(R (R Z5132 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2167,Z5812,Z2167,Z2167⟩,⟨(R Z3120 u128 128),Z7322,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z602,(R (R (R Z4756 u20 20) u76 76) u84 84),Z602,Z602⟩,⟨(R u96 Z1643 96),Z5274,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6800,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3491,(R Z7650 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z958,(R Z4877 u76 76),Z958,Z958⟩,⟨Z1796,Z5451,Z1796,Z1796⟩,⟨Z2668,Z6919,Z2668,Z2668⟩,⟨Z3691,(R (R Z7825 u104 104) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4020 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1242 57),(R Z5051 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1977,Z5699,Z1977,Z1977⟩,⟨(R u57 Z2939 57),(R (R Z7165 u104 104) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4348,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1398,(R (R Z5155 u20 20) u84 84),Z1398,Z1398⟩,⟨Z2212,Z6006,Z2212,Z2212⟩,⟨Z3318,(R Z7385 u111 111),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z716 7),(R Z4782 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z5325,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z6844,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3547,Z7706,Z3547,Z3547⟩⟩,⟨⟨Z1067,(R (R (R Z4916 u20 20) u78 78) u84 84),Z1067,Z1067⟩,⟨Z1824,Z5494,Z1824,Z1824⟩,⟨(R (R Z2740 u54 54) u61 61),Z6986,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3737⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4100 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5074 u20 20) u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2042,Z5741,Z2042,Z2042⟩,⟨(R u121 Z2963 121),Z7226,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z476,Z4508,Z476,Z476⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5183 u20 20) u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2251,Z6578,Z2251,Z2251⟩,⟨Z3375,Z7569,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z853 65),(R Z4816 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1740,Z5367,Z1740,Z1740⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6871 u111 111),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3595,(R Z7746 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z1108,(R Z4944 u78 78),Z1108,Z1108⟩,⟨Z1846,Z5540,Z1846,Z1846⟩,⟨(R u126 Z2800 126),(R Z7024 u111 111),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1116,(R Z4954 u78 78),Z1116,Z1116⟩,⟨(R Z1866 u104 104),Z5553,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 Z2812 126),Z7041,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4124 u20 20) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1316,(R (R Z5080 u20 20) u84 84),Z1316,Z1316⟩,⟨Z2083,Z5750,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7249,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z490 u76 76),Z4544,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1495 u125 125),(R (R Z5190 u20 20) u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2262,Z6713,Z2262,Z2262⟩,⟨Z3385,Z7589,Z3385,Z3385⟩⟩,⟨⟨Z871,(R Z4838 u76 76),Z871,Z871⟩,⟨Z1749,Z5376,Z1749,Z1749⟩,⟨(R Z2608 u116 116),(R Z6879 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3610,(R Z7757 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1143 7),(R Z4997 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1914,Z5657,Z1914,Z1914⟩,⟨Z2855,Z7101,Z2855,Z2855⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4180 u20 20) u84 84),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1350,(R (R Z5104 u20 20) u84 84),Z1350,Z1350⟩,⟨(R u121 Z2128 121),Z5784,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),(R Z7276 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z550,(R (R Z4736 u76 76) u78 78),Z550,Z550⟩,⟨(R u96 Z1580 96),Z5248,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6752,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,(R Z7613 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R Z912 u84 84),(R Z4862 u76 76),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1766,Z5419,Z1766,Z1766⟩,⟨Z2655,(R Z6898 u111 111),Z2655,Z2655⟩,⟨Z3653,(R Z7801 u116 116),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3984 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5025 u78 78),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z1956,Z5677,Z1956,Z1956⟩,⟨(R u64 Z2886 64),Z7148,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4296,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1385,(R (R Z5138 u20 20) u84 84),Z1385,Z1385⟩,⟨Z2183,Z5835,Z2183,Z2183⟩,⟨(R u126 Z3207 126),Z7337,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z625,(R (R (R Z4762 u20 20) u76 76) u84 84),Z625,Z625⟩,⟨Z1659,Z5300,Z1659,Z1659⟩,⟨(R Z2423 u48 48),(R Z6813 u104 104),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3505,Z7667,Z3505,Z3505⟩⟩,⟨⟨Z969,(R Z4890 u76 76),Z969,Z969⟩,⟨Z1813,Z5467,Z1813,Z1813⟩,⟨Z2677,Z6924,Z2677,Z2677⟩,⟨Z3712,(R Z7838 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4042 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1265 121),(R (R Z5061 u20 20) u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1990 7),Z5709,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),Z7180,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4364,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1424,(R (R Z5162 u20 20) u84 84),Z1424,Z1424⟩,⟨Z2235,Z6146,Z2235,Z2235⟩,⟨Z3326,Z7506,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z725 7),(R Z4791 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,Z5336,Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z6857,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3566,Z7719,Z3566,Z3566⟩⟩,⟨⟨Z1075,(R Z4926 u78 78),Z1075,Z1075⟩,⟨Z1829,Z5506,Z1829,Z1829⟩,⟨Z2749,Z6995,Z2749,Z2749⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3808,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1123,(R Z4962 u78 78),Z1123,Z1123⟩,⟨Z1871,Z5563,Z1871,Z1871⟩,⟨(R u126 Z2818 126),(R Z7048 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4136 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1328,(R (R Z5085 u20 20) u84 84),Z1328,Z1328⟩,⟨(R u57 Z2095 57),Z5757,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3022 57),(R Z7255 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z500,Z4580,Z500,Z500⟩,⟨(R Z1499 u125 125),Z5202,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u112 Z2269 112),(R Z6726 u104 104),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3413,Z7593,Z3413,Z3413⟩⟩,⟨⟨Z884,(R Z4843 u76 76),Z884,Z884⟩,⟨Z1754,Z5384,Z1754,Z1754⟩,⟨Z2613,Z6885,Z2613,Z2613⟩,⟨Z3627,Z7776,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1149 7),(R Z5004 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1922,Z5661,Z1922,Z1922⟩,⟨(R u127 Z2860 127),Z7122,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4216,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1362,(R (R Z5110 u20 20) u84 84),Z1362,Z1362⟩,⟨Z2151,Z5793,Z2151,Z2151⟩,⟨(R u64 Z3088 64),(R (R Z7285 u104 104) u116 116),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z560,(R (R Z4747 u76 76) u78 78),Z560,Z560⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5253,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R (R Z2344 u111 111) u125 125),Z6758,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3447,(R Z7620 u111 111),Z3447,Z3447⟩⟩,⟨⟨(R Z916 u84 84),(R Z4866 u76 76),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1773,Z5443,Z1773,Z1773⟩,⟨Z2659,Z6907,Z2659,Z2659⟩,⟨Z3665,(R (R Z7810 u104 104) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4002 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1210 96),(R Z5033 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1969,Z5684,Z1969,Z1969⟩,⟨Z2897,(R Z7153 u104 104),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z344 7),Z4304,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1389,(R (R Z5145 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2189,Z5858,Z2189,Z2189⟩,⟨(R u127 Z3255 127),Z7364,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R (R Z4766 u20 20) u76 76) u84 84),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u1 Z1674 1),Z5310,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u112 (R u80 Z2493 80) 112),(R Z6827 u116 116),(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,⟨Z3521,(R Z7676 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z1038,(R Z4896 u76 76),Z1038,Z1038⟩,⟨Z1817,Z5476,Z1817,Z1817⟩,⟨(R Z2689 u20 20),Z6953,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4064 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1274 121),(R (R Z5065 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1996 7),Z5715,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),(R Z7186 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z452,Z4392,Z452,Z452⟩,⟨Z1447,(R (R Z5168 u20 20) u84 84),Z1447,Z1447⟩,⟨(R Z2240 u111 111),Z6410,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3352,Z7525,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z823 1),(R Z4801 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1723,Z5353,Z1723,Z1723⟩,⟨Z2556,Z6863,Z2556,Z2556⟩,⟨Z3572,(R (R Z7725 u104 104) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z1082,(R Z4934 u78 78),Z1082,Z1082⟩,⟨Z1833,Z5524,Z1833,Z1833⟩,⟨Z2761,Z7010,Z2761,Z2761⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1127,(R Z4973 u78 78),Z1127,Z1127⟩,⟨Z1893,Z5578,Z1893,Z1893⟩,⟨Z2832,Z7058,Z2832,Z2832⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4160 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1338,(R (R Z5091 u20 20) u84 84),Z1338,Z1338⟩,⟨(R u121 Z2112 121),Z5764,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7262 u111 111),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z519,Z4636,Z519,Z519⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5210,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u112 Z2280 112),Z6738,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3424,Z7599,Z3424,Z3424⟩⟩,⟨⟨Z895,(R Z4847 u76 76),Z895,Z895⟩,⟨Z1758,Z5394,Z1758,Z1758⟩,⟨Z2623,Z6890,Z2623,Z2623⟩,⟨Z3637,Z7783,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1165 71),(R Z5010 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1928,Z5667,Z1928,Z1928⟩,⟨(R u127 Z2865 127),(R Z7132 u104 104),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4256,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1369,(R (R Z5128 u20 20) u84 84),Z1369,Z1369⟩,⟨(R (R Z2162 u46 46) u58 58),Z5808,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3107,Z7310,Z3107,Z3107⟩⟩,⟨⟨(R Z569 u16 16),(R (R (R Z4752 u20 20) u76 76) u84 84),(R Z569 u16 16),(R Z569 u16 16)⟩,⟨(R u96 Z1637 96),Z5266,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6772,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3456,Z7637,Z3456,Z3456⟩⟩,⟨⟨(R Z941 u20 20),(R Z4872 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1790,Z5448,Z1790,Z1790⟩,⟨(R Z2664 u116 116),Z6913,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3677,(R Z7818 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4010 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z5044 u78 78),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R Z1974 u104 104),Z5695,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2928 u104 104) u128 128),Z7159,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4332,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R (R Z5152 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2200,Z5866,Z2200,Z2200⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7377,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4778 u76 76),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5318,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6841,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,(R Z7695 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z1049,(R (R (R Z4905 u20 20) u78 78) u84 84),Z1049,Z1049⟩,⟨Z1821,Z5483,Z1821,Z1821⟩,⟨Z2719,Z6972,Z2719,Z2719⟩,Z3732⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4080 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1282,(R (R Z5070 u20 20) u84 84),Z1282,Z1282⟩,⟨(R u71 Z2022 71),Z5729,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z7221,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z461,Z4476,Z461,Z461⟩,⟨Z1464,(R (R Z5179 u20 20) u84 84),Z1464,Z1464⟩,⟨Z2245,Z6510,Z2245,Z2245⟩,⟨Z3359,Z7546,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z847 65),(R Z4810 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1734,Z5358,Z1734,Z1734⟩,⟨Z2576,(R Z6867 u116 116),Z2576,Z2576⟩,⟨Z3591,(R Z7739 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z1103,(R Z4940 u78 78),Z1103,Z1103⟩,⟨Z1837,Z5529,Z1837,Z1837⟩,⟨(R Z2769 u125 125),(R Z7020 u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1135 7),(R Z4992 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1899,Z5584,Z1899,Z1899⟩,⟨(R Z2851 u63 63),Z7084,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z268,(R (R Z4172 u20 20) u84 84),Z268,Z268⟩,⟨Z1343,(R (R Z5098 u20 20) u84 84),Z1343,Z1343⟩,⟨(R u121 Z2121 121),Z5777,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7266,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z543 u76 76),Z4700,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1574 u32 32),Z5220,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2295,(R Z6743 u104 104),Z2295,Z2295⟩,⟨Z3430,Z7605,Z3430,Z3430⟩⟩,⟨⟨Z908,(R Z4856 u76 76),Z908,Z908⟩,⟨Z1762,Z5409,Z1762,Z1762⟩,⟨Z2634,Z6894,Z2634,Z2634⟩,⟨Z3645,(R Z7792 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3939,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1172 71),(R Z5017 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5672,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2874,Z7139,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z329 71),Z4276,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1376,(R (R Z5133 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2171,Z5814,Z2171,Z2171⟩,⟨(R (R Z3123 u116 116) u128 128),Z7326,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z609,(R (R (R Z4757 u20 20) u76 76) u84 84),Z609,Z609⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5275,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6808,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3498,Z7654,Z3498,Z3498⟩⟩,⟨⟨(R Z964 u84 84),(R Z4879 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1797,Z5452,Z1797,Z1797⟩,⟨Z2669,Z6920,Z2669,Z2669⟩,⟨Z3696,(R Z7828 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4030 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1244 57),(R Z5054 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1981 7),Z5700,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),(R Z7167 u111 111),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4356,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1404,(R (R Z5157 u20 20) u84 84),Z1404,Z1404⟩,⟨Z2213,Z6030,Z2213,Z2213⟩,⟨Z3319,(R Z7386 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z719 7),(R Z4784 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),Z5328,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2538 121),(R Z6846 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3550,Z7712,Z3550,Z3550⟩⟩,⟨⟨Z1070,(R (R (R Z4918 u20 20) u78 78) u84 84),Z1070,Z1070⟩,⟨Z1825,Z5496,Z1825,Z1825⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6987 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3738⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4102 u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5076 u20 20) u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2052 u48 48),Z5744,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7228,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z486,Z4518,Z486,Z486⟩,⟨Z1475,(R (R Z5184 u20 20) u84 84),Z1475,Z1475⟩,⟨Z2252,(R Z6622 u116 116),Z2252,Z2252⟩,⟨Z3378,Z7572,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z854 65),(R Z4817 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1741,Z5370,Z1741,Z1741⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6872 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3596,(R Z7749 u104 104),Z3596,Z3596⟩⟩,⟨⟨Z1109,(R Z4946 u78 78),Z1109,Z1109⟩,⟨Z1848,Z5542,Z1848,Z1848⟩,⟨(R u126 Z2803 126),(R Z7025 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1118,(R Z4956 u78 78),Z1118,Z1118⟩,⟨(R (R Z1867 u104 104) u116 116),Z5556,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u126 Z2813 126),Z7043,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4128 u20 20) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1317,(R (R Z5082 u20 20) u84 84),Z1317,Z1317⟩,⟨(R u57 Z2086 57),Z5753,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,Z7251,Z3018,Z3018⟩⟩,⟨⟨(R Z491 u78 78),Z4548,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1496 u125 125),Z5196,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2264 u48 48),Z6721,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3386,Z7590,Z3386,Z3386⟩⟩,⟨⟨Z873,(R Z4839 u76 76),Z873,Z873⟩,⟨Z1750,Z5379,Z1750,Z1750⟩,⟨(R Z2610 u116 116),(R (R Z6881 u111 111) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3611,(R (R Z7761 u104 104) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1145 7),(R Z4998 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1919,Z5658,Z1919,Z1919⟩,⟨(R u127 Z2856 127),Z7107,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4182 u20 20) u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1355,(R (R Z5105 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2131,Z5786,Z2131,Z2131⟩,⟨(R u121 Z3060 121),(R Z7278 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z554,(R (R Z4739 u76 76) u78 78),Z554,Z554⟩,⟨(R u96 Z1581 96),Z5249,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6754,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3443,(R Z7616 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R Z913 u84 84),(R Z4863 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1768,Z5421,Z1768,Z1768⟩,⟨Z2656,(R Z6899 u116 116),Z2656,Z2656⟩,⟨Z3656,(R Z7803 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3988 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1205 u20 20),(R Z5026 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1957,Z5678,Z1957,Z1957⟩,⟨Z2888,(R Z7149 u111 111),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z338 7),Z4300,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1386,(R (R Z5142 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2185,Z5854,Z2185,Z2185⟩,⟨(R u126 Z3208 126),Z7347,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z644,(R (R (R Z4763 u20 20) u76 76) u84 84),Z644,Z644⟩,⟨(R u1 Z1663 1),Z5301,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z6816 u116 116),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3506,(R Z7673 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z1023,(R Z4891 u76 76),Z1023,Z1023⟩,⟨Z1814,Z5470,Z1814,Z1814⟩,⟨Z2678,Z6926,Z2678,Z2678⟩,⟨Z3713,(R (R Z7844 u104 104) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4052 u20 20) u78 78) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1268 121),(R (R Z5062 u20 20) u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1992 7),Z5711,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7182,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4373,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1427 96),(R (R Z5163 u20 20) u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2236 u111 111),Z6270,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3337,(R Z7510 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z811,(R Z4793 u76 76),Z811,Z811⟩,⟨Z1717,Z5337,Z1717,Z1717⟩,⟨(R u121 Z2548 121),(R Z6858 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3568,(R Z7720 u111 111),Z3568,Z3568⟩⟩,⟨⟨Z1076,(R Z4927 u78 78),Z1076,Z1076⟩,⟨Z1830,Z5521,Z1830,Z1830⟩,⟨Z2755,(R Z6996 u104 104),Z2755,Z2755⟩,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3809,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1124,(R Z4963 u78 78),Z1124,Z1124⟩,⟨Z1873,Z5564,Z1873,Z1873⟩,⟨Z2821,Z7049,Z2821,Z2821⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4142 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1331,(R (R Z5086 u20 20) u84 84),Z1331,Z1331⟩,⟨(R u57 Z2097 57),Z5758,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3032 57),Z7256,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z503,Z4592,Z503,Z503⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5205,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u112 Z2273 112),(R Z6729 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3415,(R Z7594 u111 111),Z3415,Z3415⟩⟩,⟨⟨(R Z885 u20 20),(R Z4844 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1755,Z5387,Z1755,Z1755⟩,⟨Z2618,Z6887,Z2618,Z2618⟩,⟨Z3632,(R Z7777 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1158 71),(R Z5006 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1923,Z5663,Z1923,Z1923⟩,⟨(R u127 Z2862 127),Z7128,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4220,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1364,(R (R Z5112 u20 20) u84 84),Z1364,Z1364⟩,⟨(R (R Z2157 u46 46) u58 58),Z5794,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 Z3089 64),(R Z7288 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z561,(R (R Z4748 u76 76) u78 78),Z561,Z561⟩,⟨(R u127 Z1592 127),Z5254,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6759 u104 104),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3449,(R Z7621 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z917,(R Z4868 u76 76),Z917,Z917⟩,⟨Z1777,Z5444,Z1777,Z1777⟩,⟨(R Z2660 u116 116),Z6909,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3670,(R Z7813 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4004 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1212,(R Z5034 u78 78),Z1212,Z1212⟩,⟨(R Z1971 u104 104),Z5685,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2908,Z7154,Z2908,Z2908⟩⟩,⟨⟨Z387,Z4316,Z387,Z387⟩,⟨Z1390,(R (R Z5146 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2194,Z5860,Z2194,Z2194⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z7367 u111 111),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4772 u76 76),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u1 Z1675 1),Z5313,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),Z6832,(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128)⟩,⟨Z3522,(R (R Z7680 u104 104) u116 116),Z3522,Z3522⟩⟩,⟨⟨Z1044,(R Z4898 u76 76),Z1044,Z1044⟩,⟨Z1818,Z5478,Z1818,Z1818⟩,⟨(R Z2690 u20 20),(R Z6957 u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3725⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4068 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5067 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1997 7),Z5717,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),Z7209,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z453,Z4408,Z453,Z453⟩,⟨Z1458,(R (R Z5169 u20 20) u84 84),Z1458,Z1458⟩,⟨(R Z2241 u111 111),Z6426,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3353,(R Z7529 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z840 65),(R Z4803 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,Z5354,Z1724,Z1724⟩,⟨Z2560,(R Z6864 u104 104),Z2560,Z2560⟩,⟨Z3579,(R Z7728 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z1088,(R Z4935 u78 78),Z1088,Z1088⟩,⟨Z1834,Z5526,Z1834,Z1834⟩,⟨Z2764,(R Z7011 u104 104),Z2764,Z2764⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1128,(R Z4976 u78 78),Z1128,Z1128⟩,⟨Z1894,Z5579,Z1894,Z1894⟩,⟨Z2848,Z7061,Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4168 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1339,(R (R Z5094 u20 20) u84 84),Z1339,Z1339⟩,⟨(R u121 Z2115 121),Z5765,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),(R Z7263 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z535,Z4640,Z535,Z535⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5212,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2282,Z6740,Z2282,Z2282⟩,⟨Z3425,Z7601,Z3425,Z3425⟩⟩,⟨⟨Z897,(R Z4851 u76 76),Z897,Z897⟩,⟨Z1759,Z5395,Z1759,Z1759⟩,⟨Z2626,Z6891,Z2626,Z2626⟩,⟨Z3641,(R Z7784 u111 111),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1167 71),(R Z5013 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1931,Z5668,Z1931,Z1931⟩,⟨(R u127 Z2866 127),Z7133,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4266,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,(R (R Z5129 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2164,Z5809,Z2164,Z2164⟩,⟨(R (R Z3118 u116 116) u128 128),Z7314,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z571 u16 16),(R (R (R Z4753 u20 20) u76 76) u84 84),(R Z571 u16 16),(R Z571 u16 16)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5268,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u126 Z2380 126),Z6773,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3458,(R Z7641 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R Z942 u20 20),(R Z4873 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1791,Z5449,Z1791,Z1791⟩,⟨Z2665,(R Z6915 u116 116),Z2665,Z2665⟩,⟨Z3689,(R Z7820 u111 111),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4012 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1235,(R Z5045 u78 78),Z1235,Z1235⟩,⟨Z1975,Z5696,Z1975,Z1975⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7161 u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4336,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1394,(R (R Z5153 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2206,Z5869,Z2206,Z2206⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7383 u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4780 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z5321,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6842,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3545,Z7698,Z3545,Z3545⟩⟩,⟨⟨Z1056,(R (R (R Z4909 u20 20) u78 78) u84 84),Z1056,Z1056⟩,⟨Z1822,Z5485,Z1822,Z1822⟩,⟨Z2735,Z6976,Z2735,Z2735⟩,Z3733⟩⟩,⟨⟨⟨Z163,(R Z4084 u78 78),Z163,Z163⟩,⟨Z1288,(R (R Z5071 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2033,Z5730,Z2033,Z2033⟩,⟨(R u121 Z2961 121),Z7223,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z462,Z4478,Z462,Z462⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5180 u20 20) u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2246,Z6546,Z2246,Z2246⟩,⟨Z3372,(R Z7562 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z849 65),(R Z4811 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,Z5360,Z1735,Z1735⟩,⟨(R (R Z2581 u54 54) u58 58),Z6868,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3593,Z7742,Z3593,Z3593⟩⟩,⟨⟨Z1105,(R Z4942 u78 78),Z1105,Z1105⟩,⟨Z1838,Z5530,Z1838,Z1838⟩,⟨(R Z2770 u125 125),(R Z7022 u104 104),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3839,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1137 7),(R Z4993 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1905,Z5653,Z1905,Z1905⟩,⟨Z2852,Z7087,Z2852,Z2852⟩⟩,⟨⟨Z269,(R (R Z4176 u20 20) u84 84),Z269,Z269⟩,⟨Z1346,(R (R Z5099 u20 20) u84 84),Z1346,Z1346⟩,⟨(R u121 Z2123 121),Z5780,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7267 u104 104),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4712,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R (R Z1577 u32 32) u63 63),Z5223,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2310,Z6744,Z2310,Z2310⟩,⟨Z3433,(R Z7607 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z909,(R Z4857 u76 76),Z909,Z909⟩,⟨Z1763,Z5410,Z1763,Z1763⟩,⟨Z2635,Z6895,Z2635,Z2635⟩,⟨Z3647,(R Z7796 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3976 u76 76) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1174 71),(R Z5018 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5674,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2878,Z7145,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z332 71),Z4280,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1378,(R (R Z5134 u20 20) u84 84),Z1378,Z1378⟩,⟨Z2173,Z5825,Z2173,Z2173⟩,⟨(R u126 Z3204 126),(R Z7329 u111 111),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z611,(R (R (R Z4758 u20 20) u76 76) u84 84),Z611,Z611⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5281,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u126 Z2391 126),Z6810,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3500,(R Z7658 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R Z966 u84 84),(R Z4880 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1799,Z5461,Z1799,Z1799⟩,⟨Z2671,Z6921,Z2671,Z2671⟩,⟨Z3707,(R (R Z7830 u111 111) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4036 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1248 57),(R (R Z5057 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1984 7),Z5702,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),(R Z7168 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4358,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1410,(R (R Z5159 u20 20) u84 84),Z1410,Z1410⟩,⟨Z2219,Z6078,Z2219,Z2219⟩,⟨Z3321,(R (R Z7390 u104 104) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z720 7),(R Z4787 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z5330,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z6849,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3551,(R Z7713 u104 104),Z3551,Z3551⟩⟩,⟨⟨Z1072,(R (R (R Z4919 u20 20) u78 78) u84 84),Z1072,Z1072⟩,⟨Z1826,Z5497,Z1826,Z1826⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6990 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3739⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4108 u78 78),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R Z1312 u58 58),(R (R Z5077 u20 20) u84 84),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2053,Z5745,Z2053,Z2053⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7232,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z4520,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1484,(R (R Z5185 u20 20) u84 84),Z1484,Z1484⟩,⟨Z2256,(R Z6654 u104 104),Z2256,Z2256⟩,⟨Z3380,Z7578,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z856 65),(R Z4820 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,Z5371,Z1743,Z1743⟩,⟨Z2596,(R Z6874 u104 104),Z2596,Z2596⟩,⟨Z3606,(R Z7752 u116 116),Z3606,Z3606⟩⟩,⟨⟨Z1112,(R Z4949 u78 78),Z1112,Z1112⟩,⟨Z1853,Z5545,Z1853,Z1853⟩,⟨(R u126 Z2806 126),(R (R Z7029 u104 104) u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3795⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29933 ok29933)
