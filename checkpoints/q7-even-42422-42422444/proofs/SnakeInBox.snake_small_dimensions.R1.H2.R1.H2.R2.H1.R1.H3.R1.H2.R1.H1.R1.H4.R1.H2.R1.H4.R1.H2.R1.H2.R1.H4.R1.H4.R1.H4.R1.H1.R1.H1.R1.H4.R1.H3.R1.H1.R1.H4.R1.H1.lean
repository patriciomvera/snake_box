import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s37067 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211529) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 9150566928849641881624) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 8634085149367948017748) (lf 5033730115) (lf 5033730115)) (node (lf 193520556818512) (lf 127553416003606) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 614411) (lf 3277117) (lf 614411) (lf 614411)) (node (lf 15637733541) (lf 8634112148975479734316) (lf 15637733541) (lf 15637733541)) (node (lf 15638077577) (lf 1103509461450686476) (lf 15638077577) (lf 15638077577)) (node (lf 9076870067985174806694) (lf 1071965575314260038) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161207443) (lf 3244399) (lf 14161207443) (lf 14161207443)) (node (lf 1062944631225090188) (lf 8412553067204515938358) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966989007) (lf 1103509463463952426) (lf 14966989007) (lf 14966989007)) (lf 61030076833839)) (node (node (lf 828750302635278484) (lf 14630469639) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 30239992635415) (lf 9150666026733141884986) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 81373255860236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121147495))) (node (node (node (lf 1335443) (lf 3195157) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 8486313016404165951532) (lf 12013887651) (lf 12013887651)) (node (lf 55531042021443) (lf 8855473100950141190230) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181475939) (lf 8781442900588476366880) (lf 7181475939) (lf 7181475939))) (node (node (lf 253969) (lf 3195211) (lf 253969) (lf 253969)) (node (lf 15637880969) (lf 8486340042399976734772) (lf 15637880969) (lf 15637880969)) (node (lf 120410282221763) (lf 1103472078725873686) (lf 120410282221763) (lf 120410282221763)) (node (lf 1908967) (lf 127556905664586) (lf 1908967) (lf 1908967))) (node (node (lf 10268876933) (lf 3449251) (lf 10268876933) (lf 10268876933)) (node (lf 12819226795) (lf 9150539923744552026166) (lf 12819226795) (lf 12819226795)) (node (lf 14027448525) (lf 1103489673596534846) (lf 14027448525) (lf 14027448525)) (lf 16040911055)) (node (node (lf 981886983952621714) (lf 16644104312) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 7010591510958326464662) (lf 131955623329876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 8560054939110678544396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2039929))) (node (node (node (lf 10000343173) (lf 3178785) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565667) (lf 112161729380396) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369674949) (lf 8855491123045232099428) (lf 15369674949) (lf 15369674949)) (node (lf 55531981545509) (lf 127554355527716) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1140957193) (lf 3359063) (lf 1140957193) (lf 1140957193)) (node (lf 102815948431523) (lf 8486421107193269551156) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 1103473178908606496) (lf 44535388872717) (lf 44535388872717)) (lf 1630361895557480490)) (node (node (lf 84023517438318590189256710) (lf 11543085067) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030833297) (lf 9150666024534118629430) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609906966672) (lf 16443490398) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 132507057660081)) (node (node (lf 2214846487) (lf 1080992560946429963) (lf 2214846487) (lf 2214846487)) (node (lf 4228341803) (lf 126458870415456) (lf 4228341803) (lf 4228341803)) (node (lf 14832853205) (lf 82473304375316) (lf 14832853205) (lf 14832853205)) (lf 17249001711))) (node (node (node (lf 1237127) (lf 3162411) (lf 1237127) (lf 1237127)) (node (lf 10846928735012479320070) (lf 7896161321232462676012) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14430036163) (lf 1103486371437723656) (lf 14430036163) (lf 14430036163)) (node (lf 61029942616135) (lf 127554758180906) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14026940553) (lf 3375461) (lf 14026940553) (lf 14026940553)) (node (lf 24741897609229) (lf 8855419039062914973748) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 1103503965503078436) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906726117)) (node (node (lf 7896026205551422750854) (lf 837769595309211702) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550824099) (lf 8412670162993851039802) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 84671522357256) (lf 14430134467) (lf 14430134467)) (lf 2023669)) (node (node (lf 12819095703) (lf 116558433779736) (lf 12819095703) (lf 12819095703)) (node (lf 434221) (lf 9150548943038434689100) (lf 434221) (lf 434221)) (node (lf 15101321435) (lf 90170020102166) (lf 15101321435) (lf 15101321435)) (lf 2105585)))) (node (node (node (node (lf 286731) (lf 3326217) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 8855464059666025971736) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 9150611997831264501844) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212065) (lf 90170288537626) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 81000834017446539126980612) (lf 3350935) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416508041) (lf 9150638997438796218412) (lf 12416508041) (lf 12416508041)) (node (lf 127556637982856) (lf 1103475377126588436) (lf 127556637982856) (lf 127556637982856)) (node (lf 66528037642343) (lf 1044949475108126800) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46730922074131) (lf 3441009) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719399) (lf 117659958689846) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 1103496269726875696) (lf 16040714443) (lf 16040714443)) (lf 16175194347)) (node (node (lf 1269787) (lf 15033171979) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503578646) (lf 123158993305676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641372183) (lf 6272586616372495335436) (lf 52232641372183) (lf 52232641372183)) (lf 7986798647))) (node (node (node (lf 1089541) (lf 3277079) (lf 1089541) (lf 1089541)) (node (lf 55528357404707) (lf 100067101294636) (lf 55528357404707) (lf 55528357404707)) (node (lf 55531042021381) (lf 9150593986731289870426) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504023779) (lf 111061412429856) (lf 15504023779) (lf 15504023779))) (node (node (lf 1187975) (lf 3391821) (lf 1187975) (lf 1187975)) (node (lf 1044936279761125512) (lf 117659824472116) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 129206509461699) (lf 1103486372377247766) (lf 129206509461699) (lf 129206509461699)) (lf 16712016101)) (node (node (lf 117108257235077) (lf 3187075) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040583343) (lf 8855401025763917086774) (lf 16040583343) (lf 16040583343)) (node (lf 16174948559) (lf 1103509464806129726) (lf 16174948559) (lf 16174948559)) (lf 62129856913489)) (node (node (lf 14832328853) (lf 1026938371845161046) (lf 14832328853) (lf 14832328853)) (node (lf 9076653869361651826838) (lf 125358687682646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275530) (lf 8560081960708442816524) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 25233924200))) (node (node (node (lf 11074117765) (lf 3359011) (lf 11074117765) (lf 11074117765)) (node (lf 15369347237) (lf 123156845821996) (lf 15369347237) (lf 15369347237)) (node (lf 117111747289221) (lf 9150666050922397696102) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603336999258325028) (lf 1044936279760633894) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 2214731785) (lf 3359067) (lf 2214731785) (lf 2214731785)) (node (lf 129205167055019) (lf 8043735278220454035508) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495239061920055308) (lf 16442982432) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 130307900334251)) (node (node (lf 118207768879251) (lf 1026915282100977708) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691421747) (lf 119859250413626) (lf 3691421747) (lf 3691421747)) (node (lf 5704933443) (lf 1103512766159634536) (lf 5704933443) (lf 5704933443)) (lf 9445818464107210014896)) (node (node (lf 4228112411) (lf 6641602569237720039448) (lf 4228112411) (lf 4228112411)) (node (lf 32439015923739) (lf 126459138850916) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305037) (lf 87970862596116) (lf 15101305037) (lf 15101305037)) (lf 17248936127))) (node (node (node (lf 9739988966106397196292) (lf 3178801) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811120685952352403462) (lf 8043744281021662281772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503909063) (lf 1103496267042521096) (lf 15503909063) (lf 15503909063)) (node (lf 61029808136231) (lf 104465416306736) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7674638256168252833928) (lf 3506533) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288702989) (lf 8855446060660679245876) (lf 3288702989) (lf 3288702989)) (node (lf 1695823) (lf 1103478676869480486) (lf 1695823) (lf 1695823)) (lf 16175177933)) (node (node (lf 18143619768329) (lf 963870384875814966) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187605) (lf 8412679170193105797178) (lf 3557187605) (lf 3557187605)) (node (lf 8043744303020015894674) (lf 8560009900915381501960) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023651)) (node (node (lf 1318945) (lf 125354526933016) (lf 1318945) (lf 1318945)) (node (lf 1432179320012783646) (lf 8486529206778466173004) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15101321423) (lf 8560081966206000955414) (lf 15101321423) (lf 15101321423)) (lf 17248952545)))) (node (node (node (node (lf 548899) (lf 3260685) (lf 548899) (lf 548899)) (node (lf 87650737709102135901454371) (lf 9150638986443679940632) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13624729795) (lf 9150666041026793046100) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214564942032) (lf 96767358402586) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13758505101) (lf 3227973) (lf 13758505101) (lf 13758505101)) (node (lf 11879620745) (lf 8264961099116549947444) (lf 11879620745) (lf 11879620745)) (node (lf 58829979623499) (lf 1103489670777962516) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789404901) (lf 1044957171689521246) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 46732801122309) (lf 3391859) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228243499) (lf 126456051843126) (lf 4228243499) (lf 4228243499)) (node (lf 8781650092566125297862) (lf 134702926594110) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192058063)) (node (node (lf 12550660251) (lf 15435874311) (lf 12550660251) (lf 12550660251)) (node (lf 105015777091751) (lf 131955086458956) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631495) (lf 6272613637970259607564) (lf 122609976631495) (lf 122609976631495)) (lf 16712130775))) (node (node (node (lf 4630585349) (lf 3490073) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275589) (lf 8043600165833586163756) (lf 55528894275589) (lf 55528894275589)) (node (lf 14295802051) (lf 8855473103149164445786) (lf 14295802051) (lf 14295802051)) (node (lf 15772475619) (lf 93469494558756) (lf 15772475619) (lf 15772475619))) (node (node (lf 1302663) (lf 3244369) (lf 1302663) (lf 1302663)) (node (lf 58826892337187) (lf 126455917625396) (lf 58826892337187) (lf 58826892337187)) (node (lf 1053955576194228418) (lf 1103509462121775126) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 16712081641)) (node (node (lf 117110136283269) (lf 1105931) (lf 117110136283269) (lf 117110136283269)) (node (lf 1369155862660497452) (lf 8486529194683838267446) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14027432081) (lf 1103503967784779846) (lf 14027432081) (lf 14027432081)) (lf 1657386792662138960)) (node (node (lf 14832279693) (lf 1053962168632688730) (lf 14832279693) (lf 14832279693)) (node (lf 12416639129) (lf 136353804124246) (lf 12416639129) (lf 12416639129)) (node (lf 122610379350219) (lf 936849886958714892) (lf 122610379350219) (lf 122610379350219)) (lf 1121531563521933496))) (node (node (node (lf 13221798021) (lf 3260709) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 131952938975276) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 1103464381204840456) (lf 1630279) (lf 1630279)) (node (lf 130307497435301) (lf 127554489745446) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5436088337) (lf 3490139) (lf 5436088337) (lf 5436088337)) (node (lf 1053944579064430763) (lf 9150539922645040398388) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 112713566560397) (lf 1103475378200330276) (lf 112713566560397) (lf 112713566560397)) (lf 131407411765419)) (node (node (lf 100615985488019) (lf 1080958476085460999) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691405331) (lf 128655343566906) (lf 3691405331) (lf 3691405331)) (node (lf 5839151123) (lf 7674512142180183867400) (lf 5839151123) (lf 5839151123)) (lf 9445818463007429755056)) (node (node (lf 6375858207) (lf 98966247473176) (lf 6375858207) (lf 6375858207)) (node (lf 102816351084699) (lf 128658296356966) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810637) (lf 104463537258516) (lf 1810637) (lf 1810637)) (lf 16577716415))) (node (node (node (lf 1188963496839159814) (lf 3375413) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12282355879) (lf 8412697176895033917484) (lf 12282355879) (lf 12282355879)) (node (lf 15637995717) (lf 1103512759717183496) (lf 15637995717) (lf 15637995717)) (node (lf 131407277777063) (lf 891820490707484740) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1812127763) (lf 3228009) (lf 1812127763) (lf 1812127763)) (node (lf 130304007577771) (lf 9150611980239078457396) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449747535) (lf 1103496269055787046) (lf 7449747535) (lf 7449747535)) (lf 15906480301)) (node (node (lf 1261025489527668744) (lf 13691314252) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 101716973740181) (lf 8486511182484352008250) (lf 101716973740181) (lf 101716973740181)) (node (lf 186922681647124) (lf 12349145096) (lf 186922681647124) (lf 186922681647124)) (lf 1859763)) (node (node (lf 10805829785) (lf 136349643374616) (lf 10805829785) (lf 10805829785)) (node (lf 12819325111) (lf 9150621000632472748108) (lf 12819325111) (lf 12819325111)) (node (lf 122610245099679) (lf 1044936278686892054) (lf 122610245099679) (lf 122610245099679)) (lf 3227907)))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 7822230229749414133804) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 9150566962934502342742) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564843680) (lf 111061009776666) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 112711552835717) (lf 3227975) (lf 112711552835717) (lf 112711552835717)) (node (lf 15637717129) (lf 9150404814656219037748) (lf 15637717129) (lf 15637717129)) (node (lf 99740291179273090748661770) (lf 16442884116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145191) (lf 127556100358206) (lf 16175145191) (lf 16175145191))) (node (node (lf 117108257235091) (lf 3252619) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 9150503894947532996662) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192721) (lf 2007224) (lf 62128917192721) (lf 62128917192721)) (lf 16040943847)) (node (node (lf 14698373275) (lf 15704580202) (lf 14698373275) (lf 14698373275)) (node (lf 105015642841239) (lf 123159530176596) (lf 105015642841239) (lf 105015642841239)) (node (lf 999917328870719638) (lf 828755799320117260) (lf 999917328870719638) (lf 999917328870719638)) (lf 2023607))) (node (node (node (lf 2483200005) (lf 3244315) (lf 2483200005) (lf 2483200005)) (node (lf 11611185315) (lf 8855256905078282829868) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182403) (lf 9150612004428334268512) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442787) (lf 855785095276511268) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695903) (lf 3424597) (lf 1695903) (lf 1695903)) (node (lf 90067113590792198824411146) (lf 7896125296833490157620) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 134702523695130) (lf 1679437) (lf 1679437)) (lf 61030076801099)) (node (node (lf 30238650343447) (lf 1035911486239457304) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030849709) (lf 8855473083357955145782) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079633) (lf 1103509465611436106) (lf 16175079633) (lf 16175079633)) (lf 132507192107241)) (node (node (lf 120956615032972) (lf 1080987064931844192) (lf 120956615032972) (lf 120956615032972)) (node (lf 16711622837) (lf 128657491050586) (lf 16711622837) (lf 16711622837)) (node (lf 999920078253867162) (lf 127552744914956) (lf 999920078253867162) (lf 999920078253867162)) (lf 2007277))) (node (node (node (lf 188423) (lf 3227943) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 8486421102795223040044) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736546106338197510) (lf 1103473177297993736) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003074083391570215076) (lf 8560081977201117233194) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11879456909) (lf 3440993) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131685) (lf 8486466143189543338036) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 1103490771363348516) (lf 114912724033677) (lf 114912724033677)) (lf 1071986469458493610)) (node (node (lf 6715326495144419672198) (lf 819754097288069172) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170899) (lf 7896125300132025040954) (lf 12148170899) (lf 12148170899)) (node (lf 14698586323) (lf 828744803935240200) (lf 14698586323) (lf 14698586323)) (lf 811091)) (node (node (lf 14966595743) (lf 7527109335172172431384) (lf 14966595743) (lf 14966595743)) (node (lf 102816283967642) (lf 136355146301546) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690001999) (lf 87970996813846) (lf 53332690001999) (lf 53332690001999)) (lf 140753998954686))) (node (node (node (lf 1253513) (lf 3359031) (lf 1253513) (lf 1253513)) (node (lf 8486322024707295297670) (lf 9150566939844758159404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15637995657) (lf 1103478675124649996) (lf 15637995657) (lf 15637995657)) (node (lf 9076870068535266394278) (lf 936857586492899398) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12013707411) (lf 3391851) (lf 12013707411) (lf 12013707411)) (node (lf 130304007577741) (lf 9150666023434607001652) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 1103512761730449446) (lf 7449731143) (lf 7449731143)) (lf 62129856929871)) (node (node (lf 88520954912905) (lf 14227767307) (lf 88520954912905) (lf 88520954912905)) (node (lf 9002839869819446395028) (lf 8855464078357723643962) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 104462731952136) (lf 117112149942421) (lf 117112149942421)) (lf 2007269)) (node (node (lf 15100813465) (lf 8634031073187070640152) (lf 15100813465) (lf 15100813465)) (node (lf 12819292319) (lf 8855401042256591503444) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 111060741341206) (lf 14967038111) (lf 14967038111)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 9150593950447406153752) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 9150593983432754987092) (lf 5033746499) (lf 5033746499)) (node (lf 193520556818464) (lf 130851950936086) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1155085) (lf 3244351) (lf 1155085) (lf 1155085)) (node (lf 12416589991) (lf 8855473077860397006892) (lf 12416589991) (lf 12416589991)) (node (lf 127557309087940) (lf 1103464382010146836) (lf 127557309087940) (lf 127557309087940)) (node (lf 1908841) (lf 936859785516154954) (lf 1908841) (lf 1908841))) (node (node (lf 14161240211) (lf 3285391) (lf 14161240211) (lf 14161240211)) (node (lf 1062946280693858444) (lf 9150422830154240180278) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040730831) (lf 134702523875376) (lf 16040730831) (lf 16040730831)) (lf 110620845065368920025317422)) (node (node (lf 828746454143238280) (lf 14630838362) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638307581975) (lf 116561923440716) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269653250196) (lf 6272568601973985820684) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8121147479))) (node (node (node (lf 1597587) (lf 3227925) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 8633886968994110799916) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 9150621006130030886998) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 891813892027105312) (lf 7181492323) (lf 7181492323))) (node (node (lf 385035) (lf 3244363) (lf 385035) (lf 385035)) (node (lf 828759099600830600) (lf 9150422829054728552500) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129206375243971) (lf 1103473178237517846) (lf 129206375243971) (lf 129206375243971)) (node (lf 136905372803301) (lf 127557308317776) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12147957909) (lf 3473785) (lf 12147957909) (lf 12147957909)) (node (lf 16040452267) (lf 8265105215404137693238) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 1103490773108179006) (lf 123709085573325) (lf 123709085573325)) (lf 16040911023)) (node (node (lf 10805797013) (lf 16643981323) (lf 10805797013) (lf 10805797013)) (node (lf 9076653869361651925158) (lf 136353669906516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 8781415867995595816972) (lf 1794139) (lf 1794139)) (lf 206716307161192))) (node (node (node (lf 11074084997) (lf 3211553) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436579) (lf 116559775957036) (lf 125906229436579) (lf 125906229436579)) (node (lf 14295801989) (lf 9150639028225121796196) (lf 14295801989) (lf 14295801989)) (node (lf 57731139018789) (lf 93469628776486) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2214731789) (lf 3408215) (lf 2214731789) (lf 2214731789)) (node (lf 129204227498147) (lf 8855355988668131672116) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495239061920104516) (lf 1103478676466827296) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 131407546245323)) (node (node (lf 84023517546408279848181766) (lf 954857688062918700) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16174686353) (lf 112162668904506) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 16443572328) (lf 1728595) (lf 1728595)) (lf 141303419314385)) (node (node (lf 4228128799) (lf 1117021359509012586) (lf 4228128799) (lf 4228128799)) (node (lf 3959840811) (lf 128657893703776) (lf 3959840811) (lf 3959840811)) (node (lf 14832853197) (lf 8559964871516177481748) (lf 14832853197) (lf 14832853197)) (lf 17249001695))) (node (node (node (lf 1368199) (lf 3195179) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 8043735273822407524396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503777987) (lf 1103489669972656136) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616103) (lf 936849889374634032) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 11879587985) (lf 3391845) (lf 11879587985) (lf 11879587985)) (node (lf 3020251149) (lf 9150566944242804670516) (lf 3020251149) (lf 3020251149)) (node (lf 8707854109071898132620) (lf 1103509463061299236) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906726093)) (node (node (lf 1253401) (lf 12214255623) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 8486457139288823463994) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 6493974564656153624584) (lf 14430134419) (lf 14430134419)) (lf 2007267)) (node (node (lf 14966579351) (lf 117657945423896) (lf 14966579351) (lf 14966579351)) (node (lf 173726729928748) (lf 8486484170782192386124) (lf 173726729928748) (lf 173726729928748)) (node (lf 123710025195679) (lf 91269531746326) (lf 123710025195679) (lf 123710025195679)) (lf 2105569)))) (node (node (node (node (lf 548875) (lf 3178765) (lf 548875) (lf 548875)) (node (lf 3422871587) (lf 9150611964845915668504) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 8855473099850629562452) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 91269800181786) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9887797121270128132100) (lf 3547567) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 15637880999) (lf 9150666019036560490540) (lf 15637880999) (lf 15637880999)) (node (lf 127557309087880) (lf 1103478675661520916) (lf 127557309087880) (lf 127557309087880)) (node (lf 66528037642341) (lf 14899675230) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 46732801122323) (lf 3457393) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228259887) (lf 119858981978166) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 16443113520) (lf 14966972615) (lf 14966972615)) (lf 132507192090831)) (node (node (lf 10404224882845061103626) (lf 15301640199) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11437512780695877238806) (lf 125358016593996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12618104422856248672326) (lf 7305604284502109274124) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 7986667575))) (node (node (node (lf 872488965) (lf 3293463) (lf 872488965) (lf 872488965)) (node (lf 55528894275619) (lf 7527091331768779194412) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953868503918561476612) (lf 8486529214475047567450) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15772459235) (lf 8781587015776552484896) (lf 15772459235) (lf 15772459235))) (node (node (lf 1302673) (lf 3440973) (lf 1302673) (lf 1302673)) (node (lf 1044936280432230536) (lf 119858847760436) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 129207314800843) (lf 1103496267982045206) (lf 129207314800843) (lf 129207314800843)) (lf 16712016101)) (node (node (lf 12147925125) (lf 3219847) (lf 12147925125) (lf 12147925125)) (node (lf 8781505959783715651750) (lf 9150548930943806783542) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353743) (lf 16443277380) (lf 132506252353743) (lf 132506252353743)) (lf 62129856913457)) (node (node (lf 14832328845) (lf 1053959969609433174) (lf 14832328845) (lf 14832328845)) (node (lf 9076653868811560468630) (lf 126458199326806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275482) (lf 882806691430170636) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 1153058410315284712))) (node (node (node (lf 13221601413) (lf 3178789) (lf 13221601413) (lf 13221601413)) (node (lf 12148056197) (lf 125355869110316) (lf 12148056197) (lf 12148056197)) (node (lf 125907840311429) (lf 9150666053121420951658) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603338648727093284) (lf 1071957877524906022) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 3288473609) (lf 3391835) (lf 3288473609) (lf 3288473609)) (node (lf 129205167022243) (lf 8265096207105371308084) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724082885) (lf 1103509462792863776) (lf 114912724082885) (lf 114912724082885)) (lf 130307900137643)) (node (node (lf 100615985504407) (lf 1026915279751708683) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959857203) (lf 123157785346106) (lf 3959857203) (lf 3959857203)) (node (lf 5704933395) (lf 6272523563778688778248) (lf 5704933395) (lf 5704933395)) (lf 8892402629997261095088)) (node (node (lf 6375596059) (lf 94568200896536) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276715) (lf 128658162139236) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843421) (lf 8560009907512451268628) (lf 1843421) (lf 1843421)) (lf 17248805055))) (node (node (node (lf 9739988966106397196292) (lf 3211569) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745419427) (lf 8412679162496524402732) (lf 11745419427) (lf 11745419427)) (node (lf 127008023044291) (lf 16442785800) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 127555160834096) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1204243) (lf 3359079) (lf 1204243) (lf 1204243)) (node (lf 3020201997) (lf 9150593965840568942644) (lf 3020201997) (lf 3020201997)) (node (lf 5436465227) (lf 1103489671985922086) (lf 5436465227) (lf 5436465227)) (lf 16175177901)) (node (node (lf 18143619751945) (lf 981884783385329718) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557072917) (lf 9150548933142830039098) (lf 3557072917) (lf 3557072917)) (node (lf 1744981) (lf 91268592222216) (lf 1744981) (lf 1744981)) (lf 2023635)) (node (node (lf 53328528793625) (lf 126454038577176) (lf 53328528793625) (lf 53328528793625)) (node (lf 11732412989545260630046) (lf 8855464088253328293964) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321375) (lf 891813891356016662) (lf 15101321375) (lf 15101321375)) (lf 3162371)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 9150666008041444212760) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 8265123247394833252438) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714698912) (lf 12349292570) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 112711552868493) (lf 3342661) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637815461) (lf 8412535051706494795828) (lf 15637815461) (lf 15637815461)) (node (lf 58829979639883) (lf 1103490770289606676) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257893) (lf 1071978769453793374) (lf 15638257893) (lf 15638257893))) (node (node (lf 10182836929063844724740) (lf 3424627) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4228243495) (lf 128655075131446) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 134703463465030) (lf 1712209) (lf 1712209)) (lf 132507192058031)) (node (node (lf 14698143899) (lf 15436144742) (lf 14698143899) (lf 14698143899)) (node (lf 105015777091735) (lf 136353133035596) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631447) (lf 90169349013516) (lf 122609976631447) (lf 122609976631447)) (lf 16712130743))) (node (node (node (lf 1409392645) (lf 3522841) (lf 1409392645) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 8412535047308448284716) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15369543875) (lf 9150621008329054142554) (lf 15369543875) (lf 15369543875)) (node (lf 15504007363) (lf 8560054952304818077732) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433735) (lf 3342673) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 128654940913716) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053962173398221003) (lf 1103512760656707606) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1974505)) (node (node (lf 7822230218758660702340) (lf 810731504870522904) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11216124826914795126800) (lf 8634103147273783115830) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353741) (lf 1103509465343000646) (lf 132506252353741) (lf 132506252353741)) (lf 1657386792662138928)) (node (node (lf 87971266199692) (lf 1080983766396960858) (lf 87971266199692) (lf 87971266199692)) (node (lf 16711622839) (lf 123159932829786) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 12349177868) (lf 122610245066955) (lf 122610245066955)) (lf 2105589))) (node (node (node (lf 7231862348606289805445) (lf 3309861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 136350985551916) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687883331) (lf 1103466580228128776) (lf 56630687883331) (lf 56630687883331)) (node (lf 9003074085041039229124) (lf 8560289140584953397286) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5436219409) (lf 3318163) (lf 5436219409) (lf 5436219409)) (node (lf 1053944578930204834) (lf 8043744285419708792884) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 121509793849485) (lf 1103478676735262756) (lf 121509793849485) (lf 121509793849485)) (lf 129207851638955)) (node (node (lf 118208171532435) (lf 1080958477629521964) (lf 118208171532435) (lf 118208171532435)) (node (lf 12282405043) (lf 131953878499386) (lf 12282405043) (lf 12282405043)) (node (lf 6107586627) (lf 81372987424776) (lf 6107586627) (lf 6107586627)) (lf 974947)) (node (node (lf 10805829787) (lf 100065759117336) (lf 10805829787) (lf 10805829787)) (node (lf 104466155454634) (lf 131956831289446) (lf 104466155454634) (lf 104466155454634)) (node (lf 1826911) (lf 127553281785876) (lf 1826911) (lf 1826911)) (lf 16040845503))) (node (node (node (lf 1122437) (lf 3391797) (lf 1122437) (lf 1122437)) (node (lf 15503581351) (lf 8486484153190006341676) (lf 15503581351) (lf 15503581351)) (node (lf 13356277897) (lf 1103472078054785036) (lf 13356277897) (lf 13356277897)) (node (lf 128108608413863) (lf 909834889216999492) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3422773267) (lf 3309929) (lf 3422773267) (lf 3422773267)) (node (lf 95119232770189) (lf 8855473082258443518004) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 16443031590) (lf 5302214727) (lf 5302214727)) (lf 8855504637150434525356)) (node (node (lf 88520954929301) (lf 13690830859) (lf 88520954929301) (lf 88520954929301)) (node (lf 101716973625493) (lf 8634085135074296856634) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531270608053633044) (lf 999900281473581064) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1728691)) (node (node (lf 15100813471) (lf 8633995044390051610648) (lf 15100813471) (lf 15100813471)) (node (lf 12819325103) (lf 9150639015030982262860) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 1071957876451164182) (lf 14967070927) (lf 14967070927)) (lf 3260675)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 7896017206044386557996) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 8486529212276024311894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214430625952) (lf 127553684439066) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 13758734477) (lf 3293511) (lf 13758734477) (lf 13758734477)) (node (lf 12416589961) (lf 102266661453876) (lf 12416589961) (lf 12416589961)) (node (lf 113813212455107) (lf 1103509461987557396) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175145191) (lf 127556503011396) (lf 16175145191) (lf 16175145191))) (node (node (lf 12147925139) (lf 3375481) (lf 12147925139) (lf 12147925139)) (node (lf 12819243183) (lf 8412670160794827784246) (lf 12819243183) (lf 12819243183)) (node (lf 12396644407632502292496) (lf 134705074077790) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 131407411994831)) (node (node (lf 102815008776339) (lf 15704342539) (lf 102815008776339) (lf 102815008776339)) (node (lf 100617327796375) (lf 125358553464916) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 7305676342096147333132) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16577781975))) (node (node (node (lf 4630683653) (lf 3277083) (lf 4630683653) (lf 4630683653)) (node (lf 12148056227) (lf 9150404810258172526636) (lf 12148056227) (lf 12148056227)) (node (lf 14295867589) (lf 9150639026026098540640) (lf 14295867589) (lf 14295867589)) (node (lf 8634112179769926238370) (lf 12349374500) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1695919) (lf 3473749) (lf 1695919) (lf 1695919)) (node (lf 90068884478223274941366282) (lf 8043699249423435006004) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 16442933274) (lf 44535388921925) (lf 44535388921925)) (lf 61030076604459)) (node (node (lf 47832447000599) (lf 810742499986800684) (lf 47832447000599) (lf 47832447000599)) (node (lf 16174686383) (lf 9150620988537844842550) (lf 16174686383) (lf 16174686383)) (node (lf 15101206673) (lf 16443375696) (lf 15101206673) (lf 15101206673)) (lf 132507192107217)) (node (node (lf 120957017686156) (lf 1117015861950873696) (lf 120957017686156) (lf 120957017686156)) (node (lf 16711622809) (lf 131956025983066) (lf 16711622809) (lf 16711622809)) (node (lf 999920078253801626) (lf 6493929535256949604372) (lf 999920078253801626) (lf 999920078253801626)) (lf 2007261))) (node (node (node (lf 319495) (lf 3260711) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 8633995055385167888428) (lf 1368103) (lf 1368103)) (node (lf 12027736550504384708614) (lf 1103475376321282056) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003074085041038983332) (lf 12349423658) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 14026940557) (lf 3473761) (lf 14026940557) (lf 14026940557)) (node (lf 3288703019) (lf 9150548929844295155764) (lf 3288703019) (lf 3288703019)) (node (lf 130306155323533) (lf 1103492970386636836) (lf 130306155323533) (lf 130306155323533)) (lf 1062978719843958954)) (node (node (lf 7895918115861830975622) (lf 12080021511) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550856883) (lf 8265060181606887161914) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 7674521149379438624776) (lf 14295916739) (lf 14295916739)) (lf 811059)) (node (node (lf 10671579287) (lf 8043618169236979400728) (lf 10671579287) (lf 10671579287)) (node (lf 855786745484361882) (lf 136355548954736) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690001951) (lf 8560009908611962896406) (lf 53332690001951) (lf 53332690001951)) (lf 140753462083774))) (node (node (node (lf 106507) (lf 3408183) (lf 106507) (lf 106507)) (node (lf 11879637157) (lf 9150593961442522431532) (lf 11879637157) (lf 11879637157)) (node (lf 15638077637) (lf 134702523580428) (lf 15638077637) (lf 15638077637)) (node (lf 8781695141208057757862) (lf 13289062470) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14161191059) (lf 3441003) (lf 14161191059) (lf 14161191059)) (node (lf 792728653582860428) (lf 102266795671606) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 1103478677137915946) (lf 7449862223) (lf 7449862223)) (lf 62129856929839)) (node (node (lf 101715631349909) (lf 14362001415) (lf 101715631349909) (lf 101715631349909)) (node (lf 1098977826827436180) (lf 9150611983537613340730) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1098999269653364932) (lf 8560181037701221892104) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2007253)) (node (node (lf 15100813457) (lf 9150539907251877609496) (lf 15100813457) (lf 15100813457)) (node (lf 860289795624386718) (lf 9150548947436481200212) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8265145767599913156766) (lf 8560199059796312801302) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3260681) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 8486529178191163850776) (lf 2885984291) (lf 2885984291)) (node (lf 5570617411) (lf 8486529211176512684116) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401457250336) (lf 8781695096670051434518) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 9887652990688889487364) (lf 3277119) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879637129) (lf 9150620983040286703660) (lf 11879637129) (lf 11879637129)) (node (lf 114362498449544) (lf 1103472078591655956) (lf 114362498449544) (lf 114362498449544)) (node (lf 62129454243941) (lf 13557497930) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7748434236364146507923) (lf 3309935) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 112162400469046) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 1103490772168654896) (lf 13893198023) (lf 13893198023)) (lf 13503516619794991923246)) (node (node (lf 828750302635278472) (lf 14630469643) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11437260579116744491030) (lf 117661435084876) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1761367) (lf 82472767504396) (lf 1761367) (lf 1761367)) (lf 8121147447))) (node (node (node (lf 1597603) (lf 3162391) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 8855247897879028072492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412128261) (lf 9150639020528540401750) (lf 46734412128261) (lf 46734412128261)) (node (lf 7181459523) (lf 12349341728) (lf 7181459523) (lf 7181459523))) (node (node (lf 385055) (lf 3342667) (lf 385055) (lf 385055)) (node (lf 1044936280432230564) (lf 112162266251316) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 129207314784459) (lf 1103478675795738646) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175145189) (lf 127558247841886) (lf 16175145189) (lf 16175145189))) (node (node (lf 14295441557) (lf 3506553) (lf 14295441557) (lf 14295441557)) (node (lf 12819226791) (lf 8412679167994082541622) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595533) (lf 1103496270666399806) (lf 132505178595533) (lf 132505178595533)) (lf 8855513644349823500462)) (node (node (lf 10805797005) (lf 981901276059746388) (lf 10805797005) (lf 10805797005)) (node (lf 9076653869361651925142) (lf 119861129461846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 828759097855049740) (lf 52232909840411) (lf 52232909840411)) (lf 206716307161192))) (node (node (node (lf 13221568645) (lf 3244321) (lf 13221568645) (lf 13221568645)) (node (lf 12148121765) (lf 117659287601196) (lf 12148121765) (lf 12148121765)) (node (lf 15369543813) (lf 9150666049822886068324) (lf 15369543813) (lf 15369543813)) (node (lf 1603338648727339076) (lf 12349390886) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 3288473613) (lf 3424599) (lf 3288473613) (lf 3288473613)) (node (lf 129205167038635) (lf 9150503893848021368884) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495239061920104460) (lf 1103486373048336416) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 131407546245291)) (node (node (lf 84023517546408279781031942) (lf 954857684640038923) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1080961229026328720) (lf 116560715481146) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5839167571) (lf 16443621486) (lf 5839167571) (lf 5839167571)) (lf 141303419117745)) (node (node (lf 6375612447) (lf 1117024657037197319) (lf 6375612447) (lf 6375612447)) (node (lf 3959775259) (lf 131956428636256) (lf 3959775259) (lf 3959775259)) (node (lf 1810651) (lf 6493974571253223391252) (lf 1810651) (lf 1810651)) (lf 17249001663))) (node (node (node (lf 1630343) (lf 3244331) (lf 1630343) (lf 1630343)) (node (lf 10847144912192639614982) (lf 8855392013067104190508) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14430101703) (lf 1103490769484300296) (lf 14430101703) (lf 14430101703)) (node (lf 57731273252903) (lf 12349472816) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14027071633) (lf 3424613) (lf 14027071633) (lf 14027071633)) (node (lf 3288703013) (lf 8412724202890844700724) (lf 3288703013) (lf 3288703013)) (node (lf 8707854107422429315212) (lf 1103512761596231716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906726061)) (node (node (lf 18143619768341) (lf 12214919222) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 8855392020763685584954) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 828750301493461000) (lf 14698569923) (lf 14698569923)) (lf 2007251)) (node (node (lf 14966841503) (lf 119856968712216) (lf 14966841503) (lf 14966841503)) (node (lf 1564735) (lf 9150566957436944203852) (lf 1564735) (lf 1564735)) (node (lf 123710025162959) (lf 8560036930209727168534) (lf 123710025162959) (lf 123710025162959)) (lf 17249018097)))) (node (node (node (node (lf 286739) (lf 3195149) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 8855473066865280729112) (lf 6644097059) (lf 6644097059)) (node (lf 14161584323) (lf 9150621005030519259220) (lf 14161584323) (lf 14161584323)) (node (lf 123709890896033) (lf 7453250302382673575962) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 95117487743109) (lf 3178821) (lf 95117487743109) (lf 95117487743109)) (node (lf 15637733513) (lf 100067638165556) (lf 15637733513) (lf 15637733513)) (node (lf 127557309071496) (lf 134702523645972) (lf 127557309071496) (lf 127557309071496)) (node (lf 1621357445551800420) (lf 15570763880) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 46730922074117) (lf 3482023) (lf 46730922074117) (lf 46730922074117)) (node (lf 7449485359) (lf 123157516910646) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 1103509463866605616) (lf 16040714439) (lf 16040714439)) (lf 132507192090799)) (node (node (lf 10404368998033136959498) (lf 15301927012) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11437512784544503480342) (lf 126457528238156) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12618104422856248672278) (lf 7453178237092054122508) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2040055))) (node (node (node (lf 1409359877) (lf 3326231) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 7822239236948668891180) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940561512599404548) (lf 8855464095949909688410) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369789635) (lf 127554087092256) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433745) (lf 3457357) (lf 1433745) (lf 1433745)) (node (lf 1044936280432214152) (lf 123157382692916) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 129207314768067) (lf 16442900502) (lf 129207314768067) (lf 129207314768067)) (lf 1908965)) (node (node (lf 14295408773) (lf 3416479) (lf 14295408773) (lf 14295408773)) (node (lf 1450033) (lf 9150566945342316298294) (lf 1450033) (lf 1450033)) (node (lf 15101206733) (lf 1103496271203270726) (lf 15101206733) (lf 15101206733)) (lf 62129856716849)) (node (node (lf 10805747853) (lf 1026940570868416602) (lf 10805747853) (lf 10805747853)) (node (lf 12416639157) (lf 128657222615126) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224209946) (lf 891813890684928012) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 9445854497302812360888))) (node (node (node (lf 11074183301) (lf 3195173) (lf 11074183301) (lf 11074183301)) (node (lf 15369412773) (lf 126455380754476) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182341) (lf 1103458883646619656) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497681093) (lf 8560181054193896308774) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 5435957257) (lf 3440987) (lf 5435957257) (lf 5435957257)) (node (lf 837765199746654370) (lf 8412670159695316156468) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 121510062301387) (lf 1103512761327796256) (lf 121510062301387) (lf 121510062301387)) (lf 131407411962059)) (node (node (lf 118208171548823) (lf 1053936879865249836) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959873587) (lf 125356808634426) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 6493920521460625080328) (lf 6107619411) (lf 6107619411)) (lf 9445818464107209818288)) (node (node (lf 4228112407) (lf 7822194189957278826520) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276699) (lf 131956697071716) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832804045) (lf 91269397528596) (lf 14832804045) (lf 14832804045)) (lf 16577847519))) (node (node (node (lf 1188959098322862084) (lf 3244337) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12282290339) (lf 8855401020266358947884) (lf 12282290339) (lf 12282290339)) (node (lf 8486466157489704943750) (lf 1103503963624030216) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 12752191550) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1543675923) (lf 3457383) (lf 1543675923) (lf 1543675923)) (node (lf 97318390292645) (lf 8486529193584326639668) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 1103490771497566246) (lf 5436465223) (lf 5436465223)) (lf 15906676941)) (node (node (lf 1261025489527685140) (lf 12483354682) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1387137825643986964) (lf 8412697184591615311930) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 46734814781461) (lf 93467615510536) (lf 46734814781461) (lf 46734814781461)) (lf 2023603)) (node (node (lf 53328528744465) (lf 128653061865496) (lf 53328528744465) (lf 53328528744465)) (node (lf 105015911309487) (lf 9150611993433217990732) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245099727) (lf 12349259798) (lf 122610245099727) (lf 122610245099727)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 6715425585324827770924) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 8412697199984778100822) (lf 15235342531) (lf 15235342531)) (node (lf 1153045214564941984) (lf 104463939911706) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 11610988677) (lf 3162439) (lf 11610988677) (lf 11610988677)) (node (lf 12416491657) (lf 8486322028001467220020) (lf 12416491657) (lf 12416491657)) (node (lf 58829979607107) (lf 1103492969312894996) (lf 58829979607107) (lf 58829979607107)) (node (lf 15638257893) (lf 1071984267011932264) (lf 15638257893) (lf 15638257893))) (node (node (lf 10268876947) (lf 3473779) (lf 10268876947) (lf 10268876947)) (node (lf 7449468967) (lf 131953610063926) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192783) (lf 134703731900490) (lf 62128917192783) (lf 62128917192783)) (lf 16175194319)) (node (node (lf 12550627475) (lf 15435874315) (lf 12550627475) (lf 12550627475)) (node (lf 101717107859607) (lf 117661971955796) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 8560027917512914272268) (lf 122609976533143) (lf 122609976533143)) (lf 2023655))) (node (node (node (lf 2483134469) (lf 3162395) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927599370608674) (lf 8486322023603420708908) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 117111747289283) (lf 8855491117547673960538) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 96768029491236) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695879) (lf 3375445) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 131953475846196) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053962173263995074) (lf 1103472078994309146) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 2040041)) (node (node (lf 1237015) (lf 819738704125280280) (lf 1237015) (lf 1237015)) (node (lf 1369155862660497424) (lf 8855464076158700388406) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 123709085556881) (lf 1103512763877933126) (lf 123709085556881) (lf 123709085556881)) (lf 1657386792661942320)) (node (node (lf 120957017735316) (lf 1080983764853276683) (lf 120957017735316) (lf 120957017735316)) (node (lf 136901614297241) (lf 125358956118106) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245001371) (lf 1071957875780075532) (lf 122610245001371) (lf 122610245001371)) (lf 2105581))) (node (node (node (lf 1105927) (lf 3162407) (lf 1105927) (lf 1105927)) (node (lf 125905692565637) (lf 7896125292435443646508) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687948871) (lf 1103469878763061256) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229092) (lf 8781695105466144456742) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9731940489) (lf 3375457) (lf 9731940489) (lf 9731940489)) (node (lf 1053944579064422562) (lf 8265105214304626065460) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 130305886871693) (lf 134702523777060) (lf 130305886871693) (lf 130305886871693)) (lf 1071986469458690250)) (node (node (lf 118209782145171) (lf 1080958476085461003) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550840499) (lf 136351925076026) (lf 12550840499) (lf 12550840499)) (node (lf 6107586579) (lf 8559955857719852957704) (lf 6107586579) (lf 6107586579)) (lf 974931)) (node (node (lf 10805829783) (lf 9150404799263056248856) (lf 10805829783) (lf 10805829783)) (node (lf 104466155454618) (lf 136354877866086) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690034775) (lf 6493974572352735019030) (lf 53332690034775) (lf 53332690034775)) (lf 140753999085790))) (node (node (node (lf 10268844169) (lf 3424565) (lf 10268844169) (lf 10268844169)) (node (lf 15503646887) (lf 8634058105779951190060) (lf 15503646887) (lf 15503646887)) (node (lf 15638077639) (lf 1103473177566429196) (lf 15638077639) (lf 15638077639)) (node (lf 131407143297191) (lf 936856486981271620) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10134659219) (lf 3342697) (lf 10134659219) (lf 10134659219)) (node (lf 130303739125925) (lf 9150620987438333214772) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989323) (lf 1103503965637296166) (lf 6375989323) (lf 6375989323)) (lf 1957999)) (node (node (lf 101715094462613) (lf 14227767303) (lf 101715094462613) (lf 101715094462613)) (node (lf 1098979476296319140) (lf 8486529196882861523002) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1531270608053633044) (lf 1044936277747367944) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1108019663920054450)) (node (node (lf 123705863954585) (lf 9150503878454858579992) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325087) (lf 9150666036628746534988) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 104463671476246) (lf 14967070879) (lf 14967070879)) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3293455) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 8043591158634331406380) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 8855464093750886432854) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 91270202834976) (lf 1859683) (lf 1859683))) (node (node (lf 918828891648401540) (lf 3342663) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15637881009) (lf 7527109350565335220276) (lf 15637881009) (lf 15637881009)) (node (lf 120410416455883) (lf 1103512760522489876) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016103) (lf 127556637229126) (lf 16712016103) (lf 16712016103))) (node (node (lf 14295408787) (lf 3408249) (lf 14295408787) (lf 14295408787)) (node (lf 16040468655) (lf 8486457137089800208438) (lf 16040468655) (lf 16040468655)) (node (lf 12396716465226540220432) (lf 134705745166440) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 16040943823)) (node (node (lf 120409073901723) (lf 16107233392) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642742935) (lf 126458065109076) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108003719927611542) (lf 7453250294686092181516) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16577781943))) (node (node (node (lf 4630814725) (lf 3293467) (lf 4630814725) (lf 4630814725)) (node (lf 15369281699) (lf 102266124582956) (lf 15369281699) (lf 15369281699)) (node (lf 15369609413) (lf 9150666047623862812768) (lf 15369609413) (lf 15369609413)) (node (lf 1876069) (lf 1044936279626416164) (lf 1876069) (lf 1876069))) (node (node (lf 927837191354318982) (lf 3490133) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 8265060178308352278580) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921869) (lf 1103509462390210586) (lf 44535388921869) (lf 44535388921869)) (lf 1630363545429098570)) (node (node (lf 47832447049751) (lf 837764092583575563) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879686289) (lf 8855491097756464660534) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 1103509466014089296) (lf 16174948497) (lf 16174948497)) (lf 132507191877809)) (node (node (lf 1302559) (lf 1080989262411497483) (lf 1302559) (lf 1302559)) (node (lf 1116994424628740248) (lf 136354072559706) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 990912328639266970) (lf 828744804740546580) (lf 990912328639266970) (lf 990912328639266970)) (lf 1941725))) (node (node (node (lf 581639) (lf 3309863) (lf 581639) (lf 581639)) (node (lf 56628540137507) (lf 8855355984270085161004) (lf 56628540137507) (lf 56628540137507)) (node (lf 12027736550504854511622) (lf 1103478674856214536) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1892455) (lf 1071957877793341482) (lf 1892455) (lf 1892455))) (node (node (lf 10805715081) (lf 3490145) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131661) (lf 8412697181293080428596) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 1103496268921569316) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1071985919098699946)) (node (node (lf 7896026202252887867526) (lf 12080701492) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282388643) (lf 8855355991966666555450) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 82472499068936) (lf 14295916691) (lf 14295916691)) (lf 679987)) (node (node (lf 12819095707) (lf 8412553050711841521688) (lf 12819095707) (lf 12819095707)) (node (lf 483381) (lf 8634031101774372962380) (lf 483381) (lf 483381)) (node (lf 123710025195735) (lf 828752501456273430) (lf 123710025195735) (lf 123710025195735)) (lf 135255903944894))) (node (node (node (lf 221195) (lf 3424567) (lf 221195) (lf 221195)) (node (lf 12416508069) (lf 8486529189186280128556) (lf 12416508069) (lf 12416508069)) (node (lf 14027366537) (lf 1103496267310956556) (lf 14027366537) (lf 14027366537)) (node (lf 9076843046387410583718) (lf 999907981276201030) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403111059) (lf 3457387) (lf 10403111059) (lf 10403111059)) (node (lf 1062946280693907620) (lf 7527109351664846848054) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448523) (lf 134702523826218) (lf 14027448523) (lf 14027448523)) (lf 62129856897071)) (node (node (lf 6789122479188201341064) (lf 14362402902) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1098979476296204436) (lf 8855473085556978401338) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1098999269653364884) (lf 111059801817096) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2007221)) (node (node (lf 123705863905425) (lf 9150548914451132366872) (lf 123705863905425) (lf 123705863905425)) (node (lf 1597507) (lf 8265123246295321624660) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 114359276273686) (lf 1843297) (lf 1843297)) (lf 3547567))))) (node (node (node (node (node (lf 548869) (lf 3293449) (lf 548869) (lf 548869)) (node (lf 3422855203) (lf 8634103130781108699160) (lf 3422855203) (lf 3422855203)) (node (lf 6644359235) (lf 8855464092651374805076) (lf 6644359235) (lf 6644359235)) (node (lf 193520556703776) (lf 7453223280784909303834) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 9887797105876965343236) (lf 3309887) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15637815463) (lf 8855491092258906521644) (lf 15637815463) (lf 15637815463)) (node (lf 1044949476048404616) (lf 1103473178103300116) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 66527500755045) (lf 13960151120) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1220629) (lf 3408241) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 116560447045686) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 1103492971191943216) (lf 14966972619) (lf 14966972619)) (lf 132507192090855)) (node (node (lf 828750302635262088) (lf 15033491552) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11437512784544503578662) (lf 119860458373196) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 47834326425623) (lf 6125012663782550487052) (lf 47834326425623) (lf 47834326425623)) (lf 7986798679))) (node (node (node (lf 873787397950718084) (lf 3227927) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351717) (lf 9150395803058917769260) (lf 1351717) (lf 1351717)) (node (lf 55530505150469) (lf 9150666042126304673878) (lf 55530505150469) (lf 55530505150469)) (node (lf 7181459491) (lf 999900283084193824) (lf 7181459491) (lf 7181459491))) (node (node (lf 81605370723245044590002182) (lf 3375437) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1044931881714614408) (lf 116560312827956) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 120410416439491) (lf 134702523662358) (lf 120410416439491) (lf 120410416439491)) (lf 16175145189)) (node (node (lf 99516071190661) (lf 3539321) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040452263) (lf 8486466144289054965814) (lf 16040452263) (lf 16040452263)) (node (lf 15101206735) (lf 16443228222) (lf 15101206735) (lf 15101206735)) (lf 1974385)) (node (node (lf 10403094669) (lf 1080980466318344203) (lf 10403094669) (lf 10403094669)) (node (lf 9076626847213796245654) (lf 123159664394326) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 50033349713947) (lf 96766418878476) (lf 50033349713947) (lf 50033349713947)) (lf 25233924214))) (node (node (node (lf 10000375941) (lf 3277089) (lf 10000375941) (lf 10000375941)) (node (lf 11611185285) (lf 119858310889516) (lf 11611185285) (lf 11611185285)) (node (lf 125908377247941) (lf 9150639029324633423974) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603338648727339044) (lf 999900283486847014) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 5435957261) (lf 3490135) (lf 5435957261) (lf 5435957261)) (node (lf 102816082649251) (lf 7896161325630509187124) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495237412451287052) (lf 1103496268653133856) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 130307900334283)) (node (node (lf 100615582834835) (lf 981879282806915083) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466419) (lf 117660227125306) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 1103509466953613406) (lf 6107603027) (lf 6107603027)) (lf 9445818464107210014928)) (node (node (lf 2080595991) (lf 1117024658043895920) (lf 2080595991) (lf 2080595991)) (node (lf 34638576050203) (lf 136354475212896) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305045) (lf 828750302298767380) (lf 15101305045) (lf 15101305045)) (lf 17248936159))) (node (node (node (lf 1122313) (lf 3260715) (lf 1122313) (lf 1122313)) (node (lf 10847144912193109417990) (lf 9150539918246993887276) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15503843527) (lf 1103492968507588616) (lf 15503843527) (lf 15503843527)) (node (lf 56631493189671) (lf 1071957878195994672) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 14027202705) (lf 3457381) (lf 14027202705) (lf 14027202705)) (node (lf 26941055082509) (lf 8486511179185817124916) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 1103475378334548006) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175177957)) (node (node (lf 13745439023113) (lf 12214255627) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187621) (lf 8043744288718243676218) (lf 3557187621) (lf 3557187621)) (node (lf 14698569875) (lf 87970057289736) (lf 14698569875) (lf 14698569875)) (lf 2007219)) (node (node (lf 8191210140627843104918) (lf 123155503644696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638576148511) (lf 9150593979034708475980) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321431) (lf 828755799991205910) (lf 15101321431) (lf 15101321431)) (lf 17249018081)))) (node (node (node (node (lf 548883) (lf 3244301) (lf 548883) (lf 548883)) (node (lf 3422904355) (lf 9150620972045170425880) (lf 3422904355) (lf 3422904355)) (node (lf 15235326147) (lf 9150639019429028773972) (lf 15235326147) (lf 15235326147)) (node (lf 141302345375905) (lf 7453277323980437848090) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 11611021453) (lf 3195205) (lf 11611021453) (lf 11611021453)) (node (lf 12416589989) (lf 7896026217641687826484) (lf 12416589989) (lf 12416589989)) (node (lf 1663051) (lf 1103486372243030036) (lf 1663051) (lf 1663051)) (node (lf 1621361844068098150) (lf 15973417070) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 46732801155093) (lf 3359091) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 125356540198966) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 1103512762401538096) (lf 16040845519) (lf 16040845519)) (lf 16175194343)) (node (node (lf 10671579283) (lf 15301640203) (lf 10671579283) (lf 10671579283)) (node (lf 105015777091763) (lf 128656551526476) (lf 105015777091763) (lf 105015777091763)) (node (lf 12618104419007622332438) (lf 8781343810401557757964) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16712130791))) (node (node (node (lf 2483101701) (lf 3424537) (lf 2483101701) (lf 2483101701)) (node (lf 55528357404677) (lf 7896026213243641315372) (lf 55528357404677) (lf 55528357404677)) (node (lf 13758931139) (lf 9150612001129799385178) (lf 13758931139) (lf 13758931139)) (node (lf 15369789603) (lf 828753601907441700) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695889) (lf 3490125) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 125356405981236) (lf 1400875) (lf 1400875)) (node (lf 981897982156300482) (lf 1103503964563554326) (lf 981897982156300482) (lf 981897982156300482)) (lf 16712081641)) (node (node (lf 14295670933) (lf 3383707) (lf 14295670933) (lf 14295670933)) (node (lf 1369121227842879504) (lf 9150593966940080570422) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16174948557) (lf 16443293766) (lf 16174948557) (lf 16174948557)) (lf 62129454063665)) (node (node (lf 14832377997) (lf 1035947770123173978) (lf 14832377997) (lf 14832377997)) (node (lf 101717107974297) (lf 131955757547606) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558295504352788506) (lf 909828289194442764) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 1153058410315284664))) (node (node (node (lf 13221666949) (lf 3227941) (lf 13221666949) (lf 13221666949)) (node (lf 15369281669) (lf 128654404042796) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172895966150788) (lf 1103463281693196296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909316706469) (lf 111061815083046) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 3288604689) (lf 3473755) (lf 3288604689) (lf 3288604689)) (node (lf 1053937981860438178) (lf 8486457135990288580660) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 114912724082829) (lf 1103473179177041956) (lf 114912724082829) (lf 114912724082829)) (lf 131407411962027)) (node (node (lf 118209782161559) (lf 1053936877918584843) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691405347) (lf 126456320278586) (lf 3691405347) (lf 3691405347)) (node (lf 5839151171) (lf 828743704423596040) (lf 5839151171) (lf 5839151171)) (lf 9445818464106941382832)) (node (node (lf 6375596055) (lf 9150359763266782461976) (lf 6375596055) (lf 6375596055)) (node (lf 105015911211163) (lf 136354743648356) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810645) (lf 12349243412) (lf 1810645) (lf 1810645)) (lf 16577847487))) (node (node (node (lf 1188963496369373188) (lf 3309873) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15503515811) (lf 9150548925446248644652) (lf 15503515811) (lf 15503515811)) (node (lf 14027382981) (lf 1103509461182251016) (lf 14027382981) (lf 14027382981)) (node (lf 108203214755541699262988326) (lf 1044939579503476798) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1812111379) (lf 3178857) (lf 1812111379) (lf 1812111379)) (node (lf 97318390292621) (lf 8855464075059188760628) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 1103492970520854566) (lf 6376005711) (lf 6376005711)) (lf 15906676909)) (node (node (lf 1261021641035644936) (lf 12482723851) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 101716973740197) (lf 8412724206189379584058) (lf 101716973740197) (lf 101716973740197)) (node (lf 186922681647172) (lf 891813890416492552) (lf 186922681647172) (lf 186922681647172)) (lf 1859795)) (node (node (lf 1297054836638023696) (lf 131951596797976) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 105015911309471) (lf 8855473095452583051340) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967070935) (lf 999900282413105174) (lf 14967070935) (lf 14967070935)) (lf 3195139)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 98967589650476) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 8855419057754612645974) (lf 14161633475) (lf 14161633475)) (node (lf 9445746397716005126304) (lf 8560181047596826542106) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 13758472325) (lf 3211591) (lf 13758472325) (lf 13758472325)) (node (lf 15637880997) (lf 8855256909476329340980) (lf 15637880997) (lf 15637880997)) (node (lf 99739700883462732043010058) (lf 1103496267847827476) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803303) (lf 8560181067388035842110) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 99516071190675) (lf 3506547) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 136351656640566) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192781) (lf 134704134553680) (lf 62128917192781) (lf 62128917192781)) (lf 16175194287)) (node (node (lf 14698111123) (lf 15704342535) (lf 14698111123) (lf 14698111123)) (node (lf 135802102669463) (lf 119860995244116) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951430) (lf 6494019602851450667020) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2023639))) (node (node (node (lf 4630618117) (lf 3195163) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 8633895976193365557292) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311491) (lf 9150666044325327929434) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442819) (lf 8560081973902582349860) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433759) (lf 3391829) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 136351522422836) (lf 58827831861283) (lf 58827831861283)) (node (lf 1053962173398212802) (lf 1103473178505953306) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1925227)) (node (node (lf 30238247673875) (lf 10201653272) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702701) (lf 9150611981338590085174) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579089) (lf 16443326538) (lf 132505178579089) (lf 132505178579089)) (lf 1657386792259289136)) (node (node (lf 120957017735308) (lf 1035951068658057312) (lf 120957017735308) (lf 120957017735308)) (node (lf 12416622745) (lf 126458467762266) (lf 12416622745) (lf 12416622745)) (node (lf 999920078253867210) (lf 111060070252556) (lf 999920078253867210) (lf 999920078253867210)) (lf 2105565))) (node (node (node (lf 73735) (lf 3211559) (lf 73735) (lf 73735)) (node (lf 125906229436549) (lf 8043699245025388494892) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027664488512300269574) (lf 1103472077786349576) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9003056068993060733092) (lf 96768432144426) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10805715085) (lf 3408225) (lf 10805715085) (lf 10805715085)) (node (lf 1417261) (lf 8412679166894570913844) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 1103489671851704356) (lf 130306155323589) (lf 130306155323589)) (lf 1071986469458690218)) (node (node (lf 118209782210711) (lf 1116987274648551468) (lf 118209782210711) (lf 118209782210711)) (node (lf 12148170915) (lf 7822338323837052616762) (lf 12148170915) (lf 12148170915)) (node (lf 14430150867) (lf 6493929528659879837704) (lf 14430150867) (lf 14430150867)) (lf 974899)) (node (node (lf 12819112095) (lf 102264782405656) (lf 12819112095) (lf 12819112095)) (node (lf 104466155389082) (lf 131957099724906) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690034767) (lf 828750302432985110) (lf 53332690034767) (lf 53332690034767)) (lf 140753999085758))) (node (node (node (lf 1187977) (lf 3473717) (lf 1187977) (lf 1187977)) (node (lf 127005875298467) (lf 8855419034664868462636) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027382921) (lf 1103475376589717516) (lf 14027382921) (lf 14027382921)) (node (lf 9076870068535266394310) (lf 13154844740) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403094675) (lf 3359083) (lf 10403094675) (lf 10403094675)) (node (lf 130303739125901) (lf 9150639001836842729524) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 1103509463195516966) (lf 6375989319) (lf 6375989319)) (lf 62129856929895)) (node (node (lf 101715631349911) (lf 14228185172) (lf 101715631349911) (lf 101715631349911)) (node (lf 1098979476296319124) (lf 8634103149472806371386) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 186922681532436) (lf 1071957875511640072) (lf 186922681532436) (lf 186922681532436)) (lf 2040053)) (node (node (lf 10805780625) (lf 8412670144302153367576) (lf 10805780625) (lf 10805780625)) (node (lf 12819292335) (lf 8412679184486756958292) (lf 12819292335) (lf 12819292335)) (node (lf 14967038159) (lf 108861718052886) (lf 14967038159) (lf 14967038159)) (lf 3326211)))) (node (node (node (node (lf 1597575) (lf 3178773) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 8412526040109193527340) (lf 15235080355) (lf 15235080355)) (node (lf 55530505150531) (lf 9150611998930776129622) (lf 55530505150531) (lf 55530505150531)) (node (lf 6913040483) (lf 7674638256163890004000) (lf 6913040483) (lf 6913040483))) (node (node (lf 139275) (lf 3162443) (lf 139275) (lf 139275)) (node (lf 15637815433) (lf 8412553066105004310580) (lf 15637815433) (lf 15637815433)) (node (lf 129206509478091) (lf 1103469879702585366) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712016103) (lf 130855172161606) (lf 16712016103) (lf 16712016103))) (node (node (lf 117110136283283) (lf 3424633) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 8855392018564662329398) (lf 11745452199) (lf 11745452199)) (node (lf 12396716473473078771728) (lf 134706147819630) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16040943791)) (node (node (lf 120409073868947) (lf 16107044875) (lf 120409073868947) (lf 120409073868947)) (node (lf 135802505322647) (lf 128657088397396) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553853078) (lf 93467883945996) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16577650871))) (node (node (node (lf 9463472261) (lf 3326235) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499043) (lf 9150422824656682041388) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758931077) (lf 9150621013826612281444) (lf 13758931077) (lf 13758931077)) (node (lf 57731139264581) (lf 104464611000356) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1187857) (lf 3539285) (lf 1187857) (lf 1187857)) (node (lf 129204361732267) (lf 8412634130898297126964) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336231399437) (lf 1103472079396962336) (lf 42336231399437) (lf 42336231399437)) (lf 1630363545429098538)) (node (node (lf 84022336846697872777953286) (lf 11543830572) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686381) (lf 9150639002936354357302) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353681) (lf 1103512764549021776) (lf 132506252353681) (lf 132506252353681)) (lf 132507057856721)) (node (node (lf 2214846491) (lf 1117019160485757030) (lf 2214846491) (lf 2214846491)) (node (lf 1531963) (lf 125359358771296) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 7674521155976508391444) (lf 15101305051) (lf 15101305051)) (lf 140753864851676))) (node (node (node (lf 1122439) (lf 3326247) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 9150503889449974857772) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893165251) (lf 134702523547656) (lf 13893165251) (lf 13893165251)) (node (lf 57731273482311) (lf 111062083518506) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 11879456905) (lf 3514795) (lf 11879456905) (lf 11879456905)) (node (lf 3020251173) (lf 8486484157588052852788) (lf 3020251173) (lf 3020251173)) (node (lf 8117504253868195217548) (lf 16443015204) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175177963)) (node (node (lf 7896026205551489900678) (lf 12080021515) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282388627) (lf 8265096210403906191418) (lf 12282388627) (lf 12282388627)) (node (lf 14698602707) (lf 8559964864919107715080) (lf 14698602707) (lf 14698602707)) (lf 1666396739890462770)) (node (node (lf 14966579355) (lf 112160387203096) (lf 14966579355) (lf 14966579355)) (node (lf 483373) (lf 9150539935839179931724) (lf 483373) (lf 483373)) (node (lf 123710025195727) (lf 7453223278585886048278) (lf 123710025195727) (lf 123710025195727)) (lf 2105593))) (node (node (node (lf 352267) (lf 3522871) (lf 352267) (lf 352267)) (node (lf 11208532105) (lf 9150611975841031946284) (lf 11208532105) (lf 11208532105)) (node (lf 15637979273) (lf 16442818572) (lf 15637979273) (lf 15637979273)) (node (lf 9076870068535266164902) (lf 1044943977549987910) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013723795) (lf 3506539) (lf 12013723795) (lf 12013723795)) (node (lf 1062946280693907596) (lf 7822257256844736544822) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448519) (lf 16443064362) (lf 14027448519) (lf 14027448519)) (lf 61030076833871)) (node (node (lf 720660063086346376) (lf 14362001419) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1499191) (lf 9150639005135377612858) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 127552476479496) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2023543)) (node (node (lf 1008894837821472912) (lf 8634058094784834912280) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4765294659) (lf 9150566961834990714964) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 122055857782806) (lf 53332689952801) (lf 53332689952801)) (lf 3178761))))))
set_option maxRecDepth 524288 in
private def p37067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x245c3af4849922a1d7a3fbc90f0ebd0f8e44083e28423212410840138fee004a3f9c7f300251fc63f880128fdf1fbc00947eb8fd6004a034c0c900ae01a27d8c05b1f613d4e07880591ea53c9e2e78f269fbb06fc7ee4fe38fca3c4232ac7790ca90de63be837886f71df41bd427980c609e23d5c7770f5515f63bd857c82b301840ac415f80c2057a0b0c06102c10576030815c82b701840ad46538ef2194a32dc7790cb5195e3bc86568cb31de432c45838ef6160a2bfc77b0afd15ee3bd857a8b031dec2c043778efa0dda1bec77d06f90dd63be83748f5b1ddc3d647af8eee1eba44ec17511393b9e3be8ee69d53018c7544fe18fc61efa7efc3291ee53dae03081d502ee0562034cf6b00d1216e0ea806102e6216a7eec07d01de062a7edc637004d3f6642281ee9faf1bc417e4fd58f221eaa7acc30b019e0cba431cf5910c53b563058ed480e3032c038446d80ca11b27e9c6e505fd3cfe38488838fc21f6a42cc31303920f1c79f83eb10b2246444148a5911222927e8c52f09b9202e4058835925220d2159cf3f05663baa7e7c07b018a0b9c01a80849f9b008c2274fcb83be3f027e4c1d501793f1e012844e9f8b142c340426380b6098a7e1c0e709fe02f27e0c0e71f7f140405e4fbd867602f27ddc6b30ea13ee606d81ba9f6f0cf405e4fb5912a1ffa7d9c3b107453ec61878f3e9143225c49588a09f370c5c05e4899868202f240dc6b30e8d205e0738fac814f029c40b881b125224643ff88991f36115a7d7c6a10ced3eb603183190179000e1c180029f5714c405e4fa9805602227afc4eb00ae3d7a7d3c05708b13e9619182d49f3b015c7ce4fa38d3219da7d0c80311613e7e40b80a69f3b029c40b89290ffe01b27a1cf4304c53e6e003806c922324b4488875e9e9b015c7a64f99900621b27cbc1691f2b03247c9c05700e13e46296861a9e9b00bc034485d82d203241848002905717fc28f400380ae000c469885d04c200340028f4c8007015c403882b0005221648188849073209c41c48198026029c40c87ee912324644484f8f842a0bfa44ec0f51ee1221e444889c907b221c469883c9f1b0c743a34f6b9ed607ba7c5c803101d3e262a685d50b550ae603f82b89f0f0c0c1808f85862e0b527c1c3dd16a12056459888910293e0610d831f05a93dfe23485a09efb151c79947fb8ff622f277bcef70c05232e49688ca923f248448f481d903a029a45bc92d116d3dee299874c9ef31a1c75c4f7789b202727bac69b0cf93dce28180bc9ee301840f0839302b1218649488609edf079405e4f6d923221627b5c84510072464401480d92562032434c86906653da635987489ecf191c7a3c75f1e8e23827b0c92b10c53d5602d8f6090ab012c04e47f5807e01040dc47ed90aa21743f687f50ffe226c7aa4f659036029a7aacf5500d93d8e42e88d311353d8610482629ebf100c22c4f5d86420b52001c069000604fa7adc085065e20347acc92b10d53d5e27e80bc904f2464413486f8fea21ba7aac00708b120964948824921701a4053890b0ffd20ee481883a9dd73bac1974f499e9221527a9c1c7027d3d464948854906f24ac41b48959252225240cc92b10313d3e067884183de029c485884090b703d40ac48299052240c42d4f4d827e01a47a5c8251e9324a43ff4821925620827a3c92f121d3d163fa885c91f324b447c4f4390ba029c3fa881c9e830c841684f3f8412098279ec0fd03413cee1978869814e21a4485c929102d1fe63fc890a9e73144c26e4f378a5a1d1a43fc7e10e1e1f5a3fec77b087617342bd421f8ffa21fa10ec21d043e1dd279ac7770d3a1eaa799c5711e6322f43d387fb8ff62492797c09109cd3cb648e8873925a21ca795c77d06a60dda771cee3004d21e649788789e531d741c44f2783ee3c8a792c1e91e4704940da4f218a9a16aa78fc77b0aae173c092857c9e3b01e42454f1b82760e22489c9130ebd22e649088b89e331e343eb4f17827605b2418c7fb10613c5645a88c9925e2322789c8c9125e246a788c7770d5e1eaa787c75f119a24844894f0d8b1622d4460c92f11813c2e1ea83d706c20b3a43ac92110e93c2601080230c753c1e2e8809103f606da782c22306460b3a781c78b02761632780c32105993bfe18f82ce911b151c2aa842b8856004c44689290fd53bf637185c3094a137277dc7a31df3180477bc91f1242236277ac7790ca61ef42bd4ef38a8a15ba10bc217042a0f62778c3d507b20854777c321059d16462ca85910209167e208859e9ddb141420884b697d32fa477686850d162fc2776cbf50d0e2fba5f4cbed17d61a245f44eeb90aa24a44344ee9815602bc2fd87970b391ec63c687b09dcf0d541ba4ee5816a009a771c21704321dd2770c507096d3b7e3a38751063a3b7628780bc9db703ec2b44ed98b92138a76bc7690ede166a76ac5011da707642fd4ed18b92139a767c6f10f7d3b363bb878d0f5d3b2e07183448b3f141425745998b3e1dac2cc460f8c1e18343df4ec98efa093432d4ec78816132c762c4fd095d3b0e12b8243004d3b0637887651d7f17443df4ebd86460b4275dc21b05993ae63d286471d6f2474471c92d11c53ad62e487be9d6712442d74eb18a4e14ec05e4eaf8f061e9a756c7850f4d3aae2ad855d004d3aa610d831f04f13a9e2ea854d0b51) (ReplayFast.packedGroup 6 0xe36276905f08b90e161c28757071944d63c89134a2830b6415c513f805612f4043513d8fbe44d241cc167107144ee0268132a27319d413c512583ae0fec89280ad03fd44de3f391358d6a1eaa899c1c701e2062a898c31b07f524a6060802b125144be19080bca25b1b8c36b512b8fde2002894c1d7017924a60358929100120e607681c7031620e40a0480b90160212893c051004d44961fd83290bce448e3f187d4a24318cc88fc79d0ee9218e183832f10c60ae288ec307040a0b6415d511b89f2198422c511983b603f40b0511783ba0f3c19083faa22b0f3c78042f985f2036404e51138ba2026c0dd5111807e0272887c61f0c8d44362a28570a217187c3fb4f678c3e3d9a884c5cb0c29441e1dc8376a20b09141ba510382460edc1bb51018b8e1efa87fc5c70af543f62af85b8a1f710f432950f98876160a87bc5590ff943d62ef84b0a1e715642bd50f18dbe1efa877c0db0a8143b632290eb91ca23ea874c7e50f7d439e3738750a1cb036c04e50e38b8215642be50e1916e238c32287590add437e2ac8580a1bb094c1bd50db8d4a194a86cc35506f5435e2e1809b21ab06640dc50d38f3e1682868c79f0749433e2208582a19b1fa43df50cb80f2061a864c7e90a72186a863c5570af943163be87bea1870b141ec50c18c561b5285fc5c3094a16da85ec5c5217142ee46b8600a17306642dc50b780f2123285ac91d0f4d42ce46b88d9116e247c2b887550f4d42c60968580a15f18bc3168026a15b144c30050ab8ae215bc083841d0376139c854c1e90a26181a853c5590b6d42963b585b691330ce444c50a38ec21efa850c7170e2a02f484e853f0c2d427e38b80bca13b07ec0f980bca13704bc1bd5099824a15f284bc3290e4942561268374a12711bc2bd5091858a1b5a847c62b0ca9423616283d2a11722b4467508986aa0f4a843c323210b08541675083810201ec83e5081810201fc837507f923e23ea83ec517098941ee3e883d4a0f33e2483bc8cd20eb247c3d350738a0241c629f80bca0df1884360506d8a8e16ba835c7970fb941a606b80bca0cf170c2de501183de404404243eb878e0faa832c4b3096e102c76850638806418622c905f9f6a01b282ec1d901ca3efa82dc03120b3032c03650578c621b5282ac0c5097e00dc04450538b9606ea828c5ed0abe16da381c6f109c9186639486610e05184e30c87b70c25413e0ed817502b141361d88160a09707341c1813ea093157c2df85dd0b6d411e0c38158a01b1b8480650458e7a0d127edc6391fb5410e2e787bea08311b4243503f8f321f5220ac5e70c21104e20a84130ee940f62ab857aa07723c446685a8a0731c543ea50378a8e16a281ac35306e940ce285846ca06313bc44f502f80c2078405e502d8c1607fa815c7970fc6179c3ec502980d63e2c043502783c60562812c6e30db5408e38e87d4a043212c119501f8c56194a7e4c6df0e121b623a2c0611f911d063a287410f7d40760f283faa0371f843df4843878e07240c54837906e210c0f75019863607947e04edd83ca3b7280bc5570ff940561ff8456a0271c2c05e4fdf83c201847ef5011901a210a807c5a31da90e7e1cf83990ee93b761948edca01b18ac36d47438982021a39fc7430e7e1efa805c02104b1402608d90078476009a802c7cb0f7d3fe67fc83faa00710242365001805e01b27ffc77d0eee0ef27fec78d0f553fee1fd87971ff30ca43ea492f872624ba7fbc3ff08b13fd627f846c9fe71e5c3ea4ff18dca0bf27f7c1e11fdb03d40ac4feb8c3e3ae27f4c5390ea13f9e2e581b89fcb1f2436c4fd58a5e1d427e1c6e30f7d3ea601080ff06ee09627a9cfb110523d4a7d3c8c70ebd3e7e46485a89eef0efc1fd4f6381b63dda207c40f081a1dd27adc1cb113d3d160358f4b1ea53b363ef8ecc9e871f8c75a492f9ee2057c07f83d9125b0fec194892b8fc61e5c2f387d490cb032c183802f05b2081415d891510c9244e062803505ce244a494c80d010924860428915101d24660b48f5287533d14403806c87430e843b683a8922f3d8c22c4915900601b2038c05700e10ace02d82b2922701ec7ad488d80b63d0a2a9c55311191fb602e87ec90b3016c42c482b89de20aa487c30b06691ec63bb87b0921b01947e1485d83822172482c4ed1f4d240e03d8fa880db015c036406f80ae01ba035c05700d5062e03e818a84c3016c130408980f60222045c07b01150aee03f82ba831b01f40c6445b80ba116a22cc05d08b1021603d80848933020424c445780ba115a22ec05d08b9099602d826484d3016c134426780b6099a0a2c0590289050602c8140828701640a1413f80b204fa24bc081092d021e03d808691fb145c26148f78eee3f52478c9211225231649088c490fb248443e482f924220ba472c92111c922a649688a88fe324643f848df923223c2427c919109d208e48c8822913f24a47cf47eb92521faa445c929113d20ce445883291bb237c46e48d191be2342463c8df118d22f646f88bc915f237c45748f5921a23f2476c90d11d922b648688ac91cf243447347f7925e1fda108c92f042123ce49788f691d724bc4754889911223d2459c8891165224e444889291a7234c482488f91a623ca429c8d310a50f8e48183e2908f240c42347ef92561fba440c92b111d2136495884c8ebf)) (q (ReplayFast.packedGroup 6 0x234426385ad083a108c4da90f3134d253e4e086eb129d4a9e28b8600a5334a644af52a587ba25ba94cd2990dca4a8e1f08940a5334a644cd493d87ba0f8449e52a18eda0f4a94fc7fb1d5d4a763c18f31240d4a661f092990dde250294dc91f0f494a6694a808100f601fc94c86c111fe22bc4689083098a144c94d929d131149b60cc926ca53b1ef43da8610a53701f404085d30b5a26242f08984a53318844c7529787c2255294ac3e112821bc44b9529386b60e8a34fc69f0f614a4634587a8a51f41dc75347ab8af61dac3d5528d8ea61b02945d07f0f4d4a263b8867ca50f18ac3708654a50b1d742b752838e6e45343d447ed81961fb2302c1e90c094a061aa83d4a4ff0b647ac527d8a120c8c36887248fdb00143f64269841209a293dc7970abe17bc2cb50fd8bde43f293cc3dd13a149de3f187d896eb1a2c3448b74a4eb108c8a852738a8a163a938c5c70af949be07380e30c2520a6606842317e1050e4148142a4db15642dc526b8eea103c77fc635004d17960fc909d0bca056a10dc21b1dfd40fe81f83faa4d303f47b852678dc618dc25186d4a4cb172c931c7e9240149861098278a4bf0b1417e525d80fa03c40e38818a3b31e0430f91d90f4947fe33491fea4b71f9c3df52598ba206ea92bc5cd0b0149563b287610b41494e37687791e8549462a3856ea49f150c2b7524d90ae098a925c5a30bf540463f087d48187030c80852498ad21dd20a0c1cf0b120502923c2e704060c24923880f109e3db48b2826106ca0dfc1de524785ce0212001c1cd0005491603f82090fdd490e2e790c6a4831dbc2c049b7a42226da91fd14d0e6148f61c1885ca4770b9c044523992461ea291bc20304c148d63fd87a8a4670194030876f0ed21682918c7fb0add3d561878f5490d7213443552018dd61efa6f5c199240108363cc8dea8417083410587f6a45f1e8c916c7f7123548ae3148654a4531dbc3b4859c9ea71df475f467f82d23d4a001c313000519ee33f87690cf5489e25286d4a44b1bc404d84e6a4231e5490852238806125a8d9c3b30f6141863c58545236615ca002c011000a4182910c6e70ca5487e21688811001371e30f86448273018402f8dc6826f04e409b8818a43b1bbc3df4dff827637fa90dc10f0aed486634e848a9f333e64199521780ca01842ab859ca27b1e3489e4dc79ab6371c6a7806100be35660b28d589b8f01846ad805f1ac9356e6ad816902d636f26adcdc702ce375a6a8cd5b02ca354290ac5c5033206d2909c227065a0a9a904d2091e0536fe0b4816b1b7d484603280630e1e19fa711c5c50f7d37ae031806107e20d6c1d54d6f80ca018402f8deb1ade05a4711520f80c601841a983a6a41b0194031920b8c5219f2904c8c111a9481e087910c8fdb1fb413152058ede1dcc112520385aa48061ad83d4a3ff0c5413149158b9e15ea451c51b122a22c2448c891114540e63f09038a3fb1c6c3188676a3f7134420584aea3f31e643eb51f79d7e02720a2c1c701e205128fac56123e710643ba474f82e6056a134c30f04d11d2e3a587b50e9d47c62e1849d20a147be0268658a3c7172c8f151ed8efa3b3a8f1d1e323d740ac49583290bce1f8c30a81d723d318448a18eb0a3cf06dc82991e581ee0682849c5e70fc618442ab90930b2d478e3c18baea3c314d48efd09d10ed477647a88ce9db3419476c487191e621c28edc0610179476648e88e30c891ce63c68f190e721eaa8ebc70f23ab1e543ea51d38f021e8a8e8c5570f3e1dd27fac4891fea12328e7c79307661eba3adc75b06d93cb6310864490ef172c30b43af875e3caa3abc68b0eae239c32387530eb61e94796836c8eaf21dc491836d0eae1e928e6c1d7225d472e3ac856d0c91472625284e4a36318a48d851c7915e23a2876c62121da1af28e2c359023e0dea8e1c62111c223cc35e51c18dee188c35e51bf8de2026c17f51bd886611140134fcd802a3f328ddc8e5121146e6083836ca36f091417d51b5848a0df28d9c8b5118216328d8c6930ca521fe3ca887ea35f041c2b851ad880620628d5c42323531d7c8d3c8bd0add46962488ea6a347174427151a180f21a842348488a33f107432b519d8f0a3ae28cdc8e710ed46663de82fea32f171c8635195845a3ae28c9c6210c8d46463b8837aa31f1e147be518d89221af28c5c4910b5146262a385709e371e2c78d518789221b028c2c5590b79460e3de81b6a3031534759517f8ba616aa8bec8e70c8945ee289848aa0c713cc83149278c421a2c323421f8f0a0e243d3821f124d45e645e8570a2ef249475649038bce1852035c02b00d63e2c48151758f221eba8b9c7090e99088611082230ee945c63d9836122df1dd411183d8a2db3a9c2ea88cb11ae180a8b5c0e70a8145a602d82030fd5459e04084f5113d45961018232a2c7011c8b0c0d905de02728afc0e322514576071915b83b202f28acc31705da455e10a82cca263075c89851558a8e16aa8a2c68b0c96449675b87a4925b45141de912503ae07fc2f381d7125a172c8aa85270fc618428aad14303ae44bc1ec81a3032a0dec7b5824b047616642308026a28701848a151538abe42e28a8c6210c91453e399914d8ff2248a8a5c91d116e15c28a4c8b911f544963b683552249451e30f8623166545160eb81ff0fce44d28a1c0650b31) (q (ReplayFast.packedGroup 6 0x43c7be5329867e0c0a98fc4fd0a6a4c7a993d327212613f425b8419258542ae2a3809b0ba2123c47d88ff1172234483681890372041c2ba841d212613f425b801f0046006499b4ae98a26424a548c09b265e151c5488a9326522b92548c5d10c421b0447d88ff123e22e446e90ab15d22a4434587850f494cbe2a3809b0ba22bc431086c111f623fc45c88d1265d4a6e310868b0f0a4a6c3605297857a026c2e8850924fa12dc3ca801f0046006420b84190816424c99b83d1079e1dd43d99296a66f06e40db813301ca4cd60f880bca66707dc09953318f4e247445b88cb265f15c48368107031206e2996c0b5096d4cae20c84b6a6534c94756531187e24c42992c5d126494c9e2e88437089612dc01380af017206540dc81b7022a07fa992c91d124a22dc46e90aaa64703940db53218fc6475298fc19101794c762979092a6371f8c7a187610fa94c6644c874ca62f144c39853158f36165a989c6230f0248ba988c7990fb94c3e3ca86290d014c3645e88e891074c2c3f0888306420b5401284b7017240fa985c50906464c02984c7950d014c1e98282d5017612dc20c840b0ca54c1611182150ca94c0e3c687df252a1f54190850926030b5401284b6a5171e0494591c0a5ff1a248e952fd887a46c297bc62925ed4bee75383490c463c3a97cc75d0ae14bde34a8676a5eb1a2c399529ba53623ea979c91d0f5145268a48570a3eb47d425b52f1868e0f52971c8f9120e1cc241cc58910714b6e3bb878d0fbe1f5428484b7082e106496d44d3a5c6134a977c02706c64bb62b18774a5d71e3481c52e38a12149419f92e29e2b151c8368f150add4ba681c87e121454b96870891ca5c71acc3a544d3867e134a96dc78d25c5134e1a084d305e64b6a971c77507961f62269c341096e007c18184d3057a024c05e927b87ea49ea789cf130f4513363f286b121d213343a852db896e102c29792daa1d31ddc87452db89ce1edc7dd52c58fd2185a93dc7e12589478619091e1225d3cce2a28f329d8311a493d49ab9e6215da1a0c4a1093a170c04d8341135606e40db85b90ace3b041818215009a4b6a760cec1062e038c16a8f9b002e07c409949ab8682127425081970326026c4d583031d820cf47cd525f8c421a2c75c4ec1803a02cc16a49ab842a091c96d43418682026c2e1849d0942123c0cc82c121ae3c140db85b9020e03ec2a1876b0ede1dcc76083d524be018c03287c90d021f7c4bb89ab12fa4b8c8a4910ca5c726748e089929357270c79989aaa4bf009c8a9804d06050d0624e84a124be4b8c04d85c3037206dc2dc80fb1d821fa497280170682048416a92e7816e07fa972d2db026607c4972525f89421274971809b032e064c97282d525b60c5c92f52e5803a085444c8302a5c7170c0cc85b90fc23b02970c6230fed4b7e798910ca5bb085432c52db85aa4b660598026a5af14b430852d5887a1962969c6950ca93cce3c18f32a5a3014427352cf887e139a966c44b2597095432c52c983a602f21a0c5370682139c0288302a58f1a9c32a52c5a1461f62961c2490cb14b06124865aa57f43ac32352bd8492195295dc91d0f454ae61248302a5630c8c3a552ad8d4219ea94cc07902fd4a5e3ed87d90f2a49f25b5c3dd16d54a563c687d8a4e711cc153526d8d663f5292fc2470605491619e8302a47723d48e048a3819a228a8f3c5cb23cd411e0f19046a013092c8044fa981ea3ea28ecc68723b10e36066838c87d70c441f5461989f21862912c78324e5475e372925ea3a300d491d51c980b6491239cc7e50e7145d62e191c8a2cb1dec8e8510983f244228afc02f22c91d0e0638742a2a70c6c8af49038fc6240a7f4c7e91fd13f563748fd490570344415490f819e243a89cc5c5256143062e0926ca1271744912474f83aa1d3a827c79721253ff6342910e9e330c9c89c4f058b8a454a75dc0fd209d36de37090c09b471f7c7fe4d9b8fce45d21d7c123075d36663f091d69b1f1b3c7824d8b8fbe3c62365c31f1d75135636584d505ee26d26c3c6eb0dbe1ba44da8d87015e027495580190969361e37586df0dd226d495584b2936b269c95a809c927b257c94c893d0dbe1b9494b494b8092096249ed2ad127a01ec0408db6927b257c94c89b5127a4a5a4a2c4b3096215642058580927b257c94c8945136a4ab494a84b90f7a01ec03f894b127a13f428485051b3601ec03f8da31b32027c005800100f601fc03687ff0d66225488d8da0927b4ab43de895f252a12e44a29299136a252c49e84b2929701f403d821b217202ec2848505059e0b440128223096a06642dc8d871b1e362c3b5894aa17312cc2588025082e42e41694d999a96366495bc29b05421d2a95ac01700324ace16780bb09614abe3de87b50faa1f6c3b583cf0b714ab64af92ad255e4a8a958c1990b754abe040807f05ee397a956c95f2532251494a84b9255a02bc259808f134e24f2956d295097226d404e8017003212d425880bb059e24f649e92ab8f7a4aa60cc89c18b7226f63b983d8936b1bac4cf49a7815a02bc16780250961251694c895f0ba625124a7c50f064602f24a5c6690d0226524a2c3e1129e4a543de807d010201ec4d389550dce252c84088ff115e234426385ad083a108c4a390f31289269e94a87bd00fa020403d86ef0dd626f484088ff115e) (ReplayFast.packedGroup 6 0xd6c1f683d282e70d045cf81790dd205cc3bb87e51d7d05e60bc84b325d605ca8cad1f7059d361e1f08a6690f7153453044cd90f624741c387a504b61a0c33d4173868205e426687e11746361c1a087e126962c1c1a48d99173a188c3c2817917361a1c9748173232a290a974c785172e12cc81c8797172a153491751e186b60f6a832c74b0cf60a142454ac9a24a3cb2266c179099a4784563c7e9274913361a08ad102f22b242478acb0fc2366456784cd1b0e2b32266c62326c6247446588f91d4e1af456386f51fe50d060bc87e11b0e1f840bc932d06824a5497583f307ea12cc26680bc868341940b98341258b4d9c55952a1869246aa832c3411b322f645e58b8f08464d3a1a0c179068247843f092a10dd217240b992c525d241929cfcf2d234e23a2974c5c90dd24ba2950c1790682478495084b2a6b3151c998c54518314a863f092a10f7a1842950c5cb25d1361e37393588683361c1a0527b8a1212ca6c3c1790dce1f849ac44cd8dd20d0c266434182f20d040b986e90fc24cb493d84b7004a102c6c38717059e4a841fa80bd0a6e3cbe2e88f2e9b0f0d0437487e11b0e1f5293dc3410dd21f8481c8d878ec23afa0b9c6e902f24cb42e8817324f64ba444c43418fc24d2c6cc8179091e12cc25a80bb20724bac012876d0efe1e5c9a693a90f7a1bac6c382cf07b206249d58341273e1a1c9988bb6a73f0f849d6891d0f46297c9cf93af88463c529d6c8cb20da291a9d5c3e114fe4cc453853a982f21f84259850909fa206a9d3c91d116e15da7d1c76d1f454dd60878570a3ef18bc96e51e189fa4dd2832d32d096e419400c80d723ee06943b383d907aa07cc8f053a58b9618429d1c18927430abc1ec539f87c229e285ac349122242d29cec42321c14e6e12d867ca6d309d49b4539987c2294a9cbc3e1148d05ce0b991bea6eb14cc2595359a6b24dd425b53958ec21d8c33b52af8a721d2a0bcc1790dd21bac955c7bd255642e428492aea7270abc837535da6ba23a29b9c42326e54e460ce83f50b721dac3ec48eb91d6246a0bcc1790b861f849b74f798c3e1e047bc538f86921e243fb4f8d9f1a1d429c6c5c3033e12740cc92a90b721dbc3b98ef107aa196419084d108960b3c0db9333003a47329c5c7711de14e263ce83a6a70f18a43ce935ea70b294c9c1c3e1156d4e061a180bca6ff0f845255333812206dc99981b887671f941d9537d84364a4a9bdc32307a53ef61a18fbc8f5b1e6c234859687671e4c35883b30f594de613a8fb2a6ef1e343ea51c7898e471c324417982f24aa62e292a8a3e7105c8f9537589fa14243538746a67f14e43a3531b909e08ca959c7650f7d129e1f08a4282f34c6c959933f256a26d49a185c5217206640db84a709fa06e4227813302f212129b9c8fb11fe2394457927505d6131a9b8c5c526df06643df87650b714db66c7867ca6d7142405e53698f3a4a4a9b3c3e1149d4d962a18570a567008401192b2a67f4ad49ac84b11dca088c10a92c6a6374c6c99f534d956e2abc552934d15614d8e34391d2a6c313f4308535f84ea19f2987c33f261d4d7645e857690e321c43605285a50a0e1a9adc6290d2219529acc4190816436a9abc4fd0a121d329aad1bd0ca5067e2b3819f0b714d4e27e84b0a6a3020c181534fa3b22f429a6c42323b14d2e1f887990fb14d2619f8750a68f108c77953458f3619da9a1c4110a0a12c29a0c77307a90116241804509154cfe2e281990b7227043b28567082e0b043df84b10fd202bc05c8ee5012a06e40db812103fd4c6e2e1817325514c3e12482fca587102c96152a1a5421f62981c5470a8a3052980c35b07de0f4a97dc7970ee945b6755857b0afa102c08e80269f0b12dc27e84e69523173422490b0910723ec4728f2c89a71f7c94a4341977a2f545e38bb1162e151c97d417386823bb42e8809b09a6220c9809307034206e40db81e91f0a07e40b9859915224b6c2478acb159245b45634a91a6062a427c2d13b02660c0c00b8f84a60f008401182d5017612da980c0b701724c0285dc8cb21754c0e9858f8101363bb4247931b26063e0c9a09307261e1a0c94b854707ba4cfc9458b4ea67f2f4c99f8bc4a683026c94b854707ba4a6c5a68b530d1642aa99fd32523a54c0e981933d87ba2d525bfc3dd16fd2a46985931b15214cee011801902654cde2a3809b21574c943d44a9195224cdc9858f8101363bb49878aab0a8e2ad45568ab1264a4bfa548d3370f424c2c7c08eed055e123c5598aab15221e643ee832105aa42ac111906f0d824c243118aeca66f4c0c55b5327954e4b6e1ee8b4491070d042698882a5370f745a5529787ba2d22599c8f520dd134e1a084d3266e4b6c59982af091e4a5c988931b264e2e845cd929b160d4cde96d8b33057a026c2e882af091e4a5c98d9327266e42ac360875326613ebe3cb8faea66f2eec99b88fb123e4a445da5337a0de2ed296dd33725b62e8a99bd3370ef23d0c993533796660af4157848f25b62ef485586c10c422f3a98fc34906d92cce5cf82bd01364cb45998779264e4c7c3078b3d887a424a599cbb90a8e4cdc04d929726224c6c5e19325167a1ea43458ead16652cf67568b3ca63f17440db931f0c254c9e160809b264e4cb600f932ca4b71ddc92d53398ac2009a99bd2db17b14cc62a39330a65f)))) (q (q (ReplayFast.packedGroup 6 0x1b9c35290db28621114219877306c20d8c77284b10b794b86a1b81b90092012c32c49bda8822aaca208ab71fa2510455686a915662a9c2a38aa509224b844de88cd119e232c45c88ad11ae15c49288ab5020e107428b928b098a181c558808303d246c43de81ba937b1244970854720da3a9c2d481890ba62ad49458ab1137a2aa2970c6e70fc21a9497088cd119e232c45c88f511ae494420e90db0c3a1da435e86f50e8e1f54a2cc5132717174c30052e18dce151c83685a90312174c9c594311b3210741a39251156222d43c092e0a79f06249e75457a8624e2c1b083632379515638a85290e8d50fe3cd943ea88351049cc545388d2122aa28c26f0cf951360a793f2a8834e5c7e8944127aa0f84a26944f28a2233483a8785145151461f0854726ce12447598ea70b5206245148a450ba60d243c287a7123a24444de86231499513e1f08a40a89b0f842a393cb278e062415793671482124475988cd119e41d447a928ca89718a432b544988d24d124ded1ef0d2611a43cd867d0b2e086c4de544786920e22a22c79d287d4d6e373935aa8871b9c32d54418d52129aa1fc4690cf950f626382e10d8150ee45688baa8731e14798cf3124a11fce41d87f29df33be43d35437836a06e406b809ca86b151c75954338f320fc41ad87e1269647e438a8d8f0bf6164c3ba5431a3de3bc432a511f8ef218a488f542f849e196a9f3c62f0c5a502a7e8cfd127ce50b62f78f04a7cf1bb421e93e727ae3f4491a919527761dc431783d328161f2c919542b886e1962a14c7810c4648b497f538d894e2a9a58ec7850f022c7287dc6ad21f548d62e886ed0032025c2258f848ae748d42b951ef8ee218bc777517187aa0f5c1b0941c9fa34f5c2e886ed0d523f440cc938d0f960f543b9877106c616f48b88097089647bc0dc538d8dda4e3489c4fd1887a3f422ffcea31c5a17fc7525427a8060f4aa12c01d044a0b1c05e541da83a502aa11c0e51e5d3f4637686a927ce3f44376805f27ce4bf43568ff4a84337b47228d711cca389491e8e6ca83744640b080b71e153f469eb85d10dda3e147e880970eda1f148ca83d2a7cf18b49dd4fd18ba21bb47c2941b012e4f9ca05417382e63f428cad19501660b1ca05541b8ede1dcc2b4865921e7065477846a988821aa2793c5cf024a3c9c42a81b88d5343cc3ef85cf0d5150567c485d52175504e259940f8a0e14249bb50f3a1e60d5409792dd849a0dea879c5cf21e64b729d8c7a3124a2374300851715694b762e7903d25b90ba63d1891d12462acc45487f9154a145c2488737098a0ba450b52dd922a173c80d93b128264b74556940f15ee2b8c57c8ac527e22b6aa07c7730ede150c547940f0d06506ca0a8656a81f1e8c48e8ab5156623e4a0781891de20f6432b82af0d262ac4a0fc6230dee1afa547c7850f062a3a55ccabb0baa2ae2a0dc05f00ca02a405a941aa83b02cc167541b8a82121aa0ac23d282950669fc83d5282f075c0da5415849e3aaaa09c5cf0dda504435686530cb61dc43168ef1034e3e12a08c5cf0b05503e4658ab3154a3acc55553b188824ec2a06d40307a9502ea018027281306547775407a79606549e593f30322056aa02c0af0bf54df61f8879927e60f4c0bb937ca8070d841b18026a80307dc0dd80d502fd3ece1f887991f660f4a9d8c5cf21e64ec29ffc7a727fb1e143c18b08a7f73c2c1eb80ad136a4ede0ff81b6a763173c2bd86ab27324b742e7901b0aae4edc9d893d4a7f306d40dc80d703fd4ec69fb878527614fde5858b0516122c5458993f18a2e4f929f1c1250b9e06e47778f27002e02729d8c3e126ce4ec49f18a46a7cb12449f253b78ede4ea637693ba9f0b3e1427252dd8b9e1de41ad83f10f320f4c9f882cf0c5e088496e93a9276d4fc61f8835b07a60c8c98893f10af54fd612786568d571aac6d153f18aae4fc296cc3230fad2c8e3c18785164545c60cc93d709421f0c3e5917125b23c2a9f9c35b07e21e6499683aaa7e31dcc3b583d307aa077c2fd80bb0a1e46549f7c7b50fad4fb605d85faa76f15743b9876b0b9e0fc49e583d303be086c1d593b702b54fae1e98d8f0ee94b763b9876f26960fc43da92dd07a5406e3bc86e72035436e37390daa7d3102c25853e78ef20d84317877494f7155c48a47ab87c229ea354c6a90f554f962ea90bb1d4d4f8e2488a40a7c3173c9db53df8f3a09d431486950cf14f761f08a76a6f31e749bc538b8ca64e2c32d53db8a8615ea9ecc0b703ca3c2a97ec6ed25f94f5e3bc86ed1d7d4f561f08a48a7a706242d753b38f260d6c1e983d5043606440ca93b2a7a3041c9e7c1e903694f360c493cb86b60fc41ea53c9855e4f1e1ad83f107a54f162a39324a4d71e5493553c3804e0d8493553c1919a231478153bf881612d29dec8c511994dde3ef9376a7771ab43294fb384363eca9dcc1590b414ede0928582a76b1ba487453b387564a4c1da815aa75b1ba43f08ebea65b086c1e9516d8b9a45b27d1cfa31ddd45b604b844909cd3bbe1ec8eef07a90d061a0932d02e64eb425a8025003245b29d8c7a7123a0f844658a49148e3a9c522516d8b9e45b29d6c1730ef61ba42e6901aa7570f8452653a986b645929d2c77107a54da677b87a6a69f107456452eb8c5e08f432a52e98f361dd28fbc3b126d10d06860817282f3) (ReplayFast.packedGroup 6 0x5256a4a8ab4a9370f84555549986aa4e9a785c1b527f202dc0eb8f0aa92f188435f516fa2de3bba250c4a1280552561f08a50a92723948c95491825618cca0550b9a1722e5aa47c5d1025e43e2a46c3b91d993c5e5d68b131e2e27b26c5c7df1b16143c94a5483832217447d594830179522e0ba81770369522621d93e0a90f1744a428eef07b20f5400b801d00420c8411083f5017a156499954858be612742dd53bda77a1632a41c09109bd52063108f2d11c223cc35f8ba10dee2e72a37c5f708ca1662a36c5070bf5518e28491f3096d3eae2908faaa8c341b4a2fd1dd0d7951760128568a8771a0c6d1543187e6362c1919088a7cf15d49868f2ca7af517c8aa53c18d62368a8c2c5cf033246129dbc49109854e9e9bf8aaea7270eec3d8538ba72e2aaa96ac199283147be248842324a23c548bbc8bb031223d49c983d89bfb29041f08aa48d5f37f435783b90f6142e658389e1172a42ce2a690b29fa33bbc1ec80211fa142ce2ea93c11f110a463a88291090d4256209846c9fa300942b482209bfb0d543bb87df0de61efc6fe81a9220d3c4e2119251261a192a72ac423273d37f61aa8ef107723b9a4dac1b5036e269e02381328d531e1c2b9c5452351090e2b994610d52090c55346a3a1ca41740db45738ae6090ca308aac8487090c0cc91ef06aa3bc496a86a2934b17142dd90b9136a269c05c93b68d47090c356819925020fd42e290fd06aa50c41ec832104363bbc012801d1de247bc32a89bd0be61f443e980bd0cf201dc23682a722d6122a2b9d45d0d460d5412181991de20dec09181070ae617143bc93cb21fa26944e58a53145229143ef878b0276151488687bf116a26f44608d858ba616324d2c24303321a8c1aa943125023bc4773837b113a048c12b8573212a26924dec5c503324aac2dd49a58b8a066487e93cb162e2e4c4f88bdb1762145c09d8de11bfa0bac8728d848d47090c0cc83551de247bc96a45738f423f44121819906aa3bc41bd810723de3bbc00e8573286242cc2e28199279643f49ff891d116e44342b88b85175e150c28b938b217915ce1aa837b020e1bb4a3186590d0610749d387a884871aa44d28b9f134a2ee48bb8243134a1a8c9eb87df17b1090e4d289990a8e269435193d70fbe26f41aa86ed246a1de4a3193e70d0615cc77882430312502c83c947b1759269635193d70fbe26f43548e5528763c4c4d2946ea8771aa472a8b989e27395435193d70fbe26f43548f12a5ab1bb496a4f13a7ae1f7c91a8f131745467e24791c09e2725dca31868327ce1bb496a835527ce1de477882430312502ca3d8b950f063c4c7c44e558d464f5c3ef89bd1caa260ca31868306aa48d49f393d70fbe1bb43bc8bbd049a15cc2a18545233d45de4c386a327ae1f7c4de94630d0648d49f385470dda2f1c126857386aa0dec32c81070ae541e63c190789e73107479c4e558d464f5c3ef89bd0d5a151c9eb87df0ba2406c91a9463003a007c030806300ca0834a0e90890f9219ec4ce89a11326259434486f7285238141c08e548d4750ec7e891770d46368aa1dd17725bb406c1aa943103524b72a18c6e70d4a50c28bbd17728b94ad637a85d326ed45de8bb86a9173245dc5d9943b22ee0d541268ee706f60eb4946c107231e2c328bbd43b0d5245dc5cf928d06aa0934773837b075a041c8c78b12a2ef50ec3549177172e4a361aa8257049a3b9c1bd83ad020e1de44c18b0b27ce3ab448e88b70ae244342a1919fa5f62e928bbd46d28761aa48bb8b8306aa095c3548491049a3b9c1d68977160e4f9c756928b123a2e744548695233e23f28bbd46d28760d548bb928d049a3b9c1bd83ad020e463c515528d8a8e0d54248824d06f6041c2b888bb116a22f445688c9124a23f4a1a87a9083a062434192b4a2ef50ec2a38355251a0934773837b075a041c2b888bd22ee2c12946d43b0a8e51b41aa84910a2e09341bd81070ae222ec45e88ad11ea249426287a705c64a32a36cbbb0d522e84a1d8355049a3b9c1bd83ad020e3df43c28b14a87750ec1aa9095178d50eea1d946d177950eea1d946d17b148269048600a8ff1e543eb547d81721502a1dd43b06aa1aa484a8ba2a8f3440c4e7543ba8f251b45c9835504ae12444d093e70d5a09341bd8657020e10748c4943b11f951ee2b092faa8f351b45ed5477a77a3a9aa3ac56108c2106aa39c355220551c6083837aa8df1ab4a3150bba17616a2a36c355212951ae28384b2a12b0ee484a5469849a195aa33c5610ee9519627e84b2a8c70d543769431032a095c9f386530caa10dc76142578256095c1bd546186ca5172a2fc8cd11724942a2ec6ab1fa1515ea1b9441809606e29e8c54d0baa3c0a9d9c5170e694ec613e867ca5c3111432b52b5a3de195a8cac7df06b60fc49f993c72696362c9d98d8f0b264bea7e8d3d1156e1aa44de81991fa251049e891ef0b8a517487e93cb151e2a9c8ca85d3156a2a9428b93b10c021a0c55488d70a8a22dc2b8856f020e1074a1b81b90092195a8cac19923de17142dc89c10b76150c2b290b925564ad405a92e128ae465408386830ae710742b9545d955a4f469e89398a88306642e29440a8b7141c25853d1937a06642e28fd10d5243f480d93d5094e0f845208a51148a145c3c187a720ea247446c88b70c0e4f448865441a3de)) (q (ReplayFast.packedGroup 6 0x4f0c013876f04de08ec1124d9786aa1df48b783d90ede086c33e42eb85d64e326c8c22d0c4246726c1d2bf120e238c47c9193134b0b7ca4b48839106525a175d25f0d461e5c85a82ea923f247c3d442eb85d6290c5838b9f285a1e5c3c29089055e4a040c4877d12f225d45cb8ead123a23e46a5906f09222e0c9d68ba1134a1a2c11782290aa62b226a5c8cb11f216aca4b84cd8ba61bd43ee42eb85d6290a24ac0d30e5a0c3443442eb960e2e7c3c28621285a0d541f28b970efa1e5c24a85430eba45bc0c483cf05d6269475c93ad0d0e2e0c5ce84911b321c3c23485d3099a232c2d644958f0a12541e792a105d70d5411382df05d60b94773837b076e3aec0d381a313c2360c6cb8d9102d20a6c6a552a192ee18841f983f5134a3ae43418687173a11a46cc870f268a17dc3198635017a502c29e8044892b25d44bc87850c420d543be83d91dde0abc1008ead123a23e448886c106a2124424a8b83275a2e844d2868b045e10ac564525fa27a2e8a85ac3f11e730eb49964e558f0a42d26ffc2af0dea1afa40dc3e114dd1a8e35190611caa5094a5c86a31bfe52dc40d93670c420f845228a290f0615141a48911123a4ffa40dc95d15662a3c5548aab251e123c2488aa50ba21ba479c818910353ce62ea94151e724f5a40dc7e1277a1d9ca0486e90ba20f641ea8eef07ea005c999912f0e2a149440d4dff9bfe49761f88799280e0ec49964dffa4ba0f845228a4f14a21e0c3458dff06d6249a92eca1712b62acc55a8a8f15522aac34585450baa4a3c49387a30926125416f822f04520b9448e89231236232c47c87f9118216aca4b87370b1a1bec28c925c9cab06649e5942529721a8c89e824324be529c72a83e1148a293c5148a410f06151431092a09cab25745598aa9269a2a942a2887f0e1e366472a83f507e617cc34194bd817a52ee1a1853d0e95497e0cc93cb24be0f845228a4f145229443c185450c420d24345922ea4bf06649e58ab3156a2a3c55486210d1615143d18e55123a2a94488834724bd52e6351913d270952de3f083f10f324f2c9a587d7032252c638a85faa94f1f849de876724bd5096351938ca4bf06642e2948528123bc41ec83d51dde086c1fa801704464ccca1249278f46247e75b91928d471a8c48f83550efa249c92f87e1277a52c45e1525f86aa247c493925f17862e9c5e287830a8a528e34593f78f4624749f8c8e3116e464ca518570a4bf247c85cd13d178d249e5cc891f8d460d543be913d123e1f849de892727e20ebc091837b044e3bc40c4835521724ffc92f891d0f0a238c45b8dff239615bc2118b8720f22e129f8d40706aa42e49fb818924be4fc483c8b8523de2eb29f8cba5170e15147569231884648c2493c6a306aa440c89e9407124d4ef63748ebe924f2e8c5ca8b9713c22c1c2a685d51d5a3c0c460891a923f0d5488186a3123e44f4a0393bd124e4fc29fbc3550efa3f44778877f294d249e1aa93f70f0a249c0c48ef1294f0dec0838dfea7e32e545cb8ba117064fc45cf53bd86aa2e8c85ccbbd17b226f68f78b92923f0d54881891f0ba21a8c1aa913d280e26f40c490b924be249e3c293ff124e37fa85cc18921722c5a92fcb0b20f22c22493c107123a0dec471822724be41e45d68927175d497e5dc8927177542e65de89f117621754802c5471e2f1e2c9de49bda80e529c89e83550efa3f4494094190efe1f440838dff137a2c5a6ffc7a7123a22dc88685710a8e2e924decbbd13e22ec42ea8dfe923f0d54881891e934b2e8492f8b9e923f1a8ca03891f134a4a0248fd4070d46247c4d2c1892171247e1f983e5280e1a8c2e884b906aa1df489e8fd11de20f647779419055e086c1008107174627845cf89bd160e26943ae891f043d2696310877f1d5a269448e806700ae23e4488906f21020d44153868315923ae401e8401085526f61a280d901c606da4d2cead124a20c40b7891f82762e52351c19906aa3bc47738eef003a005c1ec821b25020fcc1fa85c50efa247c3f087bf0dd226f42f986a30fa644bc95b83430d660a9a48fd13d06aa0664778837b02460f6494085c50efa090c48f86f3200a269248fd4810a8606649e583551de20dec0838eef003a0f6410d82af25020fd42e29485225e02440db80e501ba038c1538683123e2c1c9f38b12923f0d540cc8ef106f6048c1ec821b054e17140db81e9020e247c5cf8571117e20cc78b491f8d060d540cc83d9055e17149f3819906aa0f64157891ea903066494083550efa45bc3e890bca7cf4f9c2b8841d1176137c47a848f20dd247e34185c5123e41bc24784df083a1a84a40491f91f6247c7568ba2a77b04ec9de54878f160d243af53bda77a16aa845d08b098512862e781990ab2521c2de8a9109413e7e7cf88e0a96b1e2c2b951c789225182171c2e3238d4cb61ad932d2525502601094089b171f7c94a8d8b0bf552ce1f08aaca9632ecc8f78b88a95f025c92c54ad86aa41869ea8aac9fbb04ec83048379fba06fc068883691e30d243c588f0a95706240da48f78d3a23daa54c42324a1529e88c815d00420d8c77754a586921e2c7878ea6a017013480553dda7ba2b82978c18925e1528e08394a1844e0deaa4fc7911fc5287e9bf8a1ea57f188439982db05ca4afca4b4f0b9e160f648b78107055e150ca4ed149292d) (q (ReplayFast.packedGroup 6 0x1a2c6c142e987c250b409b949b0a8e1e5c55982e927964f1c0c482af1a9624749b187a915621a2c43f8ab485d304dc559895d285a526c2a38797227a090c546878505d22ad43f0887f11061ba43eb87d915621c5438b85f926c602f4048932485d3188434587a3124e247416f891125e2352a0b9c3e105d61a8ca1681370df20fc4a4d854707e60fd489e824305d22ad40b9888395664d34552870f08d21a648f78771268905ce3f083f1151a1e14559895d07ea17443748883273e1e8c20e932502e614bc35980911dbd220e34186870a322ac2174ca8d0f0a2acc4ae949b0a8e1a2c1748d83273e249c7d586f50dee107416f82e5156211a435084870cf60a1410d8e588ebb124447e475380f2122237cd13d0d460bac09b86f92732289a37cd13d0d460bac09b93828a331f843878d990e9240643a34137a85a29e409b86f90eba1d4c53a8a8710fe2a0434385188ea750b453c813721124a0437c875d055e06243be87970ea6151c28c8d4b0d0e24747568f39147221fc51a475394ee1f8443f93ad0fae29cc3a98a568ebb50b43458519148d1be653c81370df24a040c890890efa50b43ae8f3117ae50cc9f9475d8df2422410d82af06aa50243be942d0f2e1d748f785190d061a1c8fa887f1e1646723aecbbb0fc221fc9d687d7176e2e1c3a9c6f50d0e108c44146f98d161464a1686f91771146694081892112151c28c8227042a0b3c191906b0ba6455446688e520ea1d4c32346f98d164a040c490891b061bd437b906b0ba61be42a391550a32233411394928df350b410d8bb708d24ab209bc77d285a0fc409b894d0df229d451b8a871d5a4eb448e8a5b116e52a237cd42d07e225341f283550efa1e5c3ae86830d0e26048f786f914ba28ac52c87850e1e366483a92a10ba623340c491548df30fc41f983f50efa1e5c9d6895314722a0c3c28ead08d23eac83a891d1b2e233445b818920da4554928848f0ba6107437c49818d0e1a0ca168a3114ee29cc3c28ead275a1c3c234891d1236295c33d88b710f2108c12d9284929b0fc41f983f507ca0d54a16868b0eba29d451b894d0a8e1e14756851920ea24741138ef1119a238c8708f131ffa062483685ab083a296c540848f0ba63eac4c0475d8eba151c28c8227123d251e47392388ebb0d9451889470f0a3ab4493891b1592089c43c8421085214643ae854b070e45a41019020826f0fc4a1681371d763cc63be8bb917ae2c4c9d68785171e108c7984ebb826e0fc41aa877d285a3aec83b854723de146411389270f0a2c549d68b04a0ef2c2c5dd8785275a1e8c5c3939d12393aee09b83f106aa50243be942d0f2e1a0c3438ebb23de471c8fa92a1031246749d68d99160a174c3c2907722a946764ce919ca5430d543be916f07b21dbc10d8678a3eb2f4c9d68b8ca38f0d54a168ebb23de151ca0486f51e52471c5c8870f1719471e1f883f506aa1df49d6899d17a64dcc88181589e530d5477883d906f60abc083949c9d770fcc1fa898317762edc3878d990bee52f209bc3f107e60fd4a1681370d160fc41f983f506aa50b45dc8b131332151c3c285190f4641d41138ef1123a2334789818911c643842d5906d171e3ff420e85d3091e3eac5e8898188d21be6a4187210a2104de34583e506aa360c37a86f7026e151c8f7939f083a14641138ef1124e464c0c4878511c225945888b05119211a47d585ab20da174c2478511290514661aa837b020e452c3d441378d160d546c186fb0df226144c08b0b0f0a1e8c493891d1246246c113822f04520b9445b90e10ff221e4773837b0e6e0edc21081070a3227942b881371e5129e61aa877d285a1e5c89e8ebb250242240c492a1151229e431091f515161f849d687d7238e297a8fac797055e062453c85471512352c483821b0efa4afc9b6906b0fae174c2fb87b50f6e45548fa88cd11ca3cb48c9841d0846089c52f837b034e13929b6ca890c4229e415781890efa1bd4a31832328c2220c39882cf09221074289821514be0dec2e881a709bd4afe3418685150a11a49b6867aa5433aec89e877d25424afc5ec533391a245fa95fd42d05c5471e37a91c6a5432f64844821b06aa50243cb93330d061a145ea92a11e1711a49b64ebb86aa1df4a16913d1d762a2453c8f0b15164eb4803d1ef14bd3c2e89e8ebb06aa51e475d913d151250b453c854727ae18844ab83f307ea0d543be879702c647bc9cf8a5f083a17447d59007257e2a1437b8f0b0312518424784dd29061ed4a12c5f70fa94afe35092bea00f0d541fa83f31f5617441f8940902b21df4a1687970dea1f4ca318f0b2906137c23281a7012e16841bd8561200d4f5e1aa86830d0a2a14a3c92bf8f2e11a46cb8957285a29e454483f107ea0d54a04877d02c647bc0ac8a5f26e619dc95f863529214dce23483f3285a1e5c3e994630e421684a41876f0ac210fc33e826f004d3aee89e8bd91d7650b43be879705c64cce6c1835528121bd437b92a197aa1a8495052bf86ee0dec13e82970cf53aeea16877d1d760b8e3108bbd17b64eb45c9849108464dcc36082df05c53aee341835528121e5c3428ebb254326845ea919d88d219dc31a8633004e42d6095824b06f53aee310877d0f2e0d54a1694630dea0fcca048bbd13422f5423487211b2e06241e7946109222e4ca41843f085e) (ReplayFast.packedGroup 6 0x21dc0d689a914ce2a245458a850a8e1a149f349a9942a2f6a10cc1370efa090ca048fd1128a26a44d081370fc61df4a0482431fa225144e483f3136242d43ba819103124eb42508419281608641bd81070346048c43b85d30bd24cac2918a33083a28745338a3b14de3f744e74a3398222d045099005184d106620784190a4528763ba8635142b2f644d68bd493531df43ba81371352007400f805f00ca18ec296921885d7090c1758aaa93934fac3eb49b1875e501a175c24313060baa4d6c6850dee360a175c24305d62ef44d4c191026e50c488384a10fc6172c4b4c1a30c3525160c887e30ed615a400f840f082e148c29ac3f325b20f4a291c7e30b96128426f81a5012221dc2f480bc894314d429180bc85d71df47e882df8f1a2ef2121c1370fc6172c0cc85e107aa3bbc9c8913926de0fcc00e92ab1e0e521405e421f8b9e15f209bc21f05d604dc121821f293104de121821f26fe087c1218aaf2812128409b85cf05be087c121812f06f63bc40c486a3128a41e44d48a32928b04bc1bd85cf135a28ca351c12f2485128610f824326fe04dc2ac9481043e090c55742df8d46087e10f94ad12d1087e10f936712d2087c1aa8ab2843f087c4b4813706c60d843b687730b9e485c2be857b025a10c4013421f843e26c4310896906b60d5416f938b07c2285216fc137043e26c44b4835b06aa0b7c4e48a1c85bf04dc10f89b112d20d6c1aa8a6b2935087e4b48355026e1dcc0cc90bd0be617142de8945024a0d6c16f85f513621db43b3834707c2291449f8a291396128409d93fb07ca087a16fc96906b60d544d88a8f12d20d5409b8773033242f42f985c50b7a2514092848f0bea26c41b087710eda1d9c121895d09424fec9a187d30f961efc3798fa315621a1c9b18927123a23e483782df142d16b635e91dd0b5926c689e9399136125162e78581037213444a249b192d20d544d84a718f361dd452cc6331dfd25ae31a945092d325ac4b493d4937706641ea49b988d218cc33e49b3883a4f6a4b5c96b12d204dc83085cf025e431c2c1841d23b2440c097837b044e0ddc2e789692812501c5918a33052e45144d949b7886a16024d9c9b7137125ae4b4913d15d625a489e8137025e0dec2e789bb281228ca4b4c96b26ce25a24b5c13714e23c7c2ab877b12d225ac4d994090f2e29648b7818903220f840ac8a2907c21e143d3891d119629cc2d68491202e2902539c7970aae174c2cd4a7192d225ac4d98a710c420f847d98a1494e325a44b589b3143718841f09407142b29142a68e55145125a64b48ab3142a04dc4b589b312d229642ab877b28121e5c97d916f0312286c2e98a8d1d5a247446585ad0922405c5524a1b9e3e06440ac8ed6942b49744b589b312d229ac09b49c98b9e286c50a85d50a9a3ab483c891b124a062446088dd1e06180c79289c894d72a343bd8a8f155217542a6928f09222a949d68ab50d161e8c48d948911823c0c4e84947928e191a52dc5451ca9296610691650aae3c7c2e7877b0f3e4f1c52d8223025a15ec207940a92d704dc4b4896b271526ce89e8969270926c689e8ab6935f0fc43cc932c92d706641ea877b0ab243043e8916e92d304dc097837706f63bc40c48a5912d6173ca0483ad218e26bc83c8969146526be3c287a7123a232c7c4897d146525ae52c812f06ee0eb4097837b1de206641bb85cf281208ec125829712d61e144d789b1146526be09787a7123a238c1bd8ef10332089c2e7892722a21a1c345841d0b023aac4d99211135d25ae4b58a3294b7173c863940694b304bc1bd913d0b9e50244d08a33849608ec50f8eab0862160250fc23b0496009a4e6c79d04ea18cc231867c92933bc40d183768df3440c4e641738ac2448209bc13702e60bae1218bbe82e71be409b82431736296450f824313020d545198ead123a22dc465817314e2151c175857114d6041c3cb837706f63bc40c491550ba62a042e9894914e505ce1aa8199285a3bc40b98a6a94b31be41218137173629641f08aae94b3090c4c08355161e1e1452c8bb520ea233452d8ef103123e248aa8ba90ba61e5c53c8a81a112421c3ee4a7986aa2c3c3c2854720ea233452d8ef1031245542e98f89175226343d3891d116e15c4083837714e70edc1aa94090efa3dc411d824b2816158452ec4130b41296e1aa837b020e3df252cc355033250b47788ba906f6041c96f498187e21e6479c46f9826e1a8e121913d179d0bae1aa910d1f12041c0c48ef106f505ce1bd8107221904de09b906106aa502417581730d4604dc4c086f8946b13ac40c451b902a146a37cd089055e4a040c88189285a0d54a04877d0f2e2f0c5d986f90a8e4fcc6a59433123a4a445e2498187e21be6a1687971786261c5d98b0d0c421e1437c82271d721a0c343868b17822f1438784690476092c33b8633004d1be61aa928d06f505ce85c81378d4650b417581370df205cc4c08a34946f525c398873301a6218a51ac797146a1e5c5278a4705d2151ca2693cb278e272c0c482af265e352c3c0891d149a1ea443f868b14a128d650e8a230a8e28d450a93cb278e06241578d4b123a4d8c3d48a210d1621fc5124a358c421e14756891d12220d1c1ea83d303120abc6a5498187e2253650b82e9949e291c51486210a8e39520b9c2eb0df21a8c0b982e89107))))) (q (q (q (ReplayFast.packedGroup 6 0x1f8c3df90f90de50ba62a38545182d0b7e00e82ce84330b7c1aa92c50832188416f835b06aa1d9c1a38219026e1abc3f493bd0f221fac1f082e88fd72aac5468aa50a8e1e148d547918ee626f409b46f9827637b2357c41905be0d6c1aa83470ee6086409b89bd129a526c2a383e10c422ad4546868b0f0a48ba20cc79105bf0b7c10c84190df24b1420c85e5048625342f289c3048604dc3f591ef026e1fa41f08aa512ba1aba3f5caab1616148c6c845e5938604dc3f494090b964fcc3cc820d26960b8c2f289b08df3086416f841927191abe9de86e90ec20b8c357463b914605ba24dcd9910fe1a6c24d83f320e5126e6cc870f093621fa20cc1370fd21df49de89810486172c20c863b177226645c78b1308461e1492888bd124a1e8c3438bd11b3221fc51991030ba617a41f98bad13da4274461463b826e1df44c089c3048618ec09b87e90efa4ef44c0940923de25c458287850f4e3df448e8107116e0ddc1bd9251052a287c14b841d0a72121c4df84128c771c9c83b852393061a0c3438523176d10663f4877d277a270c5cb8b9f12ee2e0c5838785083224743d186830d0e2e74291cd990e1e21fc29c849b8bd21d2c1f993808833124446588f920de0abc51983d9172a06248c042df8832525410c82430832126c962868b138604dc2918a17148e24fc17491ef14660b7c6fe4523826e1f8c2e58d8307c21bd455589a912ba47bc3ca91d51bfa1f5c2f483f3213a3e4224dc68b154e2e7c521822d123d106610c81370b961df4121841908531bcc7f04421943e0dd220cc4211302270c20c9409026e2ee45eb8b131332151c345878520ea1e8c466891d116e15c4083837b1de206248bf849a884318844c089c308320d94a0481370a461be48f18a7712a625444aa8a390a8e3ab448e88b7122249442b8834f06a210a421081070fd628cc1bd881f14da3bc408981890c76126a37cc6f91462151ca518783146628ba37cc7852946151c2a28a331749148e4c08419026e148c09b91e308322eec2a393f713022c545dd899d13861df4a0481370d0e2f4c3ca8a3322063f445d7849b13de062431dc5d31e2d148e44186f51256136c9fe94a289b7151c2a28ba488332e7c3be8981083226044e181370fc618843be940914c629944a18a2d0d161e1475686f91d722b2448e891b124a089c20e88f9118220c41bd810709b6179c49587970c761bd4a3194970a464e8226dca2d1286270c3f1877d0b9621ec530813b0b1a05b42e981e90936136c0db4419826e2e844d688830dea24ac20c87951739106609b87e328123f444a289c907e61dd44e1868b11061bd43ea85e9265625dc20c852312ae107458e8ac88433086450e8a2489b7172c3df84db10ed28961aa9384943b04dc3b69136937b178485e479186aa4e3210cc219143a1e445ec8219143a1e444de8a249467172c3f185e7138618ec8f449bd826e288c4de8bbc944b086450e8791174510563f18414944717747824791826e172c92d87e70f223c443794a1d943a0862510ca8b045a2be2496c1f91259287609b87e30bce40ac9a58a1d17b204dc2f387e320564d2c50e8ba3270a50b409b87e30bce40ac9a58a1d138618ec49586f5177a151c7948a2110ee26842504a2183f207ec0d1892d06ed28762e58d9b221218540fd892c943306449ec48c38a8a1e2c09d8f170b1a062446181b5116e46ba3c7c78f0fce3cd224ec13703323bbc783801d017a12742ef9138938f3d1c7fe49c387ea06441ea449b8fc618ec2508877034642741bd8a1f085e126c29149b1a0e6186a357c53305d617a405e80911db10b8e1f987170fad0b7e09b87e30b96501c9e383f126fa47e419184a10c35086610c8243026e1f8c2e586af0ec21e343df86f305be26c439382430f1a1d845ec82e3174526fe09b87e30b960ddc1bd8ef1051e06443a587cd214126c6533900715111abe10c89b117b21abc10c89b1137a2e8a4d8c1370b96496c7f186f28d5f08641218bbd04861ddc8ca86af07c229d45188a6314d2295c31083490f1624ee2a291aa9213427430d46af84861abc55542eb8fc6172c85087d484330864175878d273118ee1f983d306461f6a175c21905d64e641f0893f026e172c9da8777232a50241218fd1128a1dd430e81910fc627241f983e110f629441df841912ae18ec5278201121121ee2a3887a921328a45268a4511e21a1437b88fb121228da175c21904864e5a10cc2eb043224ec3b0878d0f2a4eb457b8a2715ea26b457c493b85d6086455b8243026e1f8ca0485cb0eee4ed47e88189032225144e4877507e618744d88a23143224ec51285470832255c51086850dee4e7c4df9460936304dc3f187772812090c7e8894513920fcc3ba85cb276a25744d88ab4937f107424785229363064409b8777048610644ab89a9956626b45584957826e064425086352816025c4ab85e9213a4cac92c804f0a45255e3f187d510ee1c8484e42198efa4eb410c878d0f2a28544d489c312ae271c4d689be935326c40c881890f2a1e3409b87e30efa4eb44d48a6715122a2c54286210d0a1bdc9cf9461083a123c29183f307a60abc19194970fb64ccc47f4a158a8e15345fd49a98f2a1e343be93ad135126c63ca878d026e1f8c3be93ad0b963bc41ea8eef07b20dec1f983f50fa2007415781070942) (ReplayFast.packedGroup 6 0x45be3c687d506524a528a2d23f25fd44de0d88302a2431e5439187d6a2233664387887f0d2240643a451098a3221fa883c65325d646f287cc5eb0c2d43d60728f72a13f1c5484f50cd863a457285cc35f06ba1e749068629139a46f49fa8a56a16b373c6b881671bd920e673d8ded1ae2384c6e788391d15421e0aa9228a0ef0e9413e83aa94e7295c5395071828e0e9a389c33b0e261d2a6b2d403004e04540ca85631ac9408606a809c887318b421c8652928717144a14d5782d605946ab50078c5e08f4136835d044940163b8876907493f7613682249287250c2de905103be02f27e8c79d0cf928ce2268a329f6718bc12086549f4703ec0dc4f63a60a0b5279cc0ad25cd3cd60e981a09e6306ec0db80f722753ca602781329e4f0d7c0d04f2583ae06ca78bc62f1d753c46013819528193c2e2b0841a9acb05240824d5b8f3e519a6acc30106060ce416a4d4f9ab635946ac8d4e9e0f04948714eff8872156c2c04ed98f364bb275dc6e7258d38d609080529b4f07941ea4d9f832a046c0dc4d939b26395c6d382e11c69364e6c982d905ce367a6c9cd9305ba38c26fec12303fd216e0cb885a9bb30c5c1684dd1862e0c7436b4dc9862e0b326e0c1db02b51d0e01b87429b3708541694d9786aa0dda6c8c1db01fa05626c1c1dd034135ee2058026896b12d4316840b0cb1354e6b38dc91aa605a46e04d679ace35740b58dd89acf05940b38d669a9714342d04c13882e12ba421c3a7074620f60f0815a8f231dcc3b8879087d703bc421883d07d52c8e31586e71b6e1b6c10a8a6c95ef17142b3819715ee516c2de4af78b8a250c2dc84b1032e3b92579ca1526622ffa575c1930b712a463b6920d28052a1e0d8837a935326a46e84a8382ee0412540c79d14ae1dd253cc3190cf129de1d38a7582021dd2539c79f25d929b636d870d059929ae32a87710c5a18bc1bd8a698236009a532c35706b2009a519c4391465295e1ae8a5694c7012c7b14a618abe250a52bc35f004d28e66af85891af528de7308e99078e386a519c12f146125464a893f8946347141bd8357004d28be2b792510a8a304a516c12f06f928960c7811503e206ca50ec79f0ac60d7c3ba4a1b8b9e3aac013811d0af927262e590cc9383026c8d149bf82460df24d8c1f90c2526a66fa81671af126060ab90d292d3172c92d40f981f203ec3ba4957815e02e40ff495586be0e8a4a9c1f7266925460ec81b4929b174438149499afe24a46dc49438b8a16da451d09d017a023c8f3485b8ace16e239cc62b0dca0b1436b8739033217144e087d307ad1ce639c86e5058a026c12483008e83023c17f4739858a18ac37286db0dae142496184ae89af25241ba4429a17a44e420cc5650961090e87b88a28433086412184d7026e172c3b9857b0afa04943d0841906b60ef41b0812d08760d8c1df84311dca12c474284290e4e14e48648e87034606b442d84eb1c2636cc6f69133018e12f441f88b30a3910a63bd85cb085117962ce90270b2d148e58989ed02762eb226bc1370432090c4a187410bca1e8420c877b0fd24ef42e5904f0e720ef44e184d7128a04dc2e5904f26ce04dc50d8522928708643a0824308321dec09b87e9277a1e842e5904f1386179439c83bd128625163598e8c92871a1c4a14739826e07e439c49439562257424d49098d0e1a2c579474184321dec09b85cb0852086409b87411147172c21d852d0ffa160c2ad87e30b96186c30881ad1dc2137a441c26d2409207e15786f5292d0b7e15782de8fe706642de44d7826e15640cc8eef004a135a3a0c137033243041ea8eef07b23c1c50c85df003a44ba39cc1370b9604949f1858303764464a00885489af172c86090f50b790b7e24786c08487106410c877b026e172c3f187bf05be090c26b87730eda0d842be82e30fae0b3c39d896907ad135e09b85cb0ef61f8c3df82430e72413ca0483d507a61794a0d821b09ae1dac2be857b024a068c1de861b0e8211f4a1044d787a604dc3f185cb05c61f643eb82cf0bd21cec00e890884871dec09b87e3277a172c3df904f07e20fd444182430ee61db41b183cb079a15ec4de84d702c23c9c2f487d30966250a121c1370b961dec121857d103e0fd41f981370fc6172c777916f003a1f44295861084871fcc09b85cb209e0fc41fa940902c2090c3bd88830fc64ef43df876b0ab615e426b84b50fa6228c1e7894303f205fca0091110375250e1de8ded1d1e3a1472d86bb167e309409d8a10914704dc2e58eef002e50da441c7e30f1a3c4243dc1f90c351fce09b85cb209e0fc41fa940902c2090c3bd87e3277a15ec2c1876b0ab6049425a8f11077a37b47428e77010210043f9881f834643223f9c059077e3bc47778e131c76080489980f1007a1fca26bc7e30c221cec3ea42df826e172c10c877b0fc61efc379887b05be1dcc2be857b152210d426b896922e10b7e09b87e30b96270c1e982df058e0c8c3eb876b0af62a4421a941c85bf0b7c40f487b826e172c10c877b0fc61efc379887b0ee61ff243dc3f507e604dc2e5881f003a3bbc43d81a321f121ee3f18f90903f1f8c2e584a10fd7184430d85e921391e4620d94028a5714ac83846af8c421af220cc219083204dc1aa812f06f60ddc125829504760a5c9388eab00ca14e42454419843204bc09b877b0b96)) (q (ReplayFast.packedGroup 6 0x53462e58fe0a70f11a49c354cf8fc214bc3748746a8bf1244a2f85a8a99b1bc475f54cb8eda1dc433b54c98a9a4e3a8d6c4f32359531e144867ca5131db494453f78f2a18c49fb54c58dda194aa61c245137d43a637590e8a983153424888f111f61af2965c6ef089a4b2aa5fc24505f952f62f78ff2a973108c79654b79406145c4fa54ada95a2b4275bceb71ff94d7e3b1876108d24d7a7ddc7b30f723eea577c90915da1a2457754ad88462b126a5cd4b0fa952a606680cb1a113eb67d6867884cb080c13254a78a0e143c36a54a38dea4242a4ec0d3065d3f56359833f1fa9526e1b58fea9e8f3d1c32254998406524e1848262a923134422754858e4619e2a41d09f125552060bf82a1030150ce2fb90389dbf1ecc3dc87471f1a50cc3b087651dbe02f42868596a8f302e43d987b90a023b7a504c6891411519e2fc859aa8c730246088685181951860fc8902866b21bc19a545386761c5c3a454518d121a2c602544d980e1a1c60544658ec21d9423285970a02122aa19c7610eca0184032859ca8630cec13882aaa84343343a3541d8a7a1d4206ac0db01aa122aa0dc1fd0c3516b624885aca8171b9431886d69cdf39246f883831cdd4a3637b928d238150260478302a80f0cb48ce50438ef6410aa00d0e125753ebe31884690e323eba9fdc2c107b14fde38c8676a7eb1ef42bd53f38d420aa29f3c24927c71bbc32a51118b9a111c2bd4a7394e6009a348c7e10e1e1a4437391110e8d433628790cca7b3129489c53d78f2e17e43ec53d5854a0a9c03c83bc9b4f077c6d353bd8f2a1c6433c53b58616244a942c025003a005ca134efb8f06175477d50218b9e4a12448c40109322244216403f807e40829d0c04921c93e7e2a38621084619142488f9ea73f465c2e3804f0af53c3677985451e194e5e2a6918aa71721b419753818dda196a81ac3ad20694dfe37093baa6fb1e6c4b589b9004d487e0188401097e487c9b9c0c100d94dbe392850f0fb14db63539286a6cf17342c153618c22039430a491789f2080c1ff8916a29b453439b535790a6204a9a6cd7102d237b29a0c22105994cd60e0816900d14cce2e38614a6630884780532d880613cc22c4dbb89fa4fa26abc1e302bd35366dd8d571a99362603f807d1b114cae10282d910c54c2e5f0813b16314c1603f830705b23cea978c79107a54bb69fc8dc183aa06d207ec0fd1b8101060208132a5cf03740ff52e38a0a104423652df8816516a96cc4fb09e2180283dc6e120f54b4e31492d28e0b13ec382524d80b2016c1c551c9a392493296bc7b505f9419e2529066a5ab16fc2f085b8a59b05d4963c0f502b94b0e0f0815ea57f22dc90352bd8bbe4d842db4185829e06127f5c7811fd53e660658f9900d94a7e94f8ef2a557014412c52a194ca009c08b8376a52b01e4a2952918a721232947c507095d46ee39891bb0c894a3625d8730a50b3aac2bd470ba6ae1c2c36a4f6f8a6e3dba92ec4ad0b6d496e33a8488a33b188447388f5233a191a923d2e30d7949060288d7aa1df133c8774a618bde298291fc6690cc639fa3f6c3090fd948e647188b70c960dac2ba522985920af409b521983a603947ab41af835e1efa7dfc0e100be07947df520d863e02f2814c4f30806115a168c4bf2051088e16882cd04461b526ddc16b02d236ea847c6e10d5a423a6b9c7191ae547be37286ad0c564af283dc62b0dad3c0e38487489c4f1c2436b493992fa44f47138939027624da723c1072429389e49c837f00c20ef46f6493992ba2594106c20d127135ce0328063255935be318909092db06649a0418b87ba062a4b0c76d0ed6066483d90bc827304e44acd13d134124ce8a1897c827304e42e9876b126625741ee90bd12d924ce2e9898700ca01844c185d50b3225f2422c0ed0aa216323f8c25f0cd904e6499877f130e04e43b5879513261fc484c89768fe324c44ae87a7124a237448d88c1123a22dc471816300ca017c02a910d0a8a4da4779810b0c0204442c6858b038210741ff851301a2121c0f786ad108a1acc4c687f1133a08ac7fe493987ba25b209cc13912671e5c4be41398f3224cc05480b103fe04e449b45878b8a4b5209cc7950efe1e843d3891b118221e448e8873077a1db40308d6f0272041c4ae858707ba1f343e889391376258249cc34902763c0c1b68df30716153c49ac4f90406245a499c585015202c40ff87a1016a01842fd87950f320ef42c389591bde04ec499458780ca018c030805f1bde39f47238d731c4e161c0b4893923de24d28fac6d1096147be3338e548c0b10748868485020e144c302817ea36746cc30051e98882436a8f3c2271ff947763cb806500c2157c2f785a0a29b45343d251d18d4248426b4c16702ca35a28e3c34b0fed46ce20e8513090946be1a387f6a25744ac03646b58d6a46ca8a5d14b0f4546ae3f091f8a33b525c1139195855e0bf28c0c6ef24821962848c6e5212145fe2e492d68e271a6c38942e38fc20b8a4a6c09b12991fce2e287f2a133173c84c49cd8d4227328bac6f1259945be368930aa09f03148e84fb38dc645d242dc7df22dd1f9e2e2885a8f5f1bbc7d9474f81ea1d3a3c9c5c7209d0ed63c987e7076a1eba850c0c1248d24be3f090a089c3078449742b3856a0aca26fc4e10f7a137a48bc669122e47fa8b8c9c9026d) (q (ReplayFast.packedGroup 6 0xfaa28ec1fb1259135e1aa84d68a33484428c44d18196418a22ec0151f51101e2e48f90880b1f84a2a434b8bea4e4218ac6ef261d0ae693082aa814b16d4a3640a1809a3b8a006c8271eda0034825400b840647fc7a887ff1eda21b442f8889110e215c4268f610cd20c5427c822704b63fdc73b800b1b66012c22c845d000e100c20384052a023a146b884d108fe029401f8e8d22c20b5c394868f1cb608cc15c87831d5e0d2c916400b8016080c8ff8f510ffe217c4438f6d0cd20c5427c8035018e54044468d7101423a34abe829f1cc9029673282a301a61cb4a92803e8017002c49a40a18142029448088b10e52186428e851f08b2117435b84b9097a176c1fe8e8528b63a2aad3c3230da24212ad2c12d023a2962ad1c5c90dda14b421e84dcab43120423f9092ab3f366480e887ea803108ca0050cf8b9e0494867559d8c0216a4289848f29cd4b9697287a8ab371d6499255998a8a4c92acbc32d0a261cda986c61f268e1a14986953eab2b1bac8215539a99a04daa0ec6b127254da609d95389fb31b9c352941c9def3bdc7574845842a3e92411c5f3207107062a287830f4e4da448e891b124a22dc46088dd221a3bcc2c688450c0200ec0e08165022603444118fd8a0071234801848aab27041c86b55918a163c72ac7c4430afd56361a68f1aa20f1ab4883558b84e209d4392514fa29e1e92a55c547231216ac08394aaab1310f4960c6ad2581561e7988302901f4c6c40755858b8e184290ec7792439560e2818496ab03108c9a3930d0c8944063bd9100aaff0fdc8fc4e67aace3aa41e94e5d9cba36d416e8e66aafb0b9c0628eeaaaf712943db87b50db61b643b787c70b6d250e4a184ab017a17c62f88aeaaaf31c6482b86dd0dca1b2aabbc5c5033250daabac6a727cd55ce21e90daa84350843a855718b9a15eaab7c0e303fd16762ce80f50bc955b61658224aad70fc4a7555698dce1952ab3c32504f155961138f789d7f1b8c75f50cb8246432a51fc3dd147d548637095209c730d344884e2f907e19e26eece2f1c720e0c6ee556395f20f745c052218ee20d7c1ae91bd244155863ca85e92abf1c843ea5381887a4e0280ec32520395576095811b14b1556e1b9913aaab31e543ec4ff99ff21f621e3c0cf078e4caaaabc1b7008e06d2aaac04d009206e282fd05f205146b604091ac9217015c184890aa67303ec99c5553a15e094c98e55518fd243c2aa7c77d14ca1dd2aa6c709244f1e5c3f087d6a3f71b6c180850923f5178e2f18aeaa2131b8c91342d3804a0b34169832324cd1a5e34b9108aa970edc4df5549a15e195aaa3c6e5058a0c02aa2c5170e611d6e47188730eb6191a75ac6e90fd23ad2880c7e922014dae095936aa6531bac1239328aa8704ac86c54538e121f5aa17c7e128a5441e88392eb215e46f4a1750138e1a404aaa0ca6506f546468c88656aa7f108c32252e18c521a4c9704e339c6624ac3c18ba4aa7b0cf4153553b88d24ab613a92acaa731ea40b68831124954de319846b0ced3fa619f86eb1fd154d63aa8570aa6711a49055531848a40d28adc6f1060538ce719915b17654dae12890d8a2b71c8c3908783174a1f8c3c285e720562c2c1fc89831d62477a719c781176d26062fc89809b53018c193936a9b43141c8ad4d959c6636a46ca82d91b4151b60ef946c9e4f0d6c79351bb8d0a187c8dd508b8922422c9cb534da69a3892888c557222154be8f8855f063a1c942f790beaa5b0d6408d90dca6cf10ec9b3531d8dde1962894c41d2639396600a811b286d38de37282c50db5138e054942301ca490427149c18dc61bc409b48a58de2270241fc7710ed20e8a41dc6ef04924b4a408c4ef03a2227a24bc3292251021e27780c7097a16940c6883f107622944088497000e021a719ce331cb20b8471b4e3385ce0b74719552b8f6e06ea792c1dd1e49411618e9044a063133c872801926a53d3606890309e97547c7c0413f827e3d2c7a655298cc63d52a93c02f05b201b4403886f065d549616b8332a9ff0c1ca7f552390a6201a132c265075300bc1d44ff789da3fdaa90c62b0cb1547e37283029ee7039c7b9551d87060982a8dc7d50ed21b527b9c31d1ee5546611082d4aa2f18c43688678aa2b1ef43a85513819a13bc7ce5511819a3e72a87c67508db1434236550d83c20582416c8b31059542e031839b0eea103c0808eab0ad1542619395078a1a1c9253ac0ff14e9099e7a48266a24f103c893550583c6056aa81c02f2a0100360068260aa03033403654ff85b20cca0a5c14b074936ee2658dbaa9fb1f2476e8610a9f7023c0dd54f98fc202f484f90390a021d32a7bc3430ea2038415654f58dd60cfca5f54f3a9d60f7c54d5261a4c20ab2a78ccdd19ae130463954ef94ae4342575c5c515d553b62a6945ea9d70f841ee8a3ca9d32e5c5c193971729539e2e884dca4f349e44eb54e58fc24f5a22bc0c7097a13ac22b8084905320a461f54e38bd240e27a2c0c91e8901ae060806aa923012c3bc877b081652427e3c7790ef6005c7e34815902a198c3328d34902b33e43308cec88af205428e400f801e115aa70c3d903ba0f4a0fac1f50c29475e11391d6a9bf1b7c6e8870d0e9153760178f44a9b7013c07a8132a9b3172c0fc90c8a09b061c826817ea9af09d415554d58a2e181aa69c3ad1e55) (ReplayFast.packedGroup 6 0x10746b38ead123a476445b898d0aee11044bb40f38192261c00e899d23a2264c032805f02723f8c4d087810d664af42448513083a47644c6844112ee1e9c77c891d0ba622dc8a18ef312f9032600e95b5133902d649f801f87c2257200ec01f003a0e144d080b501921e5c8ee85e71306261c032805f077503261c289a1016a25f43c187a5123a248c45b87f901e61e544c980c9131a019402f86ad2b76362424389990a26244637b873081e70e144d080b512fa1e0c3d289230ff20194031805f1ae6264c064898d0d5a4af47288e9d0a2619a439840c992fa0e144d080b50f061e9448d88c1123a232c00e801f12620194031805f00aa187c8ec8f79083a00f42428513228a24cc4c385e10c1614b44c189710a9a107c488858b126a16ac10380f31ad63874064912a9ae70e144d080b500ca018c02f8d730d42482c4cc8489269e263249cc4411b110e163ef9135070900768a1801d070a268200ed14312fa007c032805f0f0602d43d2891d123622dc43c8ea50d421ab44c9898d23b210742428513228a1bdc4cc801d126725f43c18ef8816b1a244c9879501690eee90b89770f52247449288b711ba46cc928401f8ba6007c4d09143070b0eec1dc8938803f007c4c986a1003e264c3ca80b50ba60194031805f0cf6482c33e86f5131a1874919897d0f063ae4909914e816b019403186830d16482c4c6401f8ba61e0434487a5123a246c45b887912661bdc4cc8e03003b261c37a87e30faa1e644b287db07ca24ac4be806500c2007449b813b070a19a46fb401d8fc61f543b480b301621f6c81f90910ed624ac4be80b5003e00748bf89711d3e25dc9a3898d20f636dc88a92d5095d3a7e2e3927102f61852701c9330dee266437e84fb0dea1e0434487a5123a22dc45485d300ca018470181630b3225f42ea85db13063a7c884876f217d3a7e3d2892511ba24c402a897129aa145c7a7914c9c07174c8a1897d127217544c18e030b82156448090bf091e25c447e841d025e1602701c97d016217f405481ff126e018402f89771ace4432499c5d31266197470187810d121e9449187f9123a22dc2e995b91d3e261aadcc727016602d439285d32a8a17544b88983217e15644bb8ef3083a4c5c77e4e038ba60194030859912fa01940308e029d3f0194030859912fa1e0434487a512461fe448e88b700be1f8c3988513090a184420e85c72b71380e74f85891c0556ee20e84412b733bcc4bb55b78c3e1a1432255b58a72017c35992bcab671dcca9b95b185960f62a20c04f288156be37282c521860f5c3b387710f7e1f2484853418daa1b6c1919340ab5b0c840944103820650daa2cc6f728b21cc2ac4c7992b1156ae1fc94e4ab531e5c17187e1244e1d1c3a487d507ea3f02ac4c1372a170fc47b6401b8046006ca69900920693d2e0f291d49cc73d2c17d4da58f721ecc3a34d8d9f020bf2620cc411b62034c6d24c41818a031c731439b8dda48aa0a7c39b029e5584a854c0780f602046c645b38b66141c6094beb988230b4603943517d54ebe24893aeab07171c2c1557d9d561602539cd5b14e555e62a68b96aa6b54d42fd51218fc64482ab0c7752a6f159ca9b553983f2172c0da55378aca009aa9ac7e30fad54962e992a6aa3b186c0ec8610aa13188c37b945ea9e71f8c93b861521de18426ffc7b507e24f1c6ff87d6a6c722dca9a532b8f4a247447c914f05b21afa8ebc7810dee4d8c83f8feb229e248c99587f901a61cc21c1ce370a1242420fec32d23ad01d603a81fd01d10aee29f874c801b0e0c7ac830b001a21b2104c209061e0aeaa61c2f327a947d6372863905861b5a7e9c2c51fa5412e28491f4828707341c1814320953d6e03e8f5aa8b312ec35e52ff9dfa516485f507fa5fe41fca0f405980b2016c6f254bd822a06caa5dce95247e3922363c76f0d8e16f2542ca8515161a1453f50cd8fae43343ec4e8f80fe0c1c7b2400b9d1e38ec7438e7b00163912a36c7bd0f6a21ea450cff7114240a2781c7e11e054c3e37786a5261e1ebc8de54558ee6156c2ae8a1f21354d76211935d2a7d514e04d86f11f0950ce124931ca77b0b0c31c8fdca73f0fdc89053918a8e452a9bfc5170e6d43460a783b121a14dce34d8518a6bf1c6482b53558a1212ba987c653215e095432d52bd80ca122a715c239048e009a710c55721fd2d8e5b2868916c5376e06480029b97372c6b48dda9c3f388470f872b1c55388639787291c4149863b8835f26a948b62998750a44707747fc4fb7866e3eda908cea904f20c9c83d520d8d4e0924a2151ff8e1252f2094c76d0ece1dcca8c4119823204a401351618c6255e2877c0e52b05429e75f9538a0970c4ca8e50458d424d7a816c1d92059407e2df92bc8e171b7c38543eb80420faa10cc63d0431146628c887e9fef13cc9114fa98de256227c8c4ed202938ce2fe8e329edb1f84a294f618f3654da79ec6752a113b8e16b94f29cef039c82249b78b9a26da732c3b72985389e31893bc9b1318ac9bf4d5980564dca4dcc79b13712bde27e90ee94ef1acca5d4a6d8dbe389a497c063241924b63f195609203170485348b18dc2407a446c7972865221e03d8d8890bf155c9cf41db83b63cf2413c5cb125d18661af8a768b6b1b7c53644f18dd6356224ac4f10929138693484e087d7005457b41c98392)))) (q (q (ReplayFast.packedGroup 6 0x56caaa9c01d2af9253e00e894ea59300749645551803a5582a9bc01d2a6d553e00e95a8a9e70074a794a73803a29ca050c01d0141515600e9454a19b00748664e2b803a38aa7dbc01d1f6d046600e8118a61f00749875261803a4982aa4c01d2b49250e00e8942a1df00748775421803a50827dec01d1f79550600e9548a4430074910553f803a5502a7ec01d2aa5368600e8da0a673007499c51df803a477a52cc01d14b129c600e8a70a9f30074aae54ef803a553a34bc01d0d2d404e00e90129eaf00747ab5127803a449a920c01d24813dce00e8f72892f007424b54bd803a53f2a5dc01d29dd52c600e94f89503007454050af803a42ba977c01d25dd51e600e94788d2300743485021803a40829bec01d26f9509e00e9426a5e300749785483803a520a87ac01d21e9486600e9218a5430074950509f803a427a883c01d220d3c4600e8f109acb00746b24953803a254a3c8c01d0f2129ae00e8a6a9af700746bd4a1b803a286a24dc01d09350bae00e82ea94cb00745324a33803a28ca250c01d094114ae00e852a946300745184a57803a295a451c01d11453eae00e8faa943f007450f5403803a500aa06c01d281949ae00e926aa78700749e151bd803a46f28e6c01d23993e6e00e8f9aa2bb00748ae512f803a44ba8a9c01d22a5226600e8898a0d30074834509d803a4272413c01d104d41ce00e9072a0bb007482e5009803a402276ec01d1db9406600e90189f9700747e54fc1803a3f02761c01d1d8502f600e80bc9d6300747584027803a009a755c01d1d554e9638482c5274951fe38487e121220b143b887691f920f6405287d4a8bb1bac28c4deb8fc21e641f8934b1bd652c43eb540789763be29ecc2930e994e9659987d4a69f172c932955104314cfe1f8902aa66300742e587e10bc225841a582eaa6331bc47a1531783324f2a95ec63728f53c0e2f08f02a56b3a248484ef78baa3bda3f5c01d0fc61faa767cecf1d7e086220cc5e125aa10642dd525d8b7615949a952338e121f8479f87d50ed61da43cc85b9222e29b290bc77d21e11b3638485e11c3a1b3479f876b0f3229b488b92d4a427089c8c949c78c3e1e1c4e3520f87264b0a8fbc1dd07f54776157832d237d474634590bca3671d64a9f51858eda1dc41ab8f6d1e0229b28bfc7e1299a1d8419f80a9237e08547b782d51f4a0c843eb4f6f803a1f84a66833f237e1d8c3b086e90e123db438582bf0e9a3dbc3ea517d813625340dc848f27a545ee378809b060145863fc94070e65456e13a8e26a29f00743f094e320e64c62111c321044616cc9984d6b81b206da599cfc91ad629b21e4c6210922151c21193af268e46a445d83c91665451624890eca287007436f87090fc21d1c6b3951b0daa40643b48f6ca24b00743cc91f920321f52891d43b084612447cf92b521d9445600e87950fc64c8449692770dea0ca498b91dea1bf0084a2e50bda73a4bca811d3f71c4e167c8b045b38ed6304c2d990229fd71e5438c93ef26bd3f8e16293a51c6d3f6e00e8199230a12b4a06496d92da1fca781c5c5003a066478190bd025656ca7d1c01d2a6e49740134f03a1b20d540cc93d92aaa430ca1b46cd8b7e17843b787690b6e1b3470e4ea58d8a1f6a74fc3f123ed3a463ba8e89803a3f6a73fc01d0bc253cc70e4e498e3235ba70ec5e12245380e9b58998884300742104d75814a1b526b9c3f30e3e1f5a6b5c637251d359e36f8f0294eb1c648ea4a698bc21f8c30a49a18dca1efa4cec19529791c0e16085d10136267420684170e05267600e8f11004e0f3c7d14999803a4aa485e82c12a6d264e31887190dae1ed48ea498d9e6a06ea4c3c4352ae104fe065813e930700740958a6892fb1fa499f497794ea056a4b8c5451c7125962898efa84bf097c1bd495d825e426c3b9857e92b304bc49fd09b0ee615f249bd0f1026d24ce37286d692631dec2e38fe08ff7170486f47b18e4a1f521ddcf510ffe416205ac68901690e162d184ae84bf1dcc2c0420d813a06ca09cc245213503ce3598488819304bca0840b58f021bdc8a740b18baa4a9a054c09b22b5029e21e8d8880c322ec342806080cb1a8424440638fc651fa030c61f22f9017e3fd910c803f04bc2bf877306ed007600e801f1d9a268200fc0a70d5a263400f899d00c2264c344861f0152017c00e8063044e0a8c0588645083a0cb43c08065090a02ce289914c81631e0400f899d0d124492054c01f133a1a247f540a7803e267403089930d12007405980a900ca018c02f80a70556089c1968345049226347fe88e3120e45ec39b4061803e267400e80b301520194031806100be1a8433d92890dea0aac1968345107626343d889a101624e244b240b18d161e148a7401f803e47444c940a7803a018c02f82a880ab1bac862401f8d66015400e806300be0aa4155833f003e019403194ba803f24fc4ac8687131a093400f405580aa2594053820d12b9029e00e806100c60e843e7920e80ab256400e806300be0154341868705520aac4c6833f049a02d202ac01d12620194031806100be015405887d30d660aac39e80c904be3a447448e7f1be235d40e7858909ee033405340c980c63922058c01d0d66018c0308e6e803b03cc064801d133a47444c980b101520194030805f0d660e141db83ad0912268449b81ff12ca) (ReplayFast.packedGroup 6 0x4bac206d5a32482449c206835b26814e1e3419386ab47093c11e80269ddb10f429695a311623bb424152f98f4e247445b887325f20db207dc0fb1e514fd632b865b0ede4fd2b12c4450d064a1c8de90af0f5e089409b8f40ac471a0cb10c657232218b4317941aac3f1dc43b4961f215d0e5e1cb815112ed587e07a83aaac0702b405d8540a1df580c32b40a1802a113405090eeac3b03dc1ea40a18d0610e43bc86530ede1da4050561b823a15fab0cc683054e0ab41c88f111f01585e03c83b10559534e4c194d2ac271de43158a1ca907093481a52b1859e0c5c95854458d0646f48578652a1df1a0c32d8655089a42ba29bcd711b9e05ac71245258a6e149405e4185a1de05fa00dc683003651140c287e90f32538ca4185392c1a3ef43a5909f00ee400ab08c62328bd58363cc83f90bd61f62a41c18500361a0cad594830bce49ba0c2c01b0fc251140c2957d126e5786aed94318d0e293655883dd169d0616526801b17360614a1895e0830b006ca228bc90f0222340c289e92b122abca98960d2bc556261ee932f169a50b45da4a4d80365844a2286872c262932a18c7e107e24d2c79f8dea95b32b0456c9347159d29365ce8bd1175618843c18545149a2e349a38423117646a44739275044e0d9ca184a4d8fc21ba47ea8f532b123b8c526561380362234a2286870f3256ac7de9613156254c4b069615949a0f7c5a756138fc20f841ee8a4d169e1bacb0482e32c2550c681a8ab0830b1a0c1d880792862254c0c256118dbe5842b09c53d296158463cc87e10d061c247b696070e8d583e2808746ac1b0d6c3be83ad1dce365ca98824b0476402409b863714e557865a683dd155e54c4af0560b8862286ab04c6830dd622643a845f18abe17c2572ceab0ee92af65658ae524ea2af2b03c3f907ee5802b02c77b1d562a02b01c27f090d5806294853d017957fe20e8ef2abfb16dc3dd8774abf70fdc05e55f985820bf21f6c3ed07de02f2afbc0fd250157d61a9839302b603d41bb541b8262506aa8ac09101793cde3f486e91e6d49be3f4926f0a7e54549b055ed8f7a186aaeec7bd0f6e1d22050c0a10b015116a22801aaa77172c84e90c8a9af1c44233867aa88b09d4341870f1b3221fc1fc83f70cf6142c53b80bca55b0f745a3456183ca02f200dc01b0ac229c6345915a808b10c4013401b80361a0ca22876f04ea11a4944953b208a421c9568723130229c405e8073008a122407395eca2b71a1c5e950b186b61e643f189c30a6a3ac424d4f49925a44840fa401b8ac21a1c345801b17a53a7e2e7877314ae09a622190b0803709a400d4e2f84ea1a0caee82a880371584345801b04ea1e747e895f284d315843ce8275076241c44e6868300f20aa471594d71c5e058c343837f068a02fc8ad8e9f1b3635c472d8e451f263d2413455f396a60f7455a55f18f3e172caf7c5e729e557b602882a6abd701e41d8868320e20aa4893802708261222a0dc11f004d07d63f181f51d62506a73fc5bf1cfd38be3ce831b063a38ba838c35f20e115862b08bcca9e71f8ca7945618ac21a245e445618ac224b489095e9a13a579e3f185cb093618542f58eb0abbf1f8c2e5849b03ea3ac2aa4c12d143526e61ad89b907a93f461ad93cb07e226e607e83aa84ef09dc7e8401b8f3a0ebc1a9868329a6006c1d6903504ea40241d183a7137220f22b0c56117993a462e786832a9129f6391872101791586aef83530efa1a24a69801b2a6240d4083812b201204bc4e68a7d180a3ccc60d879f0ac20f7c5ba8e91026d577eaef95daabcb0474aa955e3abc22d32aedd5db169957861ef8a4aabbf1a245e4835b0d0609d48ad92ad278e4f2c4e189cd2bbd5526aa49444abbf04dc91481951c5602f4a9ec0772a795526aa490c6abbb4ab44e682750f3a01cc03b8a5707460e9c1fb902eabb70f7455752ad88ce1c8495655d98c32210aa22c27528894ba699c92e8abaf158453853c38b3a11ac9e1522d8dd248b235cc7e90a66172430d44c58d721312aeac4ad0da9574e097945524e1574604d85d1036d573e3748f52a3db17248f6517d8ba245f28fec5cb03f206d40ed81809f1735647c5808a8e37079c05e45058e3647f428290569e7f0d6c0ef83d484471f8438486df04463db2741cd991d0621fa6bac7090dbe55347b68f3f0eda1da46ba83d4a8434174a104937ab2a1dec2e7893683eb17ac0fa53a58fc24e92ae6c7090e8d088e1118b32ab974dbc3eb55c991c223cca4b541ba83602f2ae3ceab0af953cea7987d4a07f1e5452c87749d0707949f683fa84a3160412f855d0ab6094411f80269ceb1f6c0eb903e9ce703348314dff8f2a1c643ee4db183aa057a6d7c7991bfd36ae2fb80bc897736c46d784bd097636aa6d7ce73098236ba6d8cdb11d0612fc73a4d839b0606842f59276aabf1e5c2fb955e931b26340dc55c586b60fc44e189bb1b153ee605e909d1f72126aae1d4591e59298e09285cf0fc607e40dd861b14c65042ae0c12f1b2d56fe0f68f3aab2f565c849512187ee4482adec78d29e64ddaaddd4171ff156e61379204ab6b3af47a087dc82c3061c0c181f102c156ce0f085a0ab531c943ee55a59b224bb2abec12f29a555c68ef909d017a036c829541783ba505aab0c0b90e49126e2e587ea829f36642f5849a803b00740a7555d803a)) (q (ReplayFast.packedGroup 6 0x58cc341922120ee0e8c0f1827b2c02439a070d13b01f203d48024041803a006c341814707ee0fc40a5838f0726010442a86ef27ce3d8c3b79107020a0bf4180829b034a354c93c404181f6038456a814702960e4c1c883f107ee220c00e801b06fe1a0c99d80410cb63d8c79480f707d612d40df82fd06020a6c0d6830f1582393c7148e191bf2397c33f8d7c861f49e41ee8b63253a2d1a0dfc0fb0301052e0a383f907ee038400e80fb1106006c34181bf0f7a1bb4377804102964b9c565404181f6038400d86ed0dde051c1fc83f71106007434180410297052cb22404180824b9c01f80f7230506fe0a383f107f20fdc441801d00361a0c32a865b1ec618b456a8d9310aa0bf4180833d012a07fc85780eb07d612d471780fd073a0aa423e84731cb638ec6e78e451d0a38947098e871cf60814187803900b606fc06891ac9c5f006c34186550ee20fc43cc83a7050a353c93c4d9380361a0c32d86550ee2051c1f883f71ec600743cc837f1e5203dc07a83a710aa0bf41808285035a4d346f68e3b1c2638946b8802f1e89215607d80e105f2051a0a5c14b0689051e070801d01f61e6400d8683028e21543da87bd0dda1bbcae587d7015a02dc138831d03fe0a9c565c03f037521560a38883003a1e6400d86830caa1dc442a8acb0f6e364c1d580fd25d9364e070801b0d06196c32a862d25d609c41448283088a586407d82cf2c624d0256ac01b0d064e02565c0e100361a0c32a862d0ee2220c00e80fb0f32572c3ec9639016e02eca8285fb27020faa42ac01b0d0619540a380e11106007407d8799200a20fc07e82712b961edc976414b815e039c801414781c2007407d88830f32006c341933b028e1ed437695cb0fb21f5c05b80bb04e20c742fd82a707d601020a3c683003603ec00e80e1028e195432d87711e52013cb0e961f1f020a0c17e8180828f1e640a387b52b961f5c138831d0549051e32a865b29b64012070c01b0d061b9c3f091250e2a051c1fc909f1f7a439c0709644828f006c37391250e2a1a0cab487710ede58cc3f08147220e052c42a815123b6285e7de8fd890ab1b9c88387e10f321f641d581050506077c7ec909e8297006c3419443088a1b9c88393812ad2051cb1991250fc21e643ec85d3110618b407d846d0dea1dc430e876f2c3a587c07a83eb1ec60a0c774831510aa364c52094eb258a2aaca768aa8828f1f843cc87d9224a1a0ca7b900503c6427a081c7e32c1a1e64341963329c658dc05e401d82960d7c3cc83b1028e0e941f8801b01f60074127823d0206194612481808c9b11b481987d48c332b548868aca8297006c07d83b1003a093c11e8103049201e434191070f6a052c17cc3f1030353ac9a0414b8f32572c3eb8271063a0aaa081c7990d061b9c3f09221288a051c83883a504f6581c873401d80361a0c3cc8883020600743b780fb00f2585c1d882a904e209b431682f92c52051c802877907e254640a5864d0c3204540c08105034a0c0230ccecb022a06020a5d2c102950be63419107237a1bbc0a5c345015e039c820401d8d0601e41d882a904da58a413896170ef24f9c32b8775088a007420795371db63b2c0c041038dce449438a96330fc20ec43cc86832ad253dc3b880bd07f2052a07dc01b2906006c341879904ea20ec31488830ef203ec11e82f90206194493091072bb20e5c83b83f108133b8ca758a168207220c00d883b01f608f412786290f321de43418653298a1ef485c89cd223e5544ad18edb02050be607d801b0f3209d43148779076218644e695a281f7006c9ef87230d061e6413a920b10761a4431487792456512c3de86ed081211cc71792e115020a9c1d882f9068a038c07d81baaa0f1e64a8355f1809201340dd556b92a606ea0fac1f50bd253caa83d5cb2c7202dc4bb51258fc21a0c3a391250e9152ee38a8746a70f078c1d54d5b804e42bc6ad4ac19566589c3448ac109222b7a441c01b2906220cb1e9387268358bc55a45938b260eaa441c01b2be255ac222843314ae52ec1f89635110605541ce9624910752ec1f883f700364e1cb1e93412be255ac222843314ae1de4b2196470f6a1bbc32695071e82220c53956478d063b5c32a5643a9760fc41fc83f70d0617dc05e80772c8a0cf4a7554bb803657c4ab584450866295c3cc964320ee52eab21c7990ef2055488390af0f6a4bec2c987d8a977006c9c3963d268257c4ab58445086652ec52b879907560a24141826d2c721ed4b219619ac320bf2b21c21b2c6155ae00d92c12c7a4e1cab59642ac8b0ab41c882a6aa0f1e643ea950721a5590e9a087990d06590c0aa91070f6a1bb43ec95cb0b2a580c2415643a6821e64341963f049e08f483b877124c2295ca6287b508c21f6478596418bde51aab1fc6570cb61dc43da9638ac7b006c3f095ab111a58cc05e963b86863f629c3d387003558e63cc83ab04e2572ab1bcfbd0a7e439ab1ac24929d558ce1fb8717235558c69e394ea8c2f179c30b562f8d122ac2b15c4410b8e58aab11c24d2c4558ae34193f52c5615eab16d0ff27ea58ae2ad855d2b453bd622080791fea18b42ad8ef482331a0c32b865b0ede18b431787bd02321602960c6ef258158a6341877106be46f432b55ed8f6a57b2b13cac31566124457053418f3e1de4341862b0dc24a1c458961327ce) (q (ReplayFast.packedGroup 6 0x19fe33f8a1a950f08e4755821f023a38ac33fc4312041186605086190fc23f5230cc0a10d061864375833f0cfd1866294853d0a72186405086eb0d060cfc12294f506062a7c3f0942f218a04a45434a9f89e20fd48974a9388d24df2278d2812112064491480bc820b13c40d8876f0ee21da408281e303c21f623f5c5f91fe51866050801b0f421a0c3898d7d0c311c4e19f86eb1076092455e461981421a0c19f86eb0c3219fe3f087508c330384af08619014214a45b887ea8c330284341801b0dd603847f485290a262dcc3d3891d0c32171433f8a9307ba2dbc77c85d3285e1c4a33fc5c50d061e8400d86eb067e2af46c689990fd607946c946198d0602847f480e100362dcc3d3891d0f421bac19f8abd044e144c30c867f15260f745b7943116da17545b44a93916e006c5b98ab315261a1c56c4a9395da2a4c56b8a9f159a188c4b846198142038429487eb00362dcc3d3891d116e21cc34187a101421bac19f8abd044e144c7f481910fc2270c1fa83470eda0f5c3ec8b630ba63b540d98ef9020e0db430c4d938322006c3d0868303360f5c5b181b9036e07c489d4abda7aa3aa417e40e181c2028233fc7a71df22474471867f07ba2af45594d8d812a4ca26bec0ab015e14f43f0960896c73aa4a614b5f9b1a0a9a0cdc023002a509ca0682bd033602f228cc519261d1fae3f086eb0d06226484f87488a33094c5af811706f5054e1b1856302a6066c082438f911e1a32050c519071e02846e785cf0d0614e43f5871706761d2a593c58f0f2e02f48179466871f0e3c3739107002a2d8c3bc8b268cc353a45cf43db86c60fd40cd83da8b1f1f849eb909f244d0e3e28c8df929b235f429c838f1b2608645e4933100362dcc00d87a7123a246c5da88f9118227a45cd8ba9161e2e2c5e584db0276188c248858f0cc21af21c7c7e10d061ba47c6838e9bf314646e7c1371b27578c34396149afb14e434185e7111a184e495902b24de125c3094b7187ea53925b7cb6f0d0e2dc25b9c781072d2d8e3418b6281431b9c2e791e9088202843b7961b215d2d8e1268a6a96bf1dc41ab8359237a436a5adc7790dce2c9e8b8840895ab04bca2a821e9597151c8c5459d8b9e3c7c2ce437787be2d2a00fc12f003e0ddc560c443086229922cec79b08d2155c2ce90c690ab0df4125823b10a91c4eb00819324ba2baa388c5f10abe1f9c9dc45198a3214e434187132a761c442339064951f102410c93a694a3500c4dd451980361a0c09b85190fc21c3c43f8d992b3e3d2c1fd85d329ae19ec7de871308d2118c23b85131d060a9c1f58a1f29d641845478ef8942f0edc86549cdaa9625641bd812b267216724acc77306b217921bec37506fa04ac532483f8d061e6c234896b107e19ec13e868311073d84a65898306f521564c18a6506ed20fe3418f612996260c1bb467f96b62d7c5b7927516e5146634186e90a31196e57d83df1451195609b84088ca3290c1ef8b44891b0f7c5a14439945208b4587440d8f3654ca1cec6e70737093453595690ee2095a1cbc7830f0a2c9a1c7c7e90d063cdc299922d0e2a477c2f58fbc861f173c0978eff12b215f42ae8ec285f3020c248907c85230934aa541819b06064c2f08ff882a304dc0a5ca5107be2d4a08cc24d0735040e1b589aa81c31a0ca2e4041821e1e9c97c891d0c8622dc90d401d94b219e200dc68300361de43cc801d008218ac37088b10872113452b877525d63aaa020c01d00361104960801b1106007407084412c46010411e824f02060be400d801d008208f412781031d5658ac44180e108821e6408c8771215e41dc07a81510b021fec3db95cb27da1f6208cc01b003a010411e824f02063aac2209623110603843cc87790eea0d6c0c041038c522734b0240418036007422096231106010407086832896195c32d876f0f7a160417c865b0f6a512c3cc963f0fb203d4a8240fb816e4fb2070c4410f321a0c37386910fc258cc8929221288610e423682912c0e580483b81e30fb1010600e88830f32006c3bc868308823bd408c82752172093c11e95ea803b1e6400d87790d06007431586e1250e22c49f392eb049e0104011835f0eea5544080907707e23c0483d900d0e3a10f425740418dc218ac3bc840c803b006ca4180fb0036010408180e104920be43cc8883003a01043f1960d24ee178400d810301f6572c138830f01c2093c0a580ad04921a0c776809d1fcd0c3e07e81bf9e4e0eaa0a3c0fd20ed038602080e10036010408187e301f61e643eb95cb06460c7485881470dde0bf20a3c0410036040c0df40e187ee1f8cb0687990d06172c24d94f31f7e3f04b22404181c20fc400d804101f6051c32840e1828e006c07d801d008208f412788830f321de434180e1052a0c3c1c79077072e42bc88387b52a0d0e5e3bc8023072e193c7fa438f8f321a0c1af9261237a1ed424696032b950c3e02080e1052a220c07d801b0d061bb421e910700463fd2070c0fb003a006c0a38041047a092444187990ef2038418780fd071e02dc138883f12ed0e3e7098dcf1cda0dfc84281c91cb50c3e3cc868307420e9413892610f6a572a0a3c01b0dce1f848928715028e0fe450b909e828f006c02096330fc21e6434187d9028e0a3c87392212c02078c83b414b8ef244ecb0f80f8828f1f843cc87d90036) (ReplayFast.packedGroup 6 0x22dc465910d1c8e1522020c0a100ce038400989ef01d20ac45d0825b00822a5a158c01b162a3894741425b8142019c5e640e18026574c050806710ae478c5e680e10432091486c87a7020e247445b825b221a2e8212dd1e30f4e247445b8bf91efa15c460b85431379038600d80a100ce2f3400991e3056e2c52033c6890d162f2407080670d16004c00d93a701d22ea43c1825b022207e45cd87a7123a22dc88681071d95096e00d868b00ce2c3c5d487830026172c3d089e9077a3abc48e891b116e230409d820b17361514886858d020e174c99087950b321c8c93b94171d61082e71286f881d3004c2e580a10829038634595db00cf1a243458bc90d16004c050801b0d06082c73282452ba6096c158835521b2041c03380e11e662c92033c2b10d16004c3c287a7123a249445b883105f244344fb813b02da05bc3ca87e3125a14d44e181e900ce02f4758808f067a03a217cc7850f4e247445b8bf70ae23df42a189bd18290ac6345801b161e1a2c00985cb00361a0c3c287a7123a246c45b887911823bfc4ee8b6116d204ec2a2910d0b1a041c3ca87e30ba656ecaac425b88d21e6c108c96b1399082e05080130d16006caf183552206215c587868b0026574caf186890f0a1e9c5d4891d123622dc460898f1796262c4f48a4b17363cdc09d8ef30a8a041c0868109244a163486c83ff09ee116411388970fde0ac4313834f04160842085c26f1bf1004e009801b01422c5400d868b161e004e05080131c520ad4009c25b0026042c05082f902a1186620e917c85f31e143418e652be604445e28ba10f4e247449288b71196237417c85490a96041c776454b8b8a485486a81e9012a180c2e989988a930ba42b8856f020e1074211863f1caa2b0c8be8ae085f31e9c48e88b700f211a494a84890a26107477c85d3249e4c52088d3e12132110c218855d1c561862085c01301422f32009c54905f21a2c9d3825b0d062efc2a58a51131e2f2c4c58ba91d5e247449288a9116e23743ae8b9b1e6e151477981070222042c72a86270c4a004c449842d29aa4a9c0f485d5242a2ed23aed4891e0e4f845c58bb5083a1d72528c68b15662b5c757891d124a22dc46588dd14a22b342a28ef3221a10740838ad515ba485486b81e929aa2afa56ac5d522fa4a9c55f4a51a9123c1c55f91a515b9152e5df80790f0a3c7c23492950912144c20e8b9b0f4e3be448e85d3116e3c149288bb48a930be434595da85f3096c3458e651de9096e050825b1c52096c15ac6890d162f2212dc2b50142152c12d8bcd00831e1455a8ba1008227ba12dc0a1056a152caf9815100361e841de87850d0616742a487a7123621e455a89ef17ae2ebc1a4862102763c6c3fb838b07ca153412d82f9177604b44dd8a5108c64a222a5c2b500361a0c3458ef513d215242a58aaf17524a745cd483f9b621be22a5c68b13d21e145579589173515264f4859d0f0a1e9c4928831123621e448e88730f420ef45578ba9069204ec1c58f1b04b60f9417c8107263e05bc113806705510be62e795a51b7a0dac6ee82470472571a15ac77d0f0a028434182f915aa054412282b506aa43649b5810729f21e9c48e88b71dda11a43cd896b25d10e1e9b28774856b028417c815115aa1e145e682b5056f2d4c5eb8baf17423ab431085451c72247215ac2450cba1e14050868308d21e6c41f896b0dea3e948bd8b5313de2f5c5c88ba1069a3ab43108423123a246c71c88b711f221e42a585490aee525c08682b5056e0f048e483869e4f08ec50d42f98f0a1a0c3458ef5048a01143d3891d116e0be479390d9020e3cde5d4910d17353c9e3c287a71236230443c891d169a3bfe3c2834d13d22ea45cd8545027638e4912838b0f2a1874228939a85f31a2c3c2801b1dea09143d3892511ba248c3fc891d11521df434184690f3620fc4b58f271dfe1bd47d2824522f62f2c5c58517254e1cd42e9832d0e2246dc17c8bb49e4f1a2c5df4eff86aa43649b594f925d1011609c895d238a0d5c22180449deb04dcaf14eed974244345d74ee98c52519425990ef0a1219ea42bc5cb0829153e43c813b1e360e2c101831304c6215c3f786250a9e1fda214c7e3125a1e542f084290832064c7fc4ee38f2a1dd2206ce4f049a0dec6e786290ef2103413792e89db71e54a424e5b925a10626c6c6832a8210cc3bc8d8d24d6396c2b44ed58f5e54b48de94fc88434a840108420920707e42e589029d974a6488c9538830f01e42e581f92532061c761d11929153a0e3d083bd1cdb27bc37c8bae9cbf06e44ab92c8952f006c54b929d1651396e2f08599925a1f8c990872323bd10562cc84149c9f1dc41ab8359237a51a2717c4412c4538a68ad8bcc9c4b0574963855d24e1307660e86871841386623184889bf30b0411246198c323aaa6e7c24f25c1364e3ca8e7e9b1b18a43ca868325a6512c3de846f29e619dc2f587231d6116662938599163d2ce600d8b350d0e2ce26bec5d3272d2dbe211929e96db1daca794b6385d215ba58fd02b212e24aa2ccc53b08d240ac2f3892b1fbe166258dc44125812bb67fa855b21fd2b66341876b12d63aaa30cc2c12b71038600d8b1f0d162c6a050c0a10c32038454fc5cf025e09442218431048a28c2543d0190fa90386050833f01c21864375801b0f421a0c6c68a871579)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9e1f08a28872f12445da42df84321022108d17b05be25320b0c6a11d19042603380130d421e841de8e8c81170d2420a8e5480cf019c1db83af2206048c1ac8079072e0582033c2110212004c09b842905f2194403383ad290640d479595e3044e041c8c9892711d21d548bc40678212084409b8429008a004c350846900ce1e6c4b5865b0f0a1e8c48e858506ca249c11383a711f2269404543a78dea220a17cd57d025e515432d857f0f0a107456495e3049a28ca108c0450b961e6caf7406780ce578a103c1732069043634a944a821301143cd82452a621a8423482108117197447188f91e5a464c3579497007a100410282331096214444a8f5107c6116c7aa83c50782393470b8e9704e647da022c013008a0e9c02282f9026d0116a98820727fa091441d82f90cba004c3d1891d123622dc460804501162efc5d489e9161e263c4c58f3717962e6c5a6813b27a2041c0868109069a2ed42a785c52b4a3782045c65d048a54c4103804500264ff43d1891d11f2238c48d808b0b323cb48c990810c420d3c01e8b45160e27844ba84208b33004c9fe87a3123623045cf8523217a48945c784510c4e1a843ca896a8117004ca9893fd0f462474471824506ca2eb45ca9193273a2e1435086270402022a1a7c6210b31081e12290d9020e0d541df953110760b5c3be836500261ea448e891b11c622dc09c94f927fa3cdc1a783e31e5a464c3108851007a08cc10387f70a863b8a1a7cb9f221a2eb217cc01305f20d3c1d3c4290fda1e741a98275075a3cac1d183a7023620f23f6d3fd0f46247445b86612bc61a54314824d28d2107451987ed07be2d147798b468fdb290c7798a448cc34ff43d1891b123a196c56489270c421074113895d0cc20f7c5a28599168d19865218a4512e228f22ccc545235e4fc2214ca4f07be2d421a7c34f06aa0be432e80130852166408c821927fa2e6c5d489e9161e1e8c2a2813b1236452c4608107244a163486c8d9708a213dc778829704fa0a541478d911bca28e43f68de882331a5408c459988520d5417c9455213604bc4db8ef1032a287a214c34f06aa0be400995d3043210a49fe87a3123a22dc465859906aa2e2c5cd8f37020e43641258ef12aee0624a1a8bb48b331a54314824d28d2436408d91bd04de1662214c01327fa2f2c5cf8bad0f461a54314891d28d222dcaff434f86aa1e7413a83ad25260e9c1f795f485f31df498c95310fde4ff4407883b0026574c42b87a3123a248c46587f905f22f342e5866108522e2c9fe87a31236230443c89230ff2247446586a1069e3bfc587434f96022da41a78d7d22290be69fe862100261e8c48e89231236232c3fc88c10b9610a4330940105f22c1426d8e3885f32bf44ec8b5905f22d72330c5cb08522e8433085d32229215e0098b130f0a1e8c48e891b10f223045cf86a1171e500477f8b76901f1a6c7f447ef86aa1e543f1892d0a6a57a23d6c273066e0a8a049c6f101264912059c32d01651d7620d876b0cf91c6e13782248c7f091488283570c4f45ec054833705a9022e25c82d7013636e401a880f011518961398337054916663ca877d0b96046ca7c84290eea19f42318568809f013c227453b8f2a14ea2bcc7c70f921c6a2a8c443086247143be8ac1146215e493540678d2a18a4a348433049a393c1bd80671305038607090fe891b12345204549812e014a29dca5915c911ae0b38e0088b318cca3d417386a61e741d68275074e1df40aa8173143d115e909954a88430d3471c84158aa2153a206c46b12b10e5e88187710ee61a842349295142e4d143d6872320b90d3e5b389db05f3151409d8d8522290ade1fa825b87e602f2088d579172903a61db8a650841019e137806704490386221843128363aac93840a187ba2d92009c0130142006c34187a101c203a4a4a95f304921ebc9f3883b1f524b04377876f0ee218b48de8abd1cce0fac0ca84b507b20bbc0888079022a267454182a88223525416b87a1077a0aa423e8e3b1d0e3a146d9803508ad03a6070801300361a0c34480e9219e04440a887af27ce3ea4960861d0c5a10748de83eb04b62c445ce8bb70f0a0d24158c5472351096e5678a9528722b7a088c6291076102432a85cb03f2240c0c38115220e1ed4a3686150a76149c50c80bd04e63b6a074c68901c2004c3bc80a100361a0c3d083bd01d258ac2e5811102a21bbc7f04151a7562ac2088d2fd1076373c204811106c62a44099843308c655dc7748790822320ec97e862902a2512c7788111032206642318ee908361dac33e82731d6243ba0a8c83b0c5210cc08881511dde06548de415184de0a941548225062e01dc1a24111a1e6568a074c01b01c21e841de868900261a0c32a82490f5e20ec7d492c10dde2af419b8279055211f47438bc10a2e2e32070c01301421a0c717824d1c9e0dec08380e104ae046c76a954102a22e8420e91e313550386009824d0d06393c1bd81071c5e028400d868904ae046c76a8a6b2a821ef420e80e12c2a04dc20a83970f4e247445b85771739038634180131c9e09341bd811b04ae55048de90af1daa38bc206826f044a019c6c6813680cf3af46ec92730cf501065be868716f1004e050801300ce38a2009c01b0026028403391e301c25254af98041022207e45d0885704b62ebc58a87a7123a) (ReplayFast.packedGroup 6 0x1e5c2f2408b8bf236aa022c0b5162602d45d683db07ce004c0228b73016a1e8c48e88b7011604245cf43e7811602d41ed804516e60f9c5cf80130f4624745e88bad1796187c2a28e3904322d421f3c08b016a0f6c022824500262dcc3d1891b1182247445b8b73173e148c5e88bad1796187c2a28e390b1a2d442e990d91c06041c8c48bb887b7004c05a87a9123a2acc0458420878b0a7405443819d520a8a1bcc6ad049a4e02159c9270c422b24146c227083a084212ec31904f1095e12686ad04671bbc330420f8466214c44d420d811e02f20eac6ad1d19042612683da81ff58043a840b5a7fa004c3d1891d116e022c07f8b0713a62c2405a8067240e2a3205ac0ff1612022c583854527fa004c3d189230ff223b458886232626042458a907f0dee02d4488820f0cda034c15984548213004c07f8b0901162c1c2a28b1126260d1c9fe87a30d6604240ea8b0f049a1b9c12b8a6a83ab246c1a7891c82131acc20a40ff821203fa0afc15f22324b1c05581d5041908d60af9119258e370207fd3fd00261e8c49187f911da247447c838101fe2eac5d786230e0241fc37b91c1016a2444335902901a6226c43782db065d03fe14680ff07024ff400987a3123a22dc045825d049a14dc356824d0c7a0d949fe87a312461fe4476891d116e10e411a8e4084bb004c3d1891d04ba2e745e485450c422b249ce8e39083a2e341e28b4e84bb004c3d189230ff223b448e862306f2154c83f86f7016a244433680d304ba0f9c5cd85451c72115616d886287cf1e8c49188ed0c461bdc336805b0ff2244405a80d320fe115448d8879124e475c98283e72b19154e00987a3123a2e845e6854515924e7471c841d17222d4c1e2c52d2126086207fc38127fa004c3d189230ff20a3407f8bab174e2ebc83f86f7016a0abc16d9545065a29145c282451fad03fe07f808b051a0d941c093fd00261e8c49187f911da247445b83c50c7a09347208439046a14de1ed8b9c846b188c380907f0dee02d448882052656034c197886b046910e61268ba107b744344ae9470878b4ff400987a312461fe448e83c50a6e0de483f891102760abc2898e0102ba057c88c92c31aae0f6c0ea8a370bfe2d2a07fc08b051a0e049fe80130f46248c476891d11f21ab41e2862301fe2e544bf8ba912f62ebc9ce89271592475c83f86f7238200f41028e390cd6154c45040ff8c461ab404593fd00261e8c49187f911da247445b88e306f203fc15085370dee2444335851308a2121420e8f2d087114de009891b123a2e841a78bcc86f3188c00989e113de27a42a286fe81ff1be429b815d258e03fc14c8378851b0e0400987a1077a3a34356828d17562ea45548baf07ba475a146c0130f420ef4746808b0fe21be429b815f09020a3414c8479016e02e4392800a8fe327844e889ef0a8a0d24a1489ea8a6f1be40af92c703aa14da35dc77d139119be4e883e113950e0635980130f423a341de839d07011986764844514d50e063d086b30026022c74683bd27fa1e8c48e88b711c60f141c0841d1e5a2ea421ccef317350f1648d891d173a2f241a78baa87031e8400986b31d363a341de93fd0f46248c476870106620e045d482190cc10e0600986b30f423a341de8e9b27fa1e8c49188ed0e020cc4311808b078a1144971866f0cd63a8435d8e6112e2380409d838113c2151498943c58d66120c244852f05360a5401f8e6b1c82244c6dc433186ca1c9c16b8245067e53d47208e6b1d5200f41988e5110da097498d408b81161104960801302121ab44e6408b811604245b980130f4624744718b1116262c3c8a38f2d083a03243d1891d11c62c3c8c982271e5a248c3fc88f90f422a3421c841d162208445829459162a0be6375833f0d662af2045c1090026022c3568441061e1fc4105d2c10ca9022e08480130416276c045813705f2276c009810904161954045c5cf16e61e8c48e88e312361e841e28a9f077a26cc045841d1e5a1be44f4408b8f46246c4608879123a23e40458aaf179227a45df834902763c6c9e88df107ca2ed4aed86b312da467c5e6408b8b9e1e8c48d89230ff2247447c88e3232618847969081044e00f4108808b13224f6c9c7499193a22a9409d94591be21acc55a408b956227ac4c8808a93672eac5d48aa90c463cb44d9938e93b7082c4ed89dd826e10a24edcbad13da173c3d08a9f078a0ef437c49d9883a0322105c10916e6004c3d189230ff2247447c88e30f42574c1218e25077a3a346f686b30a4639b44ed820b13d627a44ec89de93b72eac5d48b8513b3188cae149cd8fe2195412696208fe3110457693f5052a3a3237fce3923ad115631186ff08aa19aa380c6230e021fc24deceab058248124dbca4507c22aa24d2c7e12b2925d683f91dd016925c60ae815f004202dc1674037818200da4aec6ad1c9d185e3f1861687df0fbc79f49438ba23b3a15dc7e90575242e3598fe8912f171486a46c78f7a1b1a449c7e123fd220e057947890af039481643eb80460faa428c7e32c1920f603e8c06901f0f2cad647ef8ab626da3f6d1fb0dad138e04884e28eab015c89546af8056428234ac0cb12150b461839526806f00dc16845998abe250a2a7c03120bd116e0e28f4c810f072c0434421973e27b495f8bac882b1e841de83e380263a321e2d2c72b49)) (q (ReplayFast.packedGroup 6 0x136c2b79313083a46c45d540b18dde1e143d1891d116e3bcc2a2841d236207041a480b126262e320e0c5450f0a1e8c49288dd03822ac42ea93131556152c10740b18dde46c43c287a3124a23741a483dd1caa4c4c30e8b4f21b6152c5e980b1176d109649288dd123a232c5ca8aa707ba2d142a58b970baa53a21a7c123022a1954061c6ef220d02d630980b500261e143d1891d11f2238c5cc8ba7177e50042a286211e5a464c5c48e39083a089c5a58211043102d63c28613016a004c3d1891b123a030c09b86551dea19441a78b4707be2912061c7a3123a23e4159809b0de22e6c5d48545215502d633580130f0a184c3d1892511ba248c3fc891d116e22a40228163016a0d943308b9b17523bd45c581c11de6151416b84250bb617545da85c50a9601545a68bcd1c72535428b954501861312330c78508af1e8c48e88e308ad154e5c2939d172902d600987850f46249446e891d11962a3c05a8ba91716576c2a58552816b1e143d1892511ba247445b88e30c42464c05a836b07ba39543308b95168a15342a58b968cd7011408a81230242041c00987850c261e8c48e88b711c62a3c79b8f2d232602d420e822707ba01e4330861782121a8470c86168cc31e8c48e88b7280244345c24617804e04245a28a592806042a309c785008a004c2f245ff8baa56722f2d2bb27c2107478388e311963cb4a4490cf17162efc5d48553a34a2ed229bc5c726ce43dc3fe843b0a5a156cac2861b035a3b8426f45238dde5342107c349041d11563ac90aa884314bc59e43a78c0e3be40e28840873b0fac0cc89b48737178488a4331825a0474857430f8ed649da16dd0931af6229205acaa9154a4d1c55340b3ab2e02a2022c0b31626011405a806706620e6c187824d05b50c3e059830f0cb60864587430f861e0e6e05980b506620e6c32d80b506620e6c059821925ba2c3a1cdc77d24c90cc605981d507360c3e18780b3016a019c009824504ae2c54588878120fe0cc4157917a873702cc0ea845501690cc65838b0f28022c12187c4210169075609b865a816b02cc05a8103874e2a3205ac0450166004c54689d306620f9c0098b150f52249446e89230ff2247447c88b712ce258c16b8b0d016a2c1c087857726c64be42b8830f083a089c3ac8211160902d600987a9124a237449187f9161a2c544b3896305ae0c3c80b8b048167040c05a804501660e6c5e592c500ce093416d89dc8167040c05a8bd70f0a07540598257179502ce0338bd1048a004c3d1891d11c656dc20e80c9173e50045c780a90166424a0eac0b500261e841de8ab3073a07545e5439d816a27b400987850f4624744398045073a2e7c087932f28024c7c5dc8b8f044e17c48f88fb701510e7608180b517ae27b400987850f46247447180450ef6155c1ce91971c42217c08e841d2b6e3e0c5e8879b27850e765e182d717ae266c4cb80130f0a1e8c49288dd12461fe41879017171d0c3e95385172a8a53540e2873725b20c34adf4103861e02d408185230d4e0e72291cbcb07370864214430f820602d49624103816a27b402287850206019c559859d173e4cbc7c1942d1771040e05a87a102062f2c19f80130f0a1e8c48e88e317a2187c187824501522e3c9ce864513b22e7a187c7a12aca0be216fcb8309222e5a16dc7970b9640ac49587e30bce2c7c05c8522816b004c3c282df0f46248c3fc891d016a01141cd8067061e095c1f382da8a47140c7fc86170a3a3b9a16dc013026e1e140a586512c2a188c37b928b20fe1ccc24782db14c228f452385471c710e6e3d083bd0026075405a42df816a1b9c353839b0f4202d45ad81038d4e092441d823305f102d60818045016a0f9c77a420f869a2a6a05ac103043202d4022858500260b7c1b280670c421e14b0a814b0f46249c56489ad124623b43fc820e872f179c44686b30a72184a05ac103016a01141cb84710a4622343f08ef5205624ac2f386bb06521cec8ef452384321e140099401091911c63f095ce872f040c54743318f420ef44a2420f807a1bdc83f89110cd608141078f9082070cc405a80450206019c5e4839708aa2f321cbd28b12ea123c5c58a61072d1156122833f29ea1bac02a86b3060606c4a1790d902520dea081c0130f0a1e8c48e88f9116e21cc4f4856b155e0d24087836d2312040caed8227176a4dd420e8f050b8a157c2f88a2303321fcc3ac821128b64cec9fc43318662019c02280b50b0a004c122878508721e8c4938455159110e631087850f46500448e892311c623e44768f2d083a08445c88b8d23ae1bdc945866b1c72151c45043318026011405a87850f4624744719193044e3cb420e88f9116e50043108211154a277c087918907ba2e1ca168b42816b10e405a8b9b0432194202ac7e100a902d600980b500ce10e41984455923a23e44918245067e53d437586b3055e3aa48ce906f054a0a9c37a8401256e11dc72889351d390cc6122878517362e7431087a3123a248c47188f911da1fe47968701083a08445c1833128b22e82198c6b3066110e605a84218d46011220ac7e124010f6e3b6895908c2299205aca8f002602d41ed43e78b9647aa1edc7a1077a2e6c3c287a3123a238c5539193044e0f740b081098f422e748eb82f9174102d602280130f420ef474685570b9e431c81e811d08e2) (q (ReplayFast.packedGroup 6 0x18841468f2c81630acc26280b08567017c586801300be195405880450f52249446e89230ff2058c3d0896312ce2c1414886131629019e0338b7284a72bfc58090bd15f902c602f804500262c1458790bd160e3c7c9fe85e480bf017c262825280bf017c05892c484a702c45e5805f043202c402f8428841f16fc7f041098b7e29a202fc1090b9647ac02f4117a36648e2084c0b1008a017c78f8b9f04a62f5c4cd89970f0a058c0098bc30f46247449189250ff223741488b8f0de2026c992875902122f2c08b80b10026094c5eb804500be3c7c5cf8bc30f0a1e8c49187f902c6265c4cd892511ba0a445c786f101364c942a38bb9123621e4107410991c6438408486468523145caa294d5254e1cdc96c830d038a3d3a02fc0b10f0a01140098bad05222f0c0fc82b32226041c09287a500be2e7a159c0b1175a0a445e1870101622e3c5d6829117861e1402280131796061ca008b9e852302c41298bd71336265c3c2804502c6004c3d18923124a1fe446e8291171e1bc404d9599173e52240224291a9aa145c9539545038a1cdc2ec830d1e9d094e02294d9016201141298f1f173e1bac3c2801317861e8c48e88e305222e3c04d8421264a2f2c3ac8547177217c48f888990152089c32342918f0a02c43d08013008a094c78f8b9f28022f2c28c861284a702c40228bad29b21bac058878500262f0c3d18253171e026c4d29599173d094e3c280b100261e8c48e88b7134a2e7c85e8ef3179610749064123a31249440838618816b17248f540b18162011414880b481630acc05a80b1008a048c12981f920a61774a3983b723f9094e15980450cc202d208bc253024e045ca7e843701d1094e12986f106f610e43b8942a8873094c1bd953f0ee245d2159c0451cca02d20e0c3570d71042620e8522816b02c408480b50ba2518402241098caa02d408492530381083ea16820f056507062928013016202d421c8109089a444441d81c08a4b02d42e880b1021243f40cb80c2889b44445d08975071320ec5ce4109816a02c402285d128c2011405880b500260422159c5ef0f2e157c8f8859b1d8204d41c483e520d654bc3928323237d04263c287a5123a23e44718109056650b4226862115920a361469192889b1bc45df9337176907063c287a512361bc40e08975176e4cdc5e042b38f0a1e9448e88f90566576a084cf1f02122e6a21cc439016a011430b8654887310e4022844d016910e60098045016202d43c28f1f0c2e10e437487a5123a14945df8bb5266e2e6a292c8e322523cb2171c09b0ba21ba43cb917f111a0b8c5b8833f0a96254c29291bf2be2267410a82da887317c48f888990152089c3c287a5123a238c43988b711f2464c5578b9b2bb6564c21c45dda092177481889b08e031bbc2f6c77929a107065d08ab5177607045e940b58162011448180b48213188475c8227159210748d0810885f31f843ec41c18c46151c9c740b5808a02d41488655016a011417c81230381111e5c19251170d0be63c280130f46249446e891d11f2246c05a80b1008a0be4223820f0bda19ac2a387f70c4620ec52646ff87ba2d0a335d297155517b61f580c2888f02c405a84470089152e44c94090179111e96086ad088a10cc3d78d6485f33c7c5cc8aa707ba2d1417c854b05be1bbc41d8b9d0c464a2c35e8ba10dea1a94aa742f99e3e111a05ac045016a198433580b58caa02c402280130dfe058c3c287a3124a237449187f905f22efc4c7898b17362e2c55795db0bda2f34aa294d50a2e453496c80b48bdb0d243c287a3124a237448e88f9116e21cc3758439020e152c5da854726264dcc5e444398dd64c7c2b89189044e150c3ac8bb50be23c143f985ed091e22648ca86c085f31e142c287a11592249c20e82272342042417c843882132a9c1ee81088dff011478f80b08df7188475c8227159210743d2891d11f20842330c0130cc23bd235cc76d1f4a203c3eb466b9cca011230bc1f90d71184e352871289b73ea432a411386a2044a226c6a5087a14bc85b4187824a061a088c4db022108fe11f953e874f18847a3434f804a0cfc71586eb2bf102c605880450f0a004c3d2891d116e0d3c22683a68a47089c059444d8b9607e43098779020e048c8868aa907c2148c52243a7874e172c0fc8613088f048c08a80c327190e9e2e581f9213204940dd81b528224464226844702fe3aac01f94810f5d0d3e05885cb008a07e400987850f4a247447188cb069e0e9c30987850f4a247447c88b711c6041c0918f37221a1884796919308462e1414689b6874f004c02280b10f0a1e9448e88e311960d3c5cd87850f4a247447191931e5a10742e581f9074e184e0da911925310e9e113812102460454553938d07ba01e430b434f8b9607e484c812521c6150c0dd81b52822062420e8f2d176a3acc2d58b8b0ba613644d840b58df6033c1d340b1816a184c0588b99174e151400987850f46247445b8ef3221a1074083834f038204dc1bbc37714910d3e0098aad0caa0d24377931323622f02058c0b50162004c3c287a3124a2374022834f0cd60a4432a466b967a42a488940b1816a184c022834f016213161488044884b2d241ef8a468383094ca9690dd0ee20d5c8de931c8163004c3c287a3124a237448e88b70caa1bbc21280b115520d241ee8b470a96) (ReplayFast.packedGroup 6 0x1df434587a9157a247448d8925130620c41fe92bd16e604442a9896b2296187c7bc8b0712f21fdc172822f045204ec9b48351229a05bc06887548dbb11743be94d106aa270c2e589590fc62ed45cd8547108243641258a95286e06240ca8a1f1d124af45b99075119a16ac2d785d3091e26441f991172ae21c7436e4841820e2b242b888bd124a1e9c3d4884123c52b26095811b1d120dcc1aa877d0f2a1c64528841326120a2c33b419f8bc216fc0cf8fa293233a941e949598dc63d0a22ec45d0e121f8436f8d7507e60fd44ac899094ef35d41fa83f30e121b7c3f089919dce58044c8495988ba1b2486c8d7507ea1b7c384954302363a2428c86d50596260c2548a77225d1b2614b828f1acd11761aa877d1386440c36495c11dce365c42a822708ba041c50b92bd152e25645644a978c6e1e5438c841326120a0433b4959952e4ff4088868b22962c1c4f086f917291b264ac90d9044e2a54564895921b224fc54a8297052a1b224f5c19528311b2686c822706aa440c2c386c91ef21a2c5ce8bb713d62f043d490bd0a8e2e3437185d1264a5064ad281a50bc91b261aa910321b2092c11d85870efa2ed45df8b0f13d23ab43c290751236236446093d117521e5c95e92ef143e06541ec94190da6363c36487b70ba2546ca928b8a927f092c11d893e95932f347bc8bd292b30d543be8107025e046c0958e8915622564561cba1162a463c5dd49598efa0d54095811b1d122ac40978373020e2564345877d06aa04ac08d8e89156204bc1b9810722061ea448e891b116e23045038abd13064af40888571160e27845cc8b9727a22e5255ed56d05960a0c14583d9034e3652503ca29148e463c521495986aa1df450388bd124a1e9c3d48eaf0f0a210459289590c312ac64b081992aba1dd254bd3fd179a2ea45cd854522961a0c3448bc908c64fda54ac29704fa389a549c547245d2a4634d87070c625122541c7e90d6614e43a592b709161844a8e850b1f7926ae8c4857708462f924b5c7a7123a22dc5ce89ab231225aa534cfbd0e950b3e05b82cf29c1299620e80b294a7032484d843108863c9a4f6c4231719214e42989ad1efa30c43438c2c92d7108c5f1410b8c6a042a025c37b06b20d5c2e889ed0096009c2a4c0730a9124feb0580c88f37111c4f189e9268e2782316c7bd127d148e31886a10f3611a44b5867d0a4609f4144862d087e121c26780528c5b1df44a2862c94a325644c14a4f8d422a4a4acc63112b1292e6c881b494631b94a5f404b86b20d5c3b88523094a012a4acc26f2ad919864ac8a128bcb19842f28d54809728c4025898c9447288c5294a399ba20d1251bc4131dca4252519d5370b71027604e898c93bf27a44f089ef13be10844f54a3186b226344a29437013b027405581a094470f7c5aa4a1982961a2caf14a17833217142b284ad0b7914462548510940f2e6c8c48bb493f329dc00c8023004a499c36f86370daa146425689f9220a091419f82bf114209e415249f9813a0b346e480b72bba27e2313c2450c4d106e3b9841a93ff1a148b049f9834226346fe81b693ef104442a49f390aa18dc4f6c2d310e527760178e728e27122c38982ac8b6b18dc2da475d8c661d724edc31d06892766164887293a739dc15549cd881e12124d9cc0d181246ec6018c110a2e2f7a25ec4bd055926b6a268c10933b0394801425d855a097415449978ed216d2291c6e3204a148c36a4991a7b21d1a0cfc5bf033d262e29686e31da125d623085a092e31a14509495d941e10844fd40e19d56038222ec45d02b125665a0813b184d10363b6840c8df702b437d494586aa299416988ea8b6b1b7c2da86d4926b02dc0558344922736447f783d4920727f44fd8a0b141e27d49868a1291db1e5c38e942491d71dc44398a649143118c35094ca91371db43b981e52b65120e57b8486853310bc7d5829925c6117ca8a84de8533120c14c848490e7128c812486b8c6e1b7239dc73b17e5218e255905085f32fd46228c4905f2304242fc4231821214e3458689180a3df461548418d123ab4598480f98222d046228b81186e312462587f18f120f2239dcc0f188e10846214737a5c6102c254854109051c4e281916a8e031db43b98f7e8df70bec18186e52a3111ae6e9846b1afd19866e5816b02d2370a32bc92b0a062c7a316c6310c333b64aeb80268c2f04dc16590888c27195c8c8862f0c5a260a2f2cd691abd12f633882a2893313ac25e84988bbb128c07445d9895202f2292d20f2bed148e19182cc8a333a2436b44db93f2281c4ff8f1313e50e1e3be810706e20e1a262d1c32325115e2c48e8088371dc420d444d97f604ec590443981ca150221bc31d0e4910a67408e4b0cca3a52210c68505f3187c9ae42b38f3239fa146c6ad088258b20eac8eb0f49061e054917b062e546205ac0a9237e424c452821500a2102c9208f110fce4c1a058c79905f1017e5c484231731011602f8b13016a017c08180450dde1de4a6880b0816b13140224067864e1f5a022c0450162240c02f8b0f016a0114009806708ad02d6009805f0162061c0ea8b0f02061bec05a93fc83ab0f9c0ea891d27fa1e920eacb0f11c62c14a5c8b06830f01140588f1f030d02c6058805f008a39940ea40b1851a136c058428d8162017c00987a9123a23e44718b0f0caa)))) (q (q (ReplayFast.packedGroup 6 0x23638c940b06f654fc3b9808d125e17d46ff91d5222e1edc2dc400b809654c4022824500160a1c1ba91b506ae097409380e90bba23ac11482ef088e10bc20d847509bd08a612e828700f208a212ec25d00150a1e00583b704bb1df40259531008a1b947a1824500b3024c04d80a922f60cdc16180591306128c217894c80b3174472f92588017012ca9880450dca09143be80591dce0df4a68800b0e121acc4fc400b8016012ca98824500b20dd48da812b137e0f6a114c04b2a62011412283811461002e02595310efa011437294d1048a01641ba877106fa12a48da8a2d020e0d5c3b9822916e6002c12e80770e6e1b5438f80bd045e1e844298e8c8017012ca98877d008a1b94a688059048a0dd43b8837d09520b5c1b2800b22d60a1c14f8d711c8a38ec743915f005e548ca80400b809654c43be80450dca534402c824506ea1dc41be84a90ee63b9c1818a31011e3aa415f8541017a0a8c117847f08f2106c8b7800a888f01e412e4059809654c4022824500b2052e1aa90d92186069caa34059809654c4022805900aa1c2419f86b32bb901660259531008a09143be805902960dc4095811b257a3a244c192fb05864814174c2831461052e02c83b7009654c43be80450dca5344122837b0ee20d640a5829b053a0cdc19e8599056b1b9415a82ef0fda1b6c2cf8482856b26343db88ed1f6e3c949eb414b809609141bd87710ee654c43cb877d008a1b94a6883031462023c04a82bf2a7e12a405e85f90295080e2fc87730f2e052e230859b11360e8cad24059809654c402282290d6e091416b836500b20dc4966814b05360a7414182b51afe3944720915f1096213443088010412356473091631b71052e0259531008a1b94095811b1d1209143be8303146206b404781b1034e0b0c15f90c5130611748f984a90af21b5202cc04b2a6201141db8229048a0dec3b9877106b2057402c829b053a0cdc19e814b0b8a08bc05e84ab0be616da0a5c0450dca052c3f686db25c612220a5c2d705de0ad4235894880b3012ca9883b7048a0dec1ac815d0ee21dcc3be80450dca534411483031462023c04a8ea9057e54fc1fe84a90a8202f40de822f02961cdc15a80399ca201647208e011ba639ac7518ea104060c2401c80ed01a6020451a422f8bea2baa0a5c2a10452012c1229531008a1b94181808f0efa53441bd8771012a54fc2548541076e0d641a3855116e61e9c49288dd1236248c3fc891d116e238c1178ba1179a0ba4885814a845f1a0c5b98045088e121497186d50dea154caa28b8b045e2e0a2a9cbbf1782017cadb444782ba10742238d530f35111e0f48447022253542b78b98895312a438e86d48aa32a7c025445d8f821f0c3e286d503ce17621d1c7b727ad0d4e6a68dc51ac6059c6ea4229809654c48f780448097012ca41804b049a088e8478044823f103c92440d18f9a4a3c36a404b81a21acc08f801b00963a320cfce892baa009a08fc0d1008a1c2436f811f05a6117208fc0d1008a08a4384835106a608ec3be8223033e1da42da811f14d90d4e3f087090efa43c41a98a6d1f921da42d887d486a71b7c8ab86b3285d08a6068804500963b9c8c28374833f1b7c3f08709033e088c3a687691b9229b20cfc2231d8a265a0b7c6b31acd052e5f78c21268e302a098c5fb0f610346068835300960ebc1ba81310f3a09d49c483a303c205ccafa413181a20d4c025837504760ebc3be813129a6051e3cc89af27960fc495e8146826303441a9804b06ea089c00d92f311c6052caf18ffd2c290346022877d02de0d540258855257a3b9c54b8b732b8208ec098824b033e365c083822701a21e84429822917364e445da42298f4e2474471910f12d505be098804b0efa007c11441318096011422e813113e605ba246c7950e3218c424688550d020094208886b1e023faa246c6310e321e5436589930dae40749f74377966a1a2459842b5856a38a2020cb75008104c6025801e823f1acc36f87e10e12359c3a38dc9004a3b12064c5570efa0dc408f813106ed012e02583ad008a03242468a950aa1123602580c9091a0eb4022845d083a578c8ec96148a47032409784311582287c1bd448daba6012a212cb6d21fd0dde74492fa81a301143be895908b9012e1d6804501a2012c3648377008a1b7c3f0877d1c46088c3b6877f0f2e0dec0838111140e1e9c48e88b707be15c45a242238fc21c2411187d486ef11c402543518d66533a169c6b312f908be5c68b870d0e187c549404b875a0114068804b0efa08a6022814b2bc619444ac91d10919012e1d6804501a20edc114814b14320ddcaf1865b0ca21ea43c292e5123a246c492841d116e230446e822f07be0d344e5804b084a281c9e88a93020e291430f85232c29012e3718f532af64bfc169876b0ede159c1c38a1f009508be972841d075a196c02286e3076e275c51e822f084a46242a393d1020e42ac5a38523012e58544a294a11ef108be37184a51dfa4d7c289961525060b947bc4229875a0114068816f9432578c32890bd0919034622e80d10dbe1aea068c45d1e0611742e5877d12b20d5436e80d121b2089c1258a95286e065450f92bd16e63de43d3896b123a238c45b8b9d239627b42b740d18dba1df422e89591592041c1db89df1586041c503812b02363a24564837306aa) (ReplayFast.packedGroup 6 0x2740ae8055013a00e41b880e11386046c09581a1026e3a240af87e10dbe359c8a1870929be0d0c7ab874682bf038404e803900160ee40d0837302ba04bc094415da50e08cc09b409d81c200e4095812f075a4b341b88373020e06841db83b900161df42fe85cb29a2027411992630dca05742f0899882bb05740af8bf5184e30dc6088c4b092244348bb93ae82bf057c4ae89f482bf1cec310815f135622ec45f88e7115a23d43fc8833032630cc5f8882909224d7426187290d79064e21086852b6e3ff48e08be52616244401e84930c75057e5ff844d17be303424886850dee37ec93d8e04813b172c04e853915061c5c24d415d98122fb460f8c43187e30bc248910d0c4622ec45a88f511921b049d19434813b002c1dc8039025e0274094c107024d0276070803906e6068494392dd013a17844b092a9227249f470e409d80720dcc0d080e10c261074097928725ba0eb49668107076e0ee400593bf02ba2f545c98bbd17b204a404e415d97ea31243308a8b186e304462585770922188c45d8ddf115a23d4a1e41299176124491d40e1807204bc1b9810703420ee400580e904660156093833f00a902765d8910d174500e60d083ad076e0ee4005809d048a08cc86c837b0ee60d640ae815f0a4602dc4818bdb007206c41178e011ba611ac97381651c5902de19f86eb29ea359ca1781288073002c1d683b9076e057c04e824506f60d64291834721b206841198bcf06a605743b68bdb036238046e981651c5a106c00583ad07720edc0d0809d048a08cc1bd835902ba057c86c83570ee21db43b9895701c23cd43db93f9037202dc05581bd012a09e42a094ef20060ff439b829b007206060d88bda82bf0274122837b06b21db43b990d9075a0ee4005877d24ca534437295d3030102761db809d02be03a41aa858682bf02741d6819321b2057c1bd4193813a17843f3877d29a217140d0823b049a092c1478fa314661bcc0c98827255d057e2f087e70ee61db414f409d83420eb41db83b900160274143824d04960a541b7815f01d204dc4e186c9127e240c6a98957133a07fa1a9c9d513ea283c4fe89fb0f12187c49d40e192ae3b4c208409d83421f8c2e5809d06aa43644e1823b051e038490b853925621d2c1e987d3104d03861dc809d21b2093407085cb049650dc0ca8a1f051e0a5411d83b70a4a0d541d6877d29a21f8c0d0800b0de60e8c82993a110ee174c22e848706a628da22ec3ad0fc602742e590d9049650dc0ca8a1f0efa534412686f300160ee41db81a101c20e8c82993a110ee174c1478295047614941aa912706a71f344f885e506a62d046138c37118630421a9c3531c3e1cbc6df8d5087470d544e181fb07460fcc05e8eb10e3a117c2f4851087470d544e1877d29a2172c3f1908913220b242f48fb881c3172c04e90d9049650dc0ca8522813b172c0d083a3047609341258295286e027401180e1089e3fd21d1c5cb03420dec3b683591b062634a1b9457007e00647fa406784f2559c033437d8a5621da1bacec50e8d09763b48a6c824f049c5ed41b1979e1a145ea41a1834206c414b829d04ba015602a86eb226d09761ba81a1077206c41b88139020e1a0c005825c86eb095c0d8425f8bd60fea0d8c6b30361080e7f6889d01ea409c05b80b92b5107063f1902b0bce195c28e88768363002c0d883b9038204dc51141c183621df4a6886ad0de506860d8829721b206843f0837529ea07041bd41a1852e43640d8829d075a0edc1dc800b06ea0dec3b9876d06ae0d6412f8181040605642cd85ef0bf211740d081b50f7a1edc35c94be8407002c1d683b9076e06c414b90d906ea0dec3b9876d06b2097c0c082a1053a1df410185c5045e4fe41d1890306fa07fc0d286fa8747095c1ba420388360df45098a0313ea27f450094b727ca28420c0c7e30b960604101829f243a06d420885d308f20e8c5ec8b1716aa2f545c98bb1177a1fc45d1447997ea203c61343a398122fb46178c43187e4d64a84425f852e0dec1ab90d9053a18b4a5f8ac10d721edc12f4159ab4a3dc41d1815888bb1db43b98f6b1e6a166c2fc895103fe1edc056844787f6572a20dc9571e6a3b4c20887b727f202dca0b95a888233fe41c0c1d70fb10df60ae8d5286eb0a5c143d0d901d1080e58f902b0bce02e47fd41b185420a7414b83ad0efa0a1c3728a312a3e0b0c15f94d1011e02541018371035a06c40d3811b130601548628e89257a12a42a092cd08ba104c4e642038d660ee414e8297050e002c1d6837b0ee628c415f951f011e1b943b880952a7e12a405e822f06b21db43be94d105421a0c1db852306ea080c5ea815d1206354c0eb8ed30fba1bd45ed8bcf17262e8c2118dc7136623a49ac91a686eb47bc14342f98fc243c214fc7e303024b52143c6b300160ee4341829701d2436408383552136423c12ec12705f108a69e88bc6824f2f3c5ea8b9308422e8a074c3b90133002c511408d88861fea025c6d70db218dc257400b80960234a9880450dca002c9af80e913ee4fda046c04b2a620114005871923ea18c43ca86e5048a1df4046926701d2389c1418303013254fc07c802681d31a84005408d809654c402286e500164d7c3ca8e49048a1a8471393f70a0a408c2088047808e0a0ca8f40478e3247d431887950efa02341b880472aa1)) (q (ReplayFast.packedGroup 6 0xe63c4878b1845007634188b10025002e01c800b06aa00741d6879d04ea4e24795903501ea05cc1d78842803b002c1aa80390efa007422c8047048a042c4c190d8808f1df401c800b06aa007422c88551386011c86c954314a253e44c181370e360b1c81585e7125a1f8ca68851d079e477c8c184a121c9011e005885506aa00e450f8a9521e5007601c879500160d543be801d29f204ac4e18047137606642e28ab12aa20fcc11d810b026e127472d40478efa002c01c879506aa0074a7c8775023604bc08f85690826011c88286a1298e1222023c0630016011c09b406380160d5401c877d15922a5c77340478efa002c1aa80390f2a47cc01289c3029e1f8ca68853500c6093454b804680c7002c1aa80390f2a1f8c29a877d29a2053c4e18ee7021a2b24023ceef0de6069c25084de803b00e43ca800b06aa1df46cb90d90476091454a829704fa3bc40ca8a1f224e104c8f9875c801700e4023800b003a081c01c400b8016018c01c801d01324414206885480c700e400e877d00c60dc422c811b0256260c1378a4e80ef1744a294063807200740318099048a0dec3b8835902b21a84234870128924a242fb85f90e460a0c1068e6280c70f9c00ec039003a011e1dc869e803b02dc01c879500c6011c00e877d10aa009401180190c661594aa88127045e02641228089030e1a8445084630c4a1c8438980770179022638c86e5033d002e0058e651445018e005812900c6007401c800b10aa0224511883b0c7e051a044c0390e321234450910480c7007400f4047816e011c3f191ed0131011e01c801d00160264122883b00b2011c516814680b31f8c38c940b14ea018c15f825e808f1f8c49687950111007601c800b0efa1e5400e8119008e2f3ca478ba301320914378809b015245ec02c81871f0e0a7414182af17b2150c3b78017004a08fc33c8621020e1bd48a486be808f002c00e877d29a21bc4511401d875a00e4005801d068e0d641b7852317462e4c04c883b008e2f3c5ec84230c422c5ca5a8bb0803b00e41d6879500161df404c82451076011c09c837b179e2f645d1812b023629643ba838711761a8447a80c12aa209bc902881f0039051e5e780c1962e2e4c5d88b55177a2f645d1878b0791011e01c83ad0f2a1b9438c940b0182415c3509517095612b402341278f2a1a6c6cc887f0e1e407433c40c18d42408a044c5e10b7e10649119558807352340448039206a0eb4a9883550efa440c0a3885481273ef4936403980721df49d6808906aa00e43be80c10f2e174488189c3024e09149b58093013602a48bd910521b2551c6cf83371f6e0b043818203011629747724127807217440608089024e47ac09b412786aa440c2e8877d0dc6256495e8ebf024e287c80489ea824f4364aa1811b1306185c16587c90a3103060448355007217444e180c1048a4dac04d80a922f6367c7db82c10a420b6a060c0890182002c0938219179d049e04483550efa00e44ac89c3024e092c0a9811b20123a240a5415381121df401c89590ba20d5488181270496270ca0c81951d12287c0a5c9d90531049e1aa9103024e002c3be90d92a86041c08d8e8915622e8c5de93590ae222d446089f1162e08a45d8412786aa294a060c3790071022601c84b900160d94238812701320b5c12286270de2026c05480170c7e0a6c14e828317b629ac0d88e511c8235fc6dc915f006a03049ab8088824f00e43be8959013201661228e6500b103a68f984e480ab0d0c15d4039a91a00e402a8355220a3b9c1268d970efa03a426b8ef1026e06a4a6890c90de503a602a80391dce365c005824d020e5704093877d0dbe272453b40b7aa62026202ad48d007203a48da812b220a091451680b71cca54c4005825707b60152094d531144502de88286b3016d03a6005948d14450386192858e8193217c5fa40758f322144a718fbd017a14fc03a409d8a121f5202acbdb179e2f545c98bb1261a2e8a01cc77d075a0edc0d080390f2e027412280c900aa0d5486c89132a8603840748e6713064ce420985a12a7a17dc04583f309e103a64e1879705820f641e981a707e60bec1808283067a3edc3da92050116352a02ac0c9075a00e43cb83b700aa17bc53093430e21015600583b9013a09141d681a104662a7c02a40e1a4ca0702064c09d048a052c04e80390efa03a4070809d0dca091401c83ad076e1df41bd83590b8a53440ac85f110c63edc06440e1813a00e43be80e101d30dc495e8371048a04ac08d89831d120b0c174822481c302743728245007206841d683b70efa0dec3b88359016e53440ac80c905360ad2064c24506f61dcc3cb8a312a3e0afc0478095011625d4a9f409d81d200e4a1680e906aa00e41d6809d138604dc064892b0bce209a064c1c1026d02760748355007206843be92bd013a22342579142813b002c1dc81a1007202741b980c9250e04a204ec0e906aa0eb401c879721b208ec04e82cf026e1f8c81585e70382147429a837c813b027407490d9052a092c126823b06aa00e43cb81a1076e1df495e92ef143e113c0a980e1032a4fe41ec87bd0f6e363c369951b0b221222070c76f0f2e24ac81585e70d9e13842cd409d81d224fc86c4055979e2c5c5ea8b9317462d545de84230c3e1e241a682b0807306841dc800b0072041c1b9812f01c2) (q (ReplayFast.packedGroup 6 0x8ca1edc767139101ce1f8929280a702541238073088604b402941978b9621ea00ac015032e0454a1b43c58dc645b41be86e3086a128ca7343318fc25732031c06306a20112152c5d1012e4b42089c5d1012e4b3a031c0630f42002c08983bd1a3225640224219832a0f62089c06303f21f8c20340638226011410c80450016018c198811301361a2c2e883c5048e3cc44ab82a52be50f16022800b00c61a2c089809b2a8e57ca198c0450016018c089868b0d0629c431883c501520cc41418e26878b026c11c95f31fa638dc19b83da866301e404d917b01521eb419882c307b622944a68521102e10bc21f83c487b7026c24f84a312a63edc1e483c5944a009a1dcc00b292904a625180268227002c031868b2929018e089806301361e841de8045025212947d988a508f63a3210cc29f0ba210ec3fe936702c204b48bd82c31d5504a608980630f420ef402285d1025210ec4a684a30432058611c82472bca38aa094c7a10f52044c031809b077a011437185d102c2086411382471e62255c15281291ef2251c553959b15cd0a961628fd3059e454ca1342199d1a026c16b84b92b4238ec6d98d71006a3e2a031c0630f42044c1de80450f5224744718161292a10240a891e708760864096854884331b8c82182190ede15742ad827387b61f241be42198dc610ec20690430ef6174492b811d1d1228e41ed871f0f921f049f5837d06c2128c13c82a480c7011403187a102261ea449288dd123a232c45b83bd008a1b8c2e8840920c2040c9c6878521c2107410c8aab0a8e4624ace9325020e175404b8aa90836104ca01837d2832445c3e481950a3108661f0844d25f2043c4e5412981360f7496d929b278a2d22089d48902c601e4089812905ae026c4a48297078904a6022812900c7102437185d100c64acc1dc4129808a102410c81291ef2054210cc6e30ba218c435087950e32389c282827312a60f2410c83da825310243d4892511ba2474465891b008a1b8c8308103271a05443c290e1089a187c20e8aab081a151cace87f7215617541a380971552270c20980c11aca18e4094411380f2058c25c811305ae026c6b8806b1b65044e02284210812018c08982270f520114371863d1ef2251c830938d02a21d643508e27264a09bc4a540638332018a089c1131c7a3de43508150822701e43d4891d116e246c0b18e8d1ae21a84017806f02064e340a888010f0a187c410844d1556151c8c481130fed11363d4891d116e0f841b59189148d1086204841b9a32250a20cc5c50fce3e8a209c4a3085e18dca3a4411883a4b92206c5311e5d10168c48ad28433065410c43fd8dc6127c28194e6813b368404e43eba6763ca47c243dba4ce44b4165802687930484a5742a585460a9423f848109b90ee625287f282531b8c89686d5245204a21dbc0f513690ebe372810d131a0bcc36d86d70a12304a1d6c92511ba248c3fc891d1152420c148437d86fa3c421d1c5cf03323f6c09694410ff50e7644e926903690e1e23d857a87073adc8e943518e120d421bec2cb284d0dee469870486f31b7c384897c86b31f841ac423f8ede08fa1b7c7e306dd0dde384892a86e31e0ca00436f90a21e6406087d523f217a4afd43598dbe45ca1abc4230ae90d563cc950a80b3392402c435380360dda198c07927e50ba636380f885a31f8c87c42cf8c6e21ca14fc55b130d0a66343949a850f002c9ea42658ef614ea111c5d109c5080e1b1961c83271e647e8418f9d2216720afc0cb05a1052e42888a2822f17141ce410d9c6e0e0c25740bf91c6108c08b4099813220ec11180990f3a4d6c314865d06fe057c086869304ea4f7c33e8473054e276c05f8e411ca209946bf4099859e0264220820281330b3c04c92c0820b17dc7db4099820a002c0c7829f088a088c3cc815f059e1ea484786ad27c610cc3778a570f5e052c48e88b7083a57cc8578f87010612d44548e411d420a640c982870992145c04c849117f90a660aa908728de3b5c23985f90531063e16786ef04464f2c0ca9106820b0b3c1118f171d761dc498786a526da1bbc3f096332036101405b89c3031e04120a5c77907d6052a167c29f0016423c32a412b8256253a15ac00b0ca90ac604a8e34853f172c3f1921d211e0704111800b0fc6095c20442999f6e2d7a143d2510aee3bcc1b58ad284bf177c25589008327064c12ec3dd1549095e3cc835b049b0fc48fc937b2b95092e37a9310848b15148e3423f8b661b520edc76f066215fa0dfc1db037d08ee3da91068467173c00a812d131908be4aa9505074108a622284331e2108960058408843304540da420f8596286a103c6e10bd9080e2e7931d066246020e0c6e70ef227220b9c9230ff224744548172836317d484f41a98e1241ea0d0c2c50fd9067e3bc820e83272d5c7798b58830f077c05e417391fa551424786f51b6d057e34192870025057636f87070d3225f20acc0ab28f9054e0479322829f0b0c3f6414ba15e55420a3c67124b504e63ba82251d5504ae05594048253127c05e4127ab92464a08fc6eb0fa21f4c8a7411b858a09749d2411997262f642488bbc821717140cb8e5881831c7c38e80bc808f1e2c02340b78dd6152a04ccc010a2e2f72044ceb10c35018e25285c320ce16ec3b787c72211011e7d393d0807300e459587871675) (ReplayFast.packedGroup 6 0x18d413b403996e600e21a7c021069d047e2f5811e81a31da406841a18dca0682249c37f107d115e30f84231e8d0eee01783bb008510a650e95a280a3014494343fb8c461aa21a0c62323190c9645b88cb024509363ef878d04990c3e2ab844c83a7388c4b68199112e13541eb41838dd61a0ca5d96088213364c08485e10fc616fc0c181fb03464b542dd876b0aea02742bc419f803610bc0cf81d317a90ace4e78a27021e299a0e9c10f0a91067e00d946283070acc2f085bf2b7a060c36680450bc216fc2fe800b17aa067c0eb81d312563874187876b0ec216dc96a834125c644c41fd80bb064a07e40d283bd1c8a124c91f8eb50e7e19a49f48c411cf236b42608e7083a7067c0e98182861f002c36680450bc216fc4958e1d0ed61d842db92d506824b8c88c9117226207e41de81a524ca115c72e8a6e83a7075c2f08826833f060c2f087e30fb61c5438b909c8307067c2f087e30b7e0c3c21484d324ee1f6c815876b0dea16dc96a848f25c644640e981fb018236a40228bd509ca12a40c18e450cca39ea0c1c513008a2f542b48e6f09020a8c0c190b5044e28442628a0a8ad301145898b41228e491a254c4d3001607e41de44298bc21f8c2df936103ae178421484970652142489c83fa8853075c70e876b25aa445c254832507e607e40d2842909cb1f8c2f085bf0c2110a670e876b25aa17849bb800b125644642df85b725c61da420483bd1c8a0b5c499804517aa17742148481216a139437b8a12895338743b587e30ad10c3e3f1830f2262454c2548e1d0ed6407a254c5e10a1244e2187c0e30bc21f8c2df92770fb61dac18e85b70a120c3a0cfc5e10b7e12a40fc819e8ad3407c05e419f8bc2067c9bb87e30fb638743b592d5222e41ec0228bd512564b8c00583bd0bce17b406e92c9064a1ab42b445ed8bc21f8c0cf87db1c3a1dac96a937700160ef488b907b008a24ac88c90b513e1179e05d81991ce9067e0e085090bce1c94361819e861f17849648497061e4b522f3c7e30b7e48742f0885b0e3e002c2efc045270905060a08a3a8b6b51dc9e843b58f1a1f8c9a583f1267e0ed41ad96390bd247e49b780fd015a0c8c2da45dd808a2dfc55945d98bd658cc83945c38c122b1a028c6df00a241ea0bcc2c702f116d61f691e08283050459b45b18dd606642e2841512c21f843b3833f10464dc44dd82b70fa6054c3a64599857a137a28ecfa90a3916462e98418824f1bd409341238a8e048a0eac78103aa19b22c4c02500320962217caef085d161e04a82fe8aff580444c90e68a47171429145798aea42722bbcff907ee1f622bac5e11c3a0ca493b45699c8a10a691f84288acf02b418e8fac8aa70f3c7ae44b78b4612da2a8d40307b107be06092b4819f033c0f7418d8b4a06322a5c50f017915262a48a091415152634389708a37015c0e284ef1d1e200c7ca44c18982146c3a1453f815644ba29dcc9b0f7d14d63bb87df214d14ae113936c8a4b368482e88a48a470664ad7451d849202621d7c6e506063fc404a83ae8a3302a442291be8a23150c2de8af289e344bc4a7953489cb35dc4948db489c701145ec42518b9e04bc12844e186b6434226fc6f11f56044c16d44d79f5622920edc6a503b5115e74984571be510be2178af088f3153423c44c98f42006c1de413f9e320094a8740ed81da04fa25ac12d1d5511ae28990ba8897494c1f893cb278e4c5c0ca844b08d60b2c1608136895f1de46ad444b8896548491a446b8dda42bca158f10866301149e4907e854b0d6c9bc89b884ab24b44289121017909062e3877b0fc63f0c121410b84aa09040134051a2b21d22021c309246d005610a80150dd214bc15284ad2ae61a9431592b0802b1acc00a84ad0086014494884af002a12b402680490216225c00c833086eb14a423543318fc20dd48a142cd80164e12085d1591ace366a00ac7790dce27243528215095e22c421991bd06624e8429e8529002a48a411481952c0247340f281b70fce1edc1ba8d670e7a36da00ac3312742085435284af116246f402886e703b60b3459187b71d8e1064085801510ae3cc2198c4af0d4a1b9c19844af826e366a1bac6df0da20dd2166c215059a45646cd870d0dbe1d22256c2150016096218bc7090fc21b7c8a18d670662039c27e8317095a29b43b48a871ed912b67cd85f50b8a48ca18bd1430dbe0cc427e8d6701ce1c24762804b004a0c5c7cd82cd07ea35d2255d0c30ee238da254d0a51cfd12963b383d889471bdc4ff4141845a0502250c3dd160505060058a98815702b405583fa801f209444a858909ee003c0a0449d90ae1834a79449389f613e473e448d8a1e3f120edc44103b6194a242d0690605120e3b792cb1d5511fe22e933d154511e62ea945e80eb58cc03a44719b12423cb0984332b4511ae36f90130e8d11761ee8ab688b325dc784815a81ff1acc07f444d889219fa20dc35d08351126096958e811b04b404644358d6610d221fc54d207510d63cc8f6d0dbe581c198429f853e286c224812d0b0510be57c868515e90f7e2178a2707be2a8a217c3e1147d09361ad8421049901ce3cc807288430d6c1f8908c883708e49de4413809a0962203c5190db6142424b43af858610620a7c7672999049637285cf024a4f847839099088610c43b7855d1d560ebc0a74233812a))))) (q (q (q (ReplayFast.packedGroup 6 0x15742ac855b061e04341198026803f017c00f81eb00c60a449ff891d011a02945208b6f148502964658063008a02941ae82098a4608245c340a5919601145b780a5168a148c1048b96814b0f740058aa6811b007c0f5806317122dbc5cc401f80be4ffc031804505221e840468b891482049405283bd1686007c12e408d80be4ffc48d8879123a232c0f58063008a0a443d0808d14922c3409283bd13ce007c09d8aad098a0f741f28b4b1fc60e8c162848f176610442a693d2811b246c46085cf03d60114148808d041e02945148a4720f23bdc9e8818903d23c8c4e540a5808a083c48e88cb123607ac031812504122c2c05289e4841341e41d78ea6814b1e840228063024a0ef400f805f0b9e08d4162820f077e230443c81eb27fa1adc148841102764f446f38aab069213141c583e5062208247f18867014a22146f785db07d102360f5805f00c601141e282f9044a249446e891b118221e42e787a10dca410c09283bd046a007c546927902764f44ac68aab07821f840468de7156a0b0c2c892a6878b173c0f5805f00c601143d083dd29d60f1457d41eb80be01141488a4503d62e942918419968e0f74115c00b155107ae02f8063170a168c0f58b95022248c49ff41eb80be01140318291148a04944f18ba7170a1dec2e78b091d5a249446e93fd0f420ef400f8aa907ba2d1c20c81eb03da248c3fc8349123625ec4bf8e4928fe2eac5d7861f0d0e47647bc92a72a8a1fdc213841f0456175c37e855510311066a6a8415175d10461ec84110ee61122208c3d906c219fa1e2c125077a15a411a86f8875f062424784aa86f7002c993435d96860f740058aa483fb17141d795f10831017e03180451f5e0d7410581fd00be47645e041fd808a018c1bd835d078a082c7d7800b082210a41ee804500c60f140fe8a71217907f6022863d0f422c745d085ed168a2e7428b8f7903fa4532214c909217a2a9a208c06300162a940318b0506f60d7410587a10c7a01147d78063078a2fa43c287a5123a22dc1ee8b8316862e34a168b87053246221e2c7e10e122234449954d0fd6012c08d853e86bb0d74148806314810d760228faf00160d721bdc29100c6002c0228faf0dca29041aec1510d0e476485e841d14f64e32107c08d142e0664107855085f3002c54d429187c2002c16b82910d06004c00d868b00c60c5c55a429186ba1ea449288dd12461fe400582d70caa257c4ad86b7078a2a9485e8aa70ef6173c17c8ab52a8a0a44953937f29aa0c3496c81eb03da0b9440e8f7906f50f1600582d708121ea449288dd12461fe4031879906aa0fc49e393cb156a0b2c0ca839f0a260f141cc841127190e7e39884cd0c010e662e886e329ce139c04b812886bb002ca5942218dd23dea082c5f90209082e110859d04150b1e7c78302841726941ae800b14f6110420e82c7044229ec220835d088610c420e9017143650b4105804517b22f545ed8b93179e2ef437b868522890d763ef9134861f0094105c6e50c720b0c105423b804e500c9fd422196361ad43cf85570ef6490c351811d089229ec20e84310476009c11093c7058f11fcaed91d9149908ee2ab84492486047411d877b207d08f694d8aac84770d741874229a2ba06da105c6d726aa1b6a0aad24322ca18e431b95488187030c0aa95210016082a0aac23d08e2002c0aa80c304520b1c9d4824f0ef228743cc84af0476009a163c7990ef2157c2f7839f0b3508ee3b9839908c23c2ca3585a082ab0554061800b045318ac1054155818605542308f0b0f3211c49dd87b50dda59043ec41558ef210a2061c2290b6a030c222843314ae1e648de81550ac60eac2cd82710115030e010823b01861e643bc84450866295c31787750b6a11c48038f810b2656d211dc6090b6a17c423893c700421e64163823b2b9508a630486ab087a16d42f8847100161e643bc80ad2b961ed4356910725d62874327809904511826222843314ae1de423486930c5209dc30c45f18fc258ec2c745b5888a10cc52b877907e216d450e85f114e517ee3f090e68be3401c06184711e8116d61f8800b0d5610f4327809908fd08a6114847e8b4f32343df454b83b2152a24ec41d276d09568a990cc82571e649e583f1278e4d2c0ef812b0fad0606a9e825482cb05940c0449b893a126a249d0b30b6a169c02343538d0a2f6a0b2c549001610bc08785ed020e173c86385f102ca124c59c868b06a5124e2e790c714e2124c60e86891835124e2e790c70a92006c1de84928be317ec34585f1167117ee2fd83530276306a2fdc6870d120d4c2f8c13b183905960838549001610bc08785ed003617ec0b2800b0992375a0b2c549001610bc08785ed020e07a40b2816b0be2006c2fd8ded001613222fdc5cf149517c65ea85fb282235746f682890be117ee2e790c703d203f40da45f19aba378c23986651bed17b64d6945128c515262a48a0d140a0e063458bd485a31f8c2f5838105a1179e84f80bd0fae0c6c3a645e194b212322eed117036d16fe3f286eb0d624d222dbcab30026464a2bcc307040a4502167c195059e3afc74486e3284e1f2436b43bd80160ef22bac88d2b5658cc05e4569801649e2272c0ad07ee0dbcb1c44d58eb62472269c5cb243913163c29446819f070c06744c1818e44fa14fc5cf053d12a6345873084ef) (ReplayFast.packedGroup 6 0xf843fb8a430c3e01645ce40c7973a1a743c780c317424e4c06341178dea35bc5cf40c380162a9c08b8b9d01862e6c0e9822d148604ec0b683b317461a1c37587e10d66350c711416d81862e6c0b6825c82772e5c09d8ba301862e6c0b6801f2c66045c5ce868703a6002c553822d14860cfc37587e117321acc107875112ca2e5209dcb9701862e6c0e9800b154e08b452187e102da2e641d985bf283a144c09d40c38d4e030c6d18ba28187147406141d382da074c12ec01f1746045c5ce8b070c3e2e64a4f941d00162e544f08aa70692124c5cb85c521d2129a0e9c1d307662e8a0e9c1171ef22e720b6c90b057d045e0058117154e0f844858a42822f002c553811710fe0fc496d41178d222e6c00f8ba30d2e1bac9c640c780164c9c3ef87770f42429c5d187df0e4e2e0c08b825d02da031c5cc81370a2e04ecae288f70499031e766878f076a031a0b6c78d0fbe35cc0b68b990936579a0b6c7df0a2e473c09dc9e1160e44d45ca81110baa482208bcba30f1a1f7c3bb800b13c22e0c5538109262e50b42e28e2303322e645838b9506960d249fc813b03d2045c17489b4827704eca6a88d9105e21f4462816d1e364f4408383e503a60972213c5f92b664f5a1fdca6f07f62a2220fc1a90fc202f484f874906361f5a061c015018506a63f087152c1e40e200ac1a9002a4db2208c773068e46e42c043fd9f521022000c00108550fbe000869487d3000422d43db800220421e2c0012a210f060009512875f00047ce43a3800212521c5c00122d10dce000889e86cb00047b24339800221a2198c0011e7505f66a7817d13e10c5e37285cb0212534485180ad0ec61f5449982f98bd213c216ad51921be0b5215fc00b271907ae0f58bbb04cb07ac04993c11779083e3f085752b560d0c07f40c383820ad2058c7e10e2e0ce43a440938126002c33540938126030c7d48093018602c461682e100c502c61a882bf0089024e061800b27ba1f841a8804507e246ac058871507de024a061c0c3041d046e36f87090d660b4c18b40c38186099408d8bbb057f4f1c15e835b07e21f8437591ab01621c546d3889901fd046e00f8045023630b2132c0c304ca1f8c00d83f108424f1c8fc82af0dea1ea448e88f9121630b4a4b8c3481871de4377826529a2030a132c04502362eea061c0c302561f845dd41eb841e097428e913d041e09740f582651c662ed434587a5123a238c94b82bf044e3de48c98bb91c922eda15fc5cb1c661f8c39382bf23d60b7402283bd1a32268216ec7e30f320fc4210934b137247e42f4958a815b02b405788a2857f1a2c3d289230ff21f8c0cb95df0a264534254832d0dea55fc02282bf1fe109965da801f05ba09942108b4884cb2d2400f868b278e0d6c9e582c105c206545c38bb9217a0cc45cb8bb700a60992170d3c7057a0b0412dd3cb06b6096a16ec3dd03d5097689e8bbc84b7270c0ca84de8467560c93884311d3e571c3b78fdc841f291c1f081eb80162aaa02cc01f00b201120f3c1e705c20b9c67d41e799a20b7466941db86fe0ef2034d55b06e6402a024c04900f500ce0b58033038a01a20c3ca9d251a2a820b8c78d001625841ef40c7a27a0ef2052c501030d028e5de8f1524a222ec45a88bf115a232441984c7098640dc28980c70ba6002c0418189270a2f6c22e82d711fa2f1c4d885cb13e206dc0dc81e9020e05c40b6802b101644ca04fc04f0975014638487e10d4e0142040c0c10f9e079a03ec6e512610026371849f07fa1b52000c2332546027c48e88f911960294051899f000201f4040800b00120d6c21093c7262e266c19882c1130a42044ca906d131e25e4241911e821b006c3d440a584664a8c1b28001008a02944c787392549029600089670f0a0114051899f00fa020434587a5123a232c0048523130a41b42d789790a9a082c4bf40a38002028c005895f014a01141f08941067e14e41ac40a58016257c05187e90b96029436f83e1128226841ed8763067e00243858fd3211a023c1f640a58016257c05181c1131e1fa42fe807d0102266c1f09081128223fcaca88d112f241b405240a38002028c0ed852b0219076e4cd820f123a232c47c908103b6263a051c0010146266c00981eb131e083c48e88cb03b70974373807d010204dc0ed897920da16c44c2420f8002004c3d441eba32643ac84040a38002028c086c98f003e002c4af83dd06aa25ba051c23307ba25bc39c92a2813f000475687a90036259a03fcf6f023500064d1820f0002250400583e112bd01ee26790e48003097429a800100f60204051807f1b3a0b04162883d0aa6064415e809f0f1a4f043ef8d8b11ee572a051c09f0002503c2598fd3058a221c0c88fb6813f1ddc00587df02190006000825c80134a944af40018fbe07ac047809501360b5c3bb809f00120004051807d010201fc188825b2826383417982ef05f2381c707863d046e213c9c542f98eee07ac3ef825b05f2263a12dc08f012a17141a58e2313320bdc2f9825b07ad0be604a808f06221f7c04d807d010201fca098e0d05ee410c17c4311a1860b141b183d707ea07ba17cc973130a25e4891899a84bb25bc1ee82338016257a0f5c7df03561ddc0f587be841f002c49e896883d7002c49e410d927a388a052c98502122622046c2c50dca3f947f1405f8ede)) (q (ReplayFast.packedGroup 6 0x1e6402282df0076107492881ea807701843cc8001008a1b8c16f84b90d6e007c00587970efe1da400e86590f46089c48e88b7119601e48868ef3007607ac77d8ea70a2a224203cc01d0f46247445b81d3020e2e9400e87a3123a232c2a38aa907c245f4522406180021e6402282df0f2e1dfc3d3891d116e28bc20e806100bb002c3b4805c80c3007c5df405da8664182000c78d0ed205bc000805d05be0184040807901621e343cb8bb10f1a1e545ea862306921dfc3b48573083a05c4a198bce816307546214079810201e4030816f0f1a1e545ea87970efe048c2a28bb080f31e3403c8bda80c300040b7878d0f322584250405d800205bc3c687990ed201745908b190162018459b40b18f2e1e343cc8b2b0f2a2f5431e861f08464d1cac0930d117622d43418b4111ce052c3248b03044e05041a786eb067e02c413c828680f301e4000405d8002017403cc7e10ec205c43758e2280bb01740b780010f1a1e545ea800b00f202044b0854507ba558c0c08b7a81031e345d1407980021da4030c2b702e101760b780010f1a1e5c4b08b6a800305bc3c6879517aa1e643cb877f15e6000402e8bfb16560d2400580612352187c3118c1f184a47bc40d406197c210742118c1f1b124b0412e405d80021e343cb8af30f2a2f543cc876900ba2c845978b2d16321754030856f116a22dc46488d71d4e2b2c953848f167e01e45a04061883a108c59b8d8921b62cfca848b4080bb07ac3c6879517aa018430f805d02de0d24000879715e61dfc2ea94c920762354040860117b6145c5c94081891e1e3403c811880c31e340b7876900c2302435693e71b0d01860f5878d00c22f3a03cc6b322850186030878d0ed2002c35693e704b901863c6816f00ba17541a480010f2e2bcc3ca8bd50f321dfc37086ad1b124bac20e8433242246a478680d10cce197c729405d82de00043c6879715e61e545ea877f0ed22e646148be700ba187c3118c3918761e340b791ef0f5501761a491a9083a108c61c90db1b1230f461d86f7298100063c6879702de1e545ea87990efe0184040804700ba00045e3405d95e62fec5958c1906924e3c3af91a9116a234420e8571020e45f440d40018f1a1e545ea80610102011c3cc8001162d011e30f8623188500060b7878d00c21e5c5799487118e22f447888fb11b223341a480810f2a2f543bf81eb0baa011c7c4858b0b1a27c4078845100ba114c09a8079097205bc3c6879517aa1dfc12686830d66000430291a8800330446048c0f283e271c1d3820504620002126d0ad1e3902063b481d480c31da437190fb00c21b8c3c6879715e605bc3ca8bd50f321dfc3b4824d06a230f45a08c27188a30dc1a4861f0baa23c4a4391a9008e40ec46688c7083a27c42478f890b1a1b540c481350f9a1c7438f840d12a60202126c0610f1a0d4460840618f1a2e8c03087970f1a2ec2091c3490c3e1a149c78f67116a0dac2b840618f1a1e643ca8bd502de1e5c57980610dc61da487d878d179d018630f806103d6107416681230baa2534849848f08d5060630f8349290e271c45e836b2219048e59788f1290e233445e812282df1e343ca800b155a2b440b78ab5030210bc126938485bf1da43b591090f9a42fa126c78d0f2a2f543cb800b15b62bc4030841d261a2b143cc8a990efe0934574800b0f1a1e545ea879715b64c3456286f10ed20b7c45d88db221a181c08381e922250b7e3fc84a30e62528c559406180c23bca0c0c76903020ade35693e683031e34166416f80161e349c287e10f1a002c568879715b61e6454c8aad0f2a2f543bf87690eda55d4375833f15e2187c0b78ab31faa1acc56294ad0ea21d2405885732c021bd43e7834d08f22a8c0c08ae282df0cfc0b7425d826e0f7a126caa3069a151430f930d138e38e48d48ac5044e241c53241178f321e5c3c6947f022d09264a584131b01091677b907927a220dc77d41d58dda43ea0e9d10d25f210120d4c1b723ca06ea0cec7d90a1e1f5a074c40f01d106060ce83d482db255c3a2414b8f0e091208bc0c70d4e0c5419f82491f020a1a063c6a70dde1f84aba87710ed206a406387d907ea0adc44c85fb01b64ae2063c6ef0d4e02c43f08da70afd030e3cc83f9270e1f62021c043173a0afc41d80c31742045c5c1813b018e2e8c08689230ff2247447c801b057e010c5ce8b9b02962e64aa286f500162a9c1ee8b451ade2e7c9e39317055e0b7c837414b973604ec0638ba300360afc0218b9d02da2e543c1814b173e249c11386a104ea06020a5c0c3174204ec0638ba3021a248c3fc801b057e010c5ce87e3273e10841cd892d029505b6005813b267e4c9a08bc00b057e045c5cd80430711045e553813b018e2e8c086891d11c6006c15f83dd168a026c08b841d0c963cb41139547173d045e0618ba10276031c5d1810d12461fe448e88e300360afc0218b9d212602cc28982270e62464c08b40c7818e010e0b68ba300164e34021851d1735010e09d837f01862e8430f868500162a9c0b68ba3021a3de41f089230ff2074c0ea92f50e62034c02183091dd5074e0058aa701862e8409d83e114861bdc5cf842125b505b600580c30cba04ec1bd824d271904ee92f8059001614749c64059a27a2e8c5cd80c317421a2c58387850f4a246c00f800b02120f9c55381110692) (q (ReplayFast.packedGroup 6 0xe7c28b81eb064a455455f85d30496525a03ac8b711c607ac2a39189064a4dd41b589e92326136a030c00b0a3a00eeaf9810d12461fe400d93272bb64744972841d0076089c05980418dfe2a9201dc10d123a238c00d85b723263e0a00ec015001604243f185cb0076010490e80790102006c086885100c2247449187f9012600743dc8767014201d405680b707ee02f42f487d50dea142426b80b0816f172c8f5806110a21f8c90e80150fae06743ec95cb2c720c8c21b832702b60bf428c822f00463f3414a82971fe902863b388510b961f8c08481f504ae55fc1fb832709ca34640df948a803b00ec020800b0102024c08689230ff2247446588b700c2006c03c85cb0fc6005400e81f903ea065c12b86152afe144c2e986f50e6252ac0508ab4803b01043f194cd0076002c04080930b9647ac08689230ff2018448e8851003601e490e801500ea116400e85e90faa1bd4058d32711f222dc2a3918924f2494408795f31566576c5268187292e0f0c989401d8082002c084808110a200ec03a80ad0126172c8f5806100360dfc3f18015003a02f4278957f07ee0c7419384e5037e0e841af89b501460a5c15082fb035a02c46bc8df51cd2385471f89a901965372058c0b11b9a390c0e48e0a816302c442c8e571ada0eec71840b19c2235841dd8e088147398474c8e5110b2386a049c8510b961f8c084939f125a3d2403a88a28103010400a85cb008a47ac04080930e3e579a049c7e30b9626843b187d5212217ac18b40818fc6172c4d0876303e607ec0609091062d01e608481ea80eb4cfc16e40618842214408480ad06dd01061f38041008a00ec10382bf00c20ee4345800b136e0dc4031944f010101860208045040e017600593a6808f02440604041844a4cfc9e587e32696174c0c4810d123a232c08481110b5607aa01dc01500760104b198851002a538c2e58109001602dc175909d017a228c08f95f129f6023c1018075026500eea7185cb0fc6042402283770e123db436f803b0faa012c2f5911709e207ec6b582ba808358cc428801529c607042e5810900160bac84e80bd0bb22a3c1aa835901b206a201dc6e30b921f8c384853304420b441a185e6803b1f542bb8724802b1d8400087e3008200ec00080410ec2018402e8001008e002c00a8041003a1e543cb807901034e9c5528371155101e6005868306f22bba02ec04700161e3455b4047808200043b08959008200043f187610076017400593a70002011c3b0800b269e1022023c05d008e0074000810900161e643ca87970efe01e400593a70f4e247445b80810d16190c5b14081845a50049728a551456190452d4079a5f24e9c14c815080bb010402e800080c31b84a68404780020104023805d8dc21d84a6840478082011c36f870905a6000200ac0150081011e3c68799162e007400081090f1a1e5c579879517aa01043bf876112b20d245c98bcf06a6115a020c799008a010400081090f1a1e5c5798795003a002c3bf876100ba2adc0228bcf008a2f54023810900161a1403c83491e8e108c9c2931900c22fca03cc045162d0176000876100f24c6402e407980021e64022878d0212010400e805d00f2312c6228c3717ea032424880a280f3242c000405d8f1a002c3cc85de808300040e0878d17b60104929800080830104000878d0fc601742698a8880bb1e34000810900821e5c579879517aa1e643bf810900ba2c5c030c6230692212447a8119238101763f1800b09a6289a020c78d00164e0a00ec78d003a2e8a01dc5cb1341007600087e30f3201142e5876113420afa00ac0010ec22562000c79902761e64000801f0016007455780010f32007c00e8bbf00021e6400f803b003a1dfc3d3891d119622dc3cb801500ba494200ac0010f32007c00e83dd0f2e005460a896116d100560008799003e007400a877f0f4e00ec5c583dd0e4e4a740f5804100c225841294061923621e41a4924d075901063ca896100810076005877f0f2a000400a87a700761e643b4801d155a011403c8061154901e6341868927ce0542030c173083a362200ec03b0002002c3bf8795002a1e9c48d8879123a232c45b8799008a1e5c030856f0ae24dd420e801d00f20f741f083690126020492683ad047a1ce4524409397122d0c1048a408103258c1d68b0c80f32e9c5c2897b0759018604c82270a8a2eac97c86890ada2e9c0b98b84802b1e64000801f00c21e64022800b156a0054557406180021e6400f803b00c21e64022876100f22ed45e687e10b8a268408d40798f32011400a8bbb07ba25845a940618f3201143cb877f0016151c030801501322ad411387a725f2247448d88b711820f742b7841d003a2f145d78245162901862a387970efe1e9c48e88b7119615bc5df805d97162ea42ea94071d4d00ee3cc8001003e1e5c3bf803b00c2151c02e87a7123a249445b88cb11ba15bc20e8bbf0a8e0114371808080bb00043cc803b00c2151c02286e30f2e1dfc0058015156a1e9c48e891b124a22dc46588c111ba15bc2b8841d003a01741ee8079048a2eba03cc5ff1651005600a811700a101863cc804505be024a01dc7990002011437182df003e1e5c3bf80610f4e247449288b71196237401d93030ade107403c80818bfe2ea203cc7990002007c5da403b8efe00043d3891d116e) (ReplayFast.packedGroup 6 0x29e028828303e61ddc1de80e3006a1eec3b087b31fa2095486685e90aee39d429394bc81471ddc5ea87790a3e1a145e7409987d21ffa039c0b9015e02ec3b187b91ee601ca04ac7630f72529a049c0b9015e0dd2028c03500a202e43b087b30126025478e8f730fa902563b087b308ce117c32640938a025642028c77b0012014202ec01f274d014602e8fb700a1017602e87770efa02441fa847e80bb1dec00487610ece1ecc3bb877d00ba1f62040c7790eee2f3a02ecda708fd01063b087b30fb100d60208081006a0174548804480bb017401ac0410d42024c49a80410cba16143b1809501320d1406f80d908d250fc141827b1a2e317c63d8cd51a2600d41c640998ec61d8405d8566812b24d43b1876101ce3dcc53c8344812701043d98093012a07840f2846924a90256aaf8fb681270cdc19e80410f66022caac4081a08a0106020807f853a346203ac7610f660c6c18e87d680831ddc0488bd500821de403a8bcf0eee0d4a03acd1d05361ddc04887670efa11fc9c289c308ca3eda039cf570da90106020829b1a31010602087610ece1ddc039808101222f544f8807f044e01d47ff809319ee31bc01780950172055c65883ab02d2454c665409598de0cec19f87651f7a13a44418d47014634cc8698669072635246948e77062607441e28d3c812701cc0208777010202445ea89f100fe089c03a8fff0676024c62c802f012a02647de80a3921a14346d240998ec21d9c05c81570756328c8a981691981025619f85850eca33b440a8e7719e2033482f8cef0a1226047de409380e601043bb808101222f544f8807f044e01d47ff834306760cfc33286630126055c1c98fbd1106025401780991a6a348c6988e77062607441e08d2c8133243476f409598ca143463840938eee02445ea86630cca01040398343010227c403f822700ea3ffc1bf833f0e4e16143b08767075602540498c7118a239dc76e850d18d231b47de915303ba3154629882b105a051204acd351dba4952049c0410ece1d840398777010202445ea89f100fe089c03a8fff07560d0c19f8727012632cc73b8edd0a1a32ac65791532a06327c40488b31055024e02087670ec201cc3bb808101222f544f8807f044e01d47ff83ab06761ecc3dc816901261d1c66681d71219024e02087670ec201cc3bb808101222f544f8807f044e01d47ff83ab06861d9476e859a80ff1d843b3807f1a323ffc1478c57199e19943318cd919ca14347de815719420eac0b481d7197d02463bd800881030a4c14e807480ff338c1478d1c80eb1acc1544073867e01cc19d87610ece1df43b29601029a166c6d3840880e71acc1a1888d0f721ecc7c68765164d017619f80518efa1ddc9c240418506346201fc0c505ce0cba00ec28b1a3100260208009008a00fc00e801f00a2002c05393a680970d84ad8403f8012011402e86e1007e008c883403f802a007400480450082014403a8073042e01743bc862b049e01fc02586e1077e1e8478895a328064bbc1fa80f90eea50dc08087b70b6608fc9af871d018211b43e98081007e036406b809102fe0ef2048c6ad057102060d980dd12a60ef441c407f942e500caa840758012007400f804100a2002c04c93a6809702ec6b9871f24521ed4025407380120114020819500ba1b84883405d8012007400f804100ba01460228047858a1b9402883011fa60cf4123804680a3023c04a8047862206540c881ee8083089428e801d0012007c00595da8077148c03f400980760024020835522fe014400580a28083002401d835504490026020803b0842002c9c68041262e07ac01d804108424f2c0c4800900ea1b8c1ad89c3003a043448e801b001601cc2a385d320c24c4402390aa80eb007400d800b271a4e9c14890bd148101ce46585ab0a8e4e32004c03b278e0b2c00e9229279606541ad80150ef2002404c912711620a0414b807280131b843158779278e0b2c9e5819506b6270c1f88015001617442259127001202f4048942301d23cc41e4837c8083002c02083fd00164c9c01d8041003a002c3718075044e043449187f90036576c20495f314ca4b9203ac10d123a238c00d823d2bb61024323809b08a90106005804106f6002c00e8075047a00ec00d8015217a576c086892511ba248c3fc801b001657cc28b92a729aa55149bf839f0ba607a437a832d07ee0fe483d87d522ae085417987b703fa06a203ac00b0132028a030c19d1f6d00ee01d851d00e900ee03a810d124a237449187f9123a232c00d801d002a002c030803b278e0fc49e59317055e0624040809317d62efc1cf85171715024e00e80430126043448e88f91196006c0058aad156642f455d949722aa1bd42e9906b1571024e086891d116e006c05f81eb171e46241b5891e8103002c00e807500c200ec9e382c12452096a030c07500c2007400580810126028eaed801b264e42f402040a1867e1bac3a094b081271f842d883f109c204aa040c7e1029e0b8c8bf89c31bd501d600e82b480c30074005865500c258cc375820f00ea007403086eb067e58cc3f0801b06fe005435987511a86388c3df812b05aa46640d582fd04fa581c051407580c21acc1f140618a3a010c005801d0036043448e8061262e4f2c0c493c7055e0fc449288dd12461fe447c88cb002a01d45568ab51566)))) (q (q (ReplayFast.packedGroup 6 0xc9c281801d0d06003401a87790ec61d843d987770ef61ee439282ad0d6e00243ec83911d5209e417e86db002e2a1403d81e718f20204639406f84d609c40394033803a1a0c006806e803b31ac019800d1a86337c23d84751a56021c00e8cf2810f00bc01a8d0b20b21ffc44a8d2f07fe200c06580570ec21d9418483bb122e0e2c1bf8d4501d61f4c6a0859709ee54341b29015027a32b2032cc6f006f0a2c62f4033806e003401986a119c500ce01b80330d4231ba019c0a3006e00cc3508d32806700bc01b80a30cba00d43b1876100ca11ec6868d290cfa4e54065830b00660c9c036808701ca1ffc6a388951b424cb469c4065806e028c032408783a2021a01bc0370081021e27b83ae810331344328c7680df00d41534037806e350a01fc1ad0a7500de0068037007a11d401f805100d7337c6358d271a5e3324065830b038601b41d7880709f213cc4378d451a6e49fc93e8cfe80a300d4685403f806a342c23a8d2f001a00dc01f803d80a2318c01e8c56807f003401f8cde80b706b4639403fa0ba182cb0184b9060a00dc01f8c7f15ee31ac6958d37019601b42a787ff0b0a222c07d85a31fed01261168ab6807f413c409886f007d00de237847b001a00d46378d0d19c634a469980cb005e00cc82e860b2c0601b425c84d910023204406904e806731bc01780351a1a0c2c66581c3006613cc69c9491276a3202019cc6f006a343406583ae801b00342378d19052e09f43bb87610ec619f40488bd5006600dc3328d2e806f346413e8cf28067346414b8d42801b1dec00480950d06122427f8087006e00cc00681070eee01245ea877717b61a14040404987ca1d8c3b086790f761d843d987230fb255ac4a980db014a06d201bc27d1a3100ce68c827d001a021c0b180950d06346401b8177091231ac03583b11a4e02742308595029238ac6a08cc919e6071401a8d0b019600b402d806f0ffe0c24019916718fe012469b409d9fea008ca86406b8f761d8ca1f83b11d8500de6798d27001a041c04380950d061d8c3b08037030a19e201bc00d010e025408386830ec61ddc3dc848902fe13fc0728497239a1b5c0098bd50cc63512006c08702c602543418d19006a09f400680e502f605dc2448c4f1916321c64184ff019601c400187ff191e3d4424b91cd193a54a4644400d9a32025401b80870d0601ac04e8489001a16542c284611a4e09f40bf804d02c60454056802718b231441008142801b1a0c3bc827d0efa058c01a8ff50046162416b80a702ea02ac0568c5d18b231540068c50815b00d40568ca51986376c67440ad819601c44028847019e327c0018cc0815731846628d21195200c499a40a7a532078c826409d808201ae68c8095006e021c03587d303ca02743bb877907621df421786830f761d8c3dc84891fea4b8c01185890daa413400980a705e61772053c777006a1ee417f81a7094a4cf204ec7d3010e0254341875308c216540bf892b0fa6045402687790ec61ee43be8e2b095a1b5c32a406b810e346401b87610eca01ac2cd8175193101ae0438d19012a1de41d88683006a1eec3b187610ece1ecc3be876509123fd430a84ff25c61624afe894d2c0615040ac80db01563f4c0984037806a342c63580871a32025404e846304fa00dc026865d02c6032c03887ff100e3d44437806b014e33fc10a8115004d029e16b8307065d01ae02687790efa0964100949319e500de3b187610d0619e432e8163006a1de43be8c4f19163244643905b06121ffc4008f51101a3d541318c89040201ac12495a7006e3252035c03519160b5c1798d8100d6415425c904b19290276341809c810f02543418d190ec61d8404393b11a32025404380b30eee1dec13e80b700362f54056955b01ea029a05bcfff1a3102ce34187790eee02740b240b18cca2f52056cc930cca321a053c01b0d061eec3bc87630ec21d9c3bb877b04fa556c034867d075603dc0a98bd5102a140c19483f90179021e04a8d19006a1de43bb877b18d6342c69580cb0062416c400880d010e326413e955b00d233cc07a82d7195a021463f83bd035a0dfc42e8cc8810f00c43bc877702ca197423480a7195a059c04340a7806a342c3dd827d046a33cc1bf807e812b0254051c4751a85025604a8488813b1d8c3b093b0812b0a5c68c40938ef21dec20584cb089d01fe184826720b101ce3b087b300cd0146018802f19ad00d603f8d19053631ac0398cc900a201cc68c8093006a1eec0b4816b012a06d407e8c82812b01440398d19012605a401a8cad0f761dec3be80fd076d024e6a18777010f27c400d8ffe80eb00244f840738ec61d8407180a7010e01d4039865d08ce344c33e939504f60a14281850919aa317c68b89dd1a2901ce07180a700a21ddc0438d1d00e6004c03a84e901762f540498e4504f60a1466a8c5f012a58040ff8d170bfa540c0668fa10145025601a87bb0ef21ecc3bb87b90efa10bc0b285a7035a068c3a78c7b1972329c0e380f11ab21ffc41a818a812719943318d130a1a347a03ac0750179021e3b087b301720952039c7630f7237443bb8051014e347407180350f761de43b087b3017a024c282809500e6059468d8d170b4e06b40d1874f18f632e465380f1010e027468a40a780a21ddc14183bd014e038c3b087672ade3ce40b681d70755) (q (ReplayFast.packedGroup 6 0x1b4400880d0ffe20d401f8ccf00663f3c0274033999e00d43bb877b0f721df47e78c7501ae069465b80ef00ca339c17e82d900650196191927d0a9633bc67a81cb031900fe01a94a900da1ffc02b8309007e016c63980d71ea2069465a806519a20c8c93e854b19b633840e5916680cb1ddc0ed8fb080b71ddc01b403f80da20044068777006e020c04284c100f649f466d403783b60eea008c7bb0f661ee414b8cf71a9200443ff8d5900da3204016803e80230c2414b80570022351c27783db1eb60dcc6948cbd039e49a4658401191163d4418482970ec21ecc0ec87d30a1e3ffc1bf8fb104c23404008832324fa572c8348d390d6e1264640402f8efa0542015c035001a31aca548051000a00ac15182ab044e1a84722802f0efa1ddc55a877b17b6010c4f78bd3021e1e0497c402b80a200146358cf30eee1df455a87790ef600ac7ff837f07762f6c0218bcd13de006c086810f09a900be18481631f26201c4378037066500ae01a800d18d652a4028800519e60c240b18f93066a201a014c7790ef61df4014802d006200ac0178c8719d631d46678133034e01a4ae88fcc809f31d40d68c86809300b4015802f00b6321201ec02b124100de3be83e1156900ce00482b2800f0014006803518d233c46848cdd29520ea4a4c4005800a00343bc87770efa00cc01b8d3d085e024401e8007045a2f3a003c035001a001ca5480050ef21ddc01980371a7a012401e9001100e21bc13e8d090ef61ee43be806b06060bf475496450762067c6928c971eb206b46634049801a00cc68b40378516345a019c035000e00143dd87670f661ee401b80650516013c16b80491d521b2c1bf964507620e541ea80331a1a338c6948cb105ce073464081a7034a14ec2f280ec806700d43bc87770ef61df4048819f0a9200cc6528c8b02d2068c6614049851600d43bb806f012201240398cd280930244024406f806a343467182d91a01013e032828b006e00d400380050ef21ddc3bd87b90efa013c754964507620e54037809100d6067c2a4830300e201ce3978bda80e300d46458ca5035a05a4661406f806a0034a5480571a1a338c6948cb1005e0c2c0e683a31a9249f469c84eb075d013e032828b006a00143dc803705fa01ac6868d01060e001c671802f001a52a43b087b3200221943ff86b71f322184396804f1a9209c4b22936e80d71de43bb80911509013e01a87610f6634346718d01223a013c2bc86b71a920efc1939561088d019601b8035001a001ca5480050ec21ecc0328ea91a06335467e804f2002219468f87ff0d6e0c9c430872526de15e405c8f7680cb024403240498ef21ddc3be804880cb1ddc66a87790efa0194024c049179d019601a8d0319aa4004403886f293a00d468187770efa0c2c68883f108fd00de01a827d1a0609f41408d1d012200ce397877717b5001e003827d18bd001e002803718de02443bb8779006a31740068c690e5e31144e2877d085e034c3dc82ad18ae0204510822d06060bf4a488ea918ce59141ca84eb18c2314418581cd0671001600380650d4200d400680050066001c32e87b91a7a01c46a486751a66121c68e827d00d500160198007001a01bc00286730cea34f46a48071809e338c13e8d1c809f00bc396830d05ca3e62002c035001a01bca54826f0066001c32e87790efa1a8469e8d33272a121c27686f5083a4aac0028ce3005e41643ff8801112a21349968d392922013c6808d9510ca43b411b406f800e0192035c30319c6524401790591a723ed47af4033800e00d43508d0c800f00cc01a800704fa340a019c033006a001c62e800d1a121a0c32e8cd32a06201c13a82ad111e01aa019c035000e31740068d09019a1a0c32e87b90e52343c33a8d05090e00cc13e8cd32a0600bc4009063101a341ca488c790606013c03d8084809f1b4410d4033806a340c003c00d000e1cac3978d3f0cea0034341848a800f31ac32e800d04ea00cc186804f04fa01ac01a94a90cba23bc4448895101201b48008007007a3394482867519b1013e019830d0cba31ac0068d1700de347c47788890cea22544048d132a02001c48240338cba31ac006826f04ea1df455a803529521a0c3bc8033007a013c156806f11be22244368809066654046ac82d7005a0922037c65d0ef60024347404f8eee013c035c68f0d1a1ecc3be801f032e1322027c889101201c40b183bc807b337413e8d16806700bc82c8f99100e08b41c7400d98d600d40068d0a803b1a141c0400d801a013c01e80cb003a01b4403888f10de1a0c2448cdf1a56190c0358d37006601bc039872b1a8a3cf493e86b710ca33fa039c7790eee3114a7f801b1d5233fa037c65d028e1a343958d4480d7003466f801d009e34ac321803d019601b440088810d06122427f8035243e100463f842d01b612e42a0806b054e0c7c0af8cfe80d71eec3b080bd29e61de43b3877d1b4e576a027c01d001a00d4237803300de337c6358d0b1a5e00bc82c87ff112a013c69b840309a201cc88d865d20ba35143e9806a809f5244265804e80e731ac01a8d0b001a337c01790590ffe22542378d2f0066007420184d1223619740398d44809f1eec3bc877b0816024c0279441243206ea037c6830ec61d84193867700dd020662b864318c501ee01a81e718f231cc16c8c7680e7) (ReplayFast.packedGroup 6 0x1fe448e88f911c6006c1488a45174e25ec3108f2d232610741138211170a00144d28bae800b4a9caa2937f09f60c34002400f9762003c0228013175a043448e88e307c23cb48c98a45083a089c87f958300a612d41ee826d137a2d1a007c00f175e0104956400f97620f84522806500be003c03140658b9e0f8452292710af609a4083811d0eae0f747448227168e148c0d0405d8036004c3458687003e2ebc0ae8baa8007000c074405b800604e202bc00323e501460018414809f000ca68404b8006388a024c0031e850106001934e807f000c75a403d80062a0201bc003299900d600181ae8067000c9d6403180064802017c003043900b6001840e8057000c307402980061efa003d13d0482173421d80070b05005e2d593cf0c05001e003829f004a10ec2e68017058605848bd4017802e04bc2044007800e43dc14f8025087604bc03b804504b9005e87b80170052000c21d89c1081a173485385810fde1dbc2ae802b2aa600b404d8273026d00b692c8f8506fa0b2c203402b8b9a10ec4e0840d27c2025ca5781b9032207fa014c01721ee0a7c001812d087627042e6802500523e1416582cf009500a604d81a7009604da00bc43b04864d9c296898b023a0e640d3804a800f001c87b81ea800f001c121843b0016168c32a807700a6009433f40078b9a10ec003841b00a62534aa9811d0251001e00b85210a62001c11240178016173421d80172126137424f840d000e102200bc00b0de21b8c3da85370ca900463849010800b4a9ca6a8005038a0cc2007c41b053d003613a879d0549001e1ad83ed07a60f5416481910179001606981ed0c0d000e0018d19052a024468c8003006a1de43d987770f7200141448d0b19be350c003847708e61d4469d8d2b0e5e190c622400799e6350c3b187610eee34bc33e80b0800b34641508003802e00143598005006a1ecc3dc87510a7a163c008800500061d8c3b0800d1eea003c2e987bb0ece1ecc3bb877b0eca001c29e852f002e00247b687d700522f5428886f5213e16f4061826509c658445c94029802e003c00280070a5e14f43b087b31eda1f5c0d8946a802f003c00280350f661ee43e98f688023001401a8fbb001e077c00280110a7a427a006c035001a317400280070a7a003c3d987b926e6005c21a96332c0e317c359826d04fa50840528c6118ae31546299203078e316a00bc77b001200d40068c5d000a001c29787630ec21ecc3bb87b900ce3aa400b802504263f1c5368c5b26a60bf462b8c6318ce439416c8c4d097e297a006c77b000a001c29780350ef21d8c3b087b30eee1ee43be800d001200a49b980671d522f5400b821314da0bf4872807b1476299c52f8a7f144e0d2421183fa80530014003853d00061d843d98765084e0384b00400d800e1dec004800f0a02001429e80350f721ecc359874900521d843b38777083e078c0ec83a5076227c465681691991000e635800d000e11bc23a800280530ca42b04003800a00d43dc87b30e9214f400787271a56342c656905b0196201c76e886f1a4e243c664905d10ae0c9c0b1800319e5003600280351f76003c0f180050ec21ee429e800c801f1d843d9800f0fb1004601a80050f661ee47b4400f80220014007841d01e5003e003800f1a5611ec6a1400f8022001c00285290a7a31ac01a87b30f721a0c3a48fdf092e32b46a08cc91a5e05a47cb800f0ffd00466358007000a11bc00880411a5600d43dc87b308ea1d2419485290a7a125cb0081bd03ba342c29787bb0eca16e42cf80310ec2166c01a87b90f6611d43a4905b0ffe20946568d41199234dc65d816909ea24641f7837f027e33ca008c005006a1ee43d9800708ea1d2429e8fdf0081003623a841e800f001401a8fba800b003469d800d1a32001c63580352952058c7c9880710de00ac02880050e5e0ec43bc87b30eee1df40cb801100520c24a4e82d700ba4e12014ccf7052e333a008c2e5065e0c2467940079a3200ac01a800d18d652a40288005000e0044016806d100e21bc01787770052330401b8cbe80531ddc3bd8028805f1df414b802f0e5e332c67b816b061227441f0949c805f1ddc3bd8cc7005305ac03a4011800e34640158035001a31aca548051000a1eec3bc877b0efa004414b8029198e325c89d80691e6203d407b82f3195612940b4856880531eec3bc87b30ef61ee43be872f0e5a332c29d8cf71a9244ec0348f3101ea0bcc0478cb11a0248f40b4851b1a523b746a34011800e34640158035001a31aca548051000a1dec3be82a70d061a840088cc10052333c643806d100220347e78c75134e03d499a8ca280230c24008872d006a1eec3bc87610ece1ddc3bd87b90efa016c6728c8500663ffc1d580f5134e04cc7949587022653c40178b8b07062e4a019ccbf00ae1eec1ce87d31942338404c8f9680231ddc0198cf0800f34646358051000a00343bb801119e2001c64b803d035a33743578c7c800f001c028800d000a00446788d1918d61de43bb81651a7a0a5c019c03719b9001e0068005002233c468c8c6b00a21974003803d0066325a01ec03529521de43bd8069035a0b5c01e8c7c802300ac028872f00221a846a140338eee00b40ed807e80230144015872d0e5e346401a800d18d652a40028777002201240198cf9006e3392019c0352952))) (q (ReplayFast.packedGroup 6 0x1dcc1a38771017a0174047848f26864b7c0dc92f7263a041c041822706da188c438402f807e012c013801300ee1dbc20b802e80e7018c1a088f9120e017c9d98070807b174c045803d00c71bdc02f403d8c4653b4002402f8dde08ec08594410cb1009e025803f00c5005ea1d8443004e11bc218801708fa02143418a1b14c609dc137867b077a274a013c46f010a10c423e8683143609dc56c823904de42641de82a8802f02140c7846f0886021456c80010d06021c003916b0862110c23e8085004e002c039867f043e047413782a707c238ac00b40278002021c220846f0862110c0428683083a01d401e857d012236ec02e80f70f2a2964013802f0cf901d60048683000e150406a916b0a2601d401080918d064fda03ac007008a18849db908b1156229c2ea88e511e645448c3800b044e0abc55682fb00e9021e04284ff0d06140c33d844304de19fa042d43b00021104004801d00bd02060038081001a15742ad80871d1a11ec24093e1282202147428093269a03f4a8280908127068c80780919d161694709408789fa0e12040c5cf070e3a3203ec5a3096501de2dc81ea80c716ec0f5405d8b7a07aa02dc5f503d501562f981ea809706640f540498aca07aa01fc5c503d500f62e081ea80770004ae54033868223fc457849d2581003e00580768003002c9e0804100ea4f043f0800f007a24dc0348015006601140258001007607ac010854700c500f69e08030803717bc0f54011a08e021a007c03f227a002c007805b12160f8402e400f801e04240f5913d00421244008839700fa1f8400a80490faa174c2d488cd11ca538c0e08009001601547cf9193003600f202ac5390bd61a0c5344049a27a04240f58021002200543f0839700fa018c3e98539158d006e116890b0035004689e800b22021bac03b400f8e120ddc36f84b90212012400a80111666015400740498dbe4402015c6f1009100064d2802b12160fd41f98001014100d61b1821880570cfc1e7832100561bac01a82f3036e1edc1fa80fe806b242c3758303011e0fd401a402b867e00ac018c00b010100ae1f980310056075c375809103fe255c06b806705fe3f4c11382af00421f840c180c70e9a049c00440918056075c0fb80358dd60fcc4d28001296100c60eb802b01ca1bac3f089a5006a000417f8321296100ae3f486eb006200ac2e1408da18207aa004c009179d018e0048062810f00240be4085801227c2041c00917a90206004847e80ff0024064407d80122bca03dc009142901de004938480eb00249cc407380122b6a038c009178d01a60048ba280bf00245ed405d8012297a02dc009158901460048be0808b00245c9404180122ada01ec00915a100860048bd8803f002458b401b8012299a00bc00914dd004e3f381ea801b15640f540098012173c005800d00362c6c0298013002e0114aed867f0042009411c82c102f208ec98082331d62068c0d395ed0601005e004801300fa006a009c01b00122c6c005800d2bb6006c023800900362c6c00685cf008a005c02880128037003400593a7001610240048939051a04da00bc00d177d004e5e6820b175215ac02e80131715003601e810d124a237448e88cb11c6006c004801f0ab207ac2ab854300d201042e7805f002e089c02d801f0ee60024113909b008201a402f800d1565016e01e810d123a23e4004801f0ab207ac3b9876f0ed601c40208621230e0abc029805a801b007c3b98009044e426c020806900be00f400693c91f05005e8c9864b083a09442db875b020e560c00b405b9d5609b402d400d80e200f40868009003e15640f5804100d2017c48e88f91236155c2a180730c42187c55983dd1f060fc40064073a30e2acc1b380050f061fda00bc0051786175400b403d8012007c034804100be011200fc03d008201a40398009008a007c22486e50cfe0c3c161825f0bc63edc17e403d8082002401e841b089900f60048449007900365e8800d16a100f600489150036043448e88e3083a191430e8f2d23b20024218803c80e7010411c82470cfe0022038c07100d20024020820b00e61a2c03a8045021a247449188cb11f201dc31093cb262e36bc0c481eb22c21bd498885d31e422e1203bc069171e01d602086e5001201a403a85c700520234291805f043e2454134830f023a35ea03ac0410842007a039c06900122e444d2804080e301a41ae403d807a2f42037c12105b501b62e8819503320faa035c191032a026c37891bf058e1662034c00700110106004800b081201045318793136e01ac02787e300d101ae3c987a10016040c1de8e250df219ba034d3c707e2064c10d86c523f101060058409003e19541ad8155003e002c20489b70082002c830801f08124f3483c406783ae454c24240658a9a3c843c38f0e80c721fc3ec87d717aa174c37a961080971bac025405d8a2e4f2c0c4941500834c5c0f54013800e2e6a007c1090bd60be2002d13d176200144f1800f1752004c0038041123a0434022801f024a298a020cbb1000a278c00993e1083a001c0078ba900ba002c55488e307c23cb452281251759004e0048bb0801f002c554800f176100160048013000a2ea2009c00b1552003e1f0851d148900163d0822b1762003c148801f148a00145d68421083100165d8800f003e043449288dd1246) (q (ReplayFast.packedGroup 6 0x3c018802f0012000401080032796012c002800b009e001c3db85cf00a24d2a003c02f0012000401080030f320d6c9e5804b278e0abc002800b009e00a401c86f52622174c02382c1000e006401690208017001400193cb009606243cc83f1005e002401086210f6a01849a5400780060fc49e382c11e22000c9e58005278e0abc01480390dea4c44027804b005e002400080210ba6014c023400585c2000e00180050de2026c2e880370f8a001c0ca83cf079a024a003c005000e003400285d1013606e4ae88003006e1f2c37883f507e6008435b800b00ce02f44a9804d01ca4cec04884b72345003600295d10ba2026c0dc800300560fd41f98957022a048411d802509bd001600183f507e6004c3e580170b9e410c0068005036e555c0da82f7041a04741ec85070a1608ec2188790800b005c1058015005e0024010862100160104002804a801b005c10580150026000c1fa80210016010401780090022492c025800c8023004402a400d87e641742e7820b0fa20fd401086b70016010401780092496083405e915d001a037402e92df2686516c24380570d060f2c17d82272326466c20840178006005400983f507e600bc01086b700160104000801d009600fc02a820d036e06e421c8953077a4cec022945b013d0056001801307ea0fcc00a85cb0f96022200ac5e92139004e00987e3002a005c0fc9332802f005410580130b9610941de801b002e020200dc7e32b09005600985cb002a53ca009c0210d6e002c0208001005e006c00e804b007e01dc0138013009208ec25895552aae1fd4a2082b112ad007600480450922017c03880430a8e108c47e88ab11ca22e493a836b06ad006e01780090042002c020820b00220232002c005008a12442a6801f294a01c2008c05900e217540024003805e0024010800100220abc15e82c100060bc4177804f0036008c00e85d3006a00cc023804a8067004400182f1055e0af417782c10036008c00e85d3005e0024010800b008200cc0828058806700fc01940358ba600840058041005e002410585cf00b2012c019c0550451008e00882af057a0b0400182f105da0bbc00d8001009e00bc01086b7001601043b687950f2e00541ea80832086012c01c803300c5007600882af057a0b0400182f105de006c3ec803d0fb9006e000832d005e002401086210d6e002c003801500361f7437a86bf11f2017c48387330e6a0074289833d0e42044c0cd82da803700dc00d95d12a5606547e5806f00d9006e07185248007004416082bd00421adc00d86f1013602a401a805b0f2e000c01d85f70046022a001c5d101361bc416095d12be20f440018f108047417411191a3004612da02dc0a9006a00ac15e80210d6e016c01d852503b202bc925403b807602d202dc06b2ba100ee054809b057a01ac2e8800b07aa06e43b683630fba43d40f88007227500d62e886f105820af402583d52ba255541b182230a4a024200dc011057a0abc010800b008200bc00480350076006c031804b007e0f543b983470eda01dc02e87d700aa016c24787b5017a41bc04788fb060606e443a82272371018e00080650fba1e54031808280cb00242e980598c42007c0228005069212443c5843e80a3174c023401b8002082c495906b0ba6006c023c0450086108c034403b80220abc01780090042188400580410d7e23fc468803b20d6174c023801a807700bc00480210c42004415786bf11f2241c47d86b700160104000805f003e011400294c111e2012c01f80790a860f54038807700ba551402a84b11142007201ac011055e00bc00480210c42002c02086f50d7e23fc468803b0312012c00f8045298200d201dc03d005e002401080110dea0af435b800b00820f543b687d90076174c028803f00b600a453e82f705ea460c0fb80dd077a12f2028c621055e1afc47f88d1008f007c02294c11596021201ec02f001200843108011055e1bd435f88ff115e002c02080010f6e1f8c3e3803907aa1dcc03b807100be007c022851729824edc00284230416016201cc7e3005e002401086210d7e23fc4688189009601c40228f89006b50d40424011805e002401086210d6e000401a83d707a64a140c4819100960d1c3b68047237e01cc3da87b725ae161c17f82271c56023c0d281a700221f7437a807d14fa020c01e841d25e2554c03f8461003a00e403d8f66807b454447088f306820112008c0010ba61f1c008832b017a022c2f0808300ca00f4028401184fa09fc00840738fb201863eb85d30dea021a023c3d30eda0f5c0c880470f6a0182023c3d30eda0f5c0c89285006a011c141831904f60a147db827906021c840d281a700221f72023c001009e0cb41e987710eda0d1c1eb804b032200bc00480210c420cdc7db833d008e1f7453e85091ee6020c4528074808f062400085d3014a141c246808b114a020c039806500a100860238020812745ec0018e2a8123004c03b80490475021e2d6804480fb142403e40338dea008431186bf00be01c447f804500e622bc248832d26a241f2017c739018e00840178fa9008a1bbc027883b0106017c03885170dee00ca042c0430416001203ac073008901a6248805f00d240dc4678071115a23f2017c00b00821ce40108fa9009600fc90e802f00aa016c3e587c70f860f5c1ea82af057a) (ReplayFast.packedGroup 0 0x227a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37067 : (runProg 6 (evenMask 217) (s37067,get4 s37067 0) p37067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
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
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h64 h69 h78 h84 h96 h100 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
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
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37067 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3352,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,Z4881,Z811,Z811⟩,⟨(R u1 Z1666 1),Z5770,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z7288 u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3602,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1000 84),Z5303,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u100 Z1863 100),Z6094,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2665,(R Z7753 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z428 65),Z3821,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1127 u94 94),Z5425,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2012 71),Z6486,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2838⟩,⟨⟨(R Z595 u108 108),(R (R Z4437 u32 32) u96 96),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1355,Z5584,Z1355,Z1355⟩,⟨Z2187,(R (R Z6897 u44 44) u108 108),Z2187,Z2187⟩,(R u57 Z3020 57)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3413,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),Z5203,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1720,Z5808,Z1720,Z1720⟩,⟨(R u57 Z2512 57),Z7443,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3663,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1016 84),Z5335,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1902,Z6178,Z1902,Z1902⟩,⟨(R u100 (R u84 Z2702 84) 100),(R (R Z7838 u44 44) u108 108),(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u78 Z477 78),Z3861,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u71 Z1169 71),Z5471,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2057 100),Z6570,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u127 Z2868 127)⟩,⟨⟨(R Z651 u69 69),(R (R Z4462 u32 32) u96 96),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1388,(R (R Z5614 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2241,Z6980,Z2241,Z2241⟩,Z3071⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3469,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z897,(R (R Z5236 u32 32) u96 96),Z897,Z897⟩,⟨(R u100 Z1752 100),Z5857,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2570,(R (R Z7562 u44 44) u108 108),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z335 7),Z3716,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1054,Z5368,Z1054,Z1054⟩,⟨Z1937,Z6298,Z1937,Z1937⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z515,(R (R Z4203 u32 32) u96 96),Z515,Z515⟩,⟨Z1224,Z5506,Z1224,Z1224⟩,⟨Z2080,(R (R Z6690 u44 44) u108 108),Z2080,Z2080⟩,Z2920⟩,⟨⟨(R u7 Z710 7),Z4711,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u30 Z1449 30),(R (R Z5633 u32 32) u96 96),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 Z2380 126),(R (R Z7049 u44 44) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3517,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z938 u20 20),Z5268,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1793 100),Z5994,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2619,(R (R Z7683 u44 44) u108 108),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z367 71),Z3775,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1082,Z5394,Z1082,Z1082⟩,⟨Z1973,Z6390,Z1973,Z1973⟩,(R u126 Z2803 126)⟩,⟨⟨Z545,Z4314,Z545,Z545⟩,⟨(R u121 Z1279 121),Z5545,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),(R (R Z6775 u44 44) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z748 71),(R (R Z4828 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5723,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u127 Z2430 127),(R (R Z7211 u44 44) u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3359,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z4891,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),Z5777,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2484,(R (R Z7316 u44 44) u108 108),Z2484,Z2484⟩⟩,⟨⟨Z270,Z3613,Z270,Z270⟩,⟨(R u84 Z1004 84),Z5308,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6122,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2671,(R Z7761 u28 28),Z2671,Z2671⟩⟩,⟨⟨Z444,Z3828,Z444,Z444⟩,⟨(R u7 Z1135 7),(R (R Z5434 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z6514,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 Z2853 127)⟩,⟨⟨Z599,(R (R Z4443 u32 32) u96 96),Z599,Z599⟩,⟨(R Z1364 u28 28),(R (R Z5601 u32 32) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2207,Z6920,Z2207,Z2207⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨Z35,Z3427,Z35,Z35⟩,⟨Z871,(R (R Z5209 u32 32) u96 96),Z871,Z871⟩,⟨Z1732,Z5821,Z1732,Z1732⟩,⟨(R u121 Z2535 121),(R (R Z7475 u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3672,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1020 84),(R (R Z5343 u32 32) u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1909,Z6198,Z1909,Z1909⟩,(R u100 Z2706 100)⟩,⟨⟨Z481,Z3866,Z481,Z481⟩,⟨(R u71 Z1175 71),Z5478,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2062 100),Z6594,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2884⟩,⟨⟨(R u78 Z685 78),Z4598,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1392,(R (R Z5619 u32 32) u96 96),Z1392,Z1392⟩,⟨(R (R Z2316 u46 46) u61 61),Z6990,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3477,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z903 84),(R (R Z5240 u32 32) u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1756,Z5866,Z1756,Z1756⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7595 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z339 7),Z3733,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1064,Z5374,Z1064,Z1064⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z6334 u44 44) u108 108),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2752⟩,⟨⟨Z523,Z4230,Z523,Z523⟩,⟨(R u57 Z1239 57),(R (R Z5513 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2091 57),Z6710,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z2926⟩,⟨⟨(R u7 Z719 7),Z4768,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1464,(R (R Z5638 u32 32) u96 96),Z1464,Z1464⟩,⟨(R u126 Z2388 126),(R (R Z7078 u44 44) u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3545,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z943,Z5277,Z943,Z943⟩,⟨(R u100 Z1799 100),Z6010,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2632,(R (R Z7701 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨Z386,Z3782,Z386,Z386⟩,⟨(R u30 Z1090 30),Z5400,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1977,Z6406,Z1977,Z1977⟩,(R u126 Z2812 126)⟩,⟨⟨Z551,Z4334,Z551,Z551⟩,⟨(R u30 Z1294 30),Z5553,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2131,Z6791,Z2131,Z2131⟩,(R u121 Z2955 121)⟩,⟨⟨Z758,(R (R Z4832 u32 32) u96 96),Z758,Z758⟩,⟨(R (R Z1577 u32 32) u63 63),Z5738,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u127 Z2435 127),Z7246,(R u127 Z2435 127),(R u127 Z2435 127)⟩,(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3376,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z833,Z4899,Z833,Z833⟩,⟨(R u65 Z1698 65),Z5786,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2501 u108 108),(R (R Z7349 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u78 Z288 78),Z3635,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u84 Z1008 84),Z5320,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1879,Z6138,Z1879,Z1879⟩,⟨Z2693,(R Z7766 u28 28),Z2693,Z2693⟩⟩,⟨⟨Z460,Z3835,Z460,Z460⟩,⟨(R u7 Z1143 7),(R (R Z5438 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2024,(R Z6534 u28 28),Z2024,Z2024⟩,Z2857⟩,⟨⟨(R u78 Z628 78),(R (R Z4449 u32 32) u96 96),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1372,(R (R Z5605 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2226,Z6934,Z2226,Z2226⟩,(R u121 Z3047 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3437,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z884,Z5214,Z884,Z884⟩,⟨(R u100 Z1740 100),Z5829,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2544 121),(R (R Z7508 u44 44) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3691,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1030,(R (R Z5347 u32 32) u96 96),Z1030,Z1030⟩,⟨(R Z1920 u69 69),Z6226,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u84 Z2710 84)⟩,⟨⟨Z486,(R (R Z3923 u32 32) u96 96),Z486,Z486⟩,⟨(R (R Z1204 u20 20) u32 32),Z5494,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u100 Z2069 100),Z6642,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u78 Z696 78),Z4634,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u84 Z1428 84),(R (R Z5623 u32 32) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2323,(R Z6996 u28 28),Z2323,Z2323⟩,(R Z3121 u108 108)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3493,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z907,(R (R Z5244 u32 32) u96 96),Z907,Z907⟩,⟨Z1765,Z5962,Z1765,Z1765⟩,⟨Z2605,(R (R Z7628 u44 44) u108 108),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z343 7),Z3739,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1073 u69 69),Z5380,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1957,Z6354,Z1957,Z1957⟩,Z2761⟩,⟨⟨Z531,Z4241,Z531,Z531⟩,⟨(R u57 Z1251 57),(R (R Z5517 u32 32) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2099 57),Z6743,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z2930⟩,⟨⟨(R u7 Z725 7),(R (R Z4786 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1490,(R (R Z5643 u32 32) u96 96),Z1490,Z1490⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z7141 u44 44) u108 108),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3563,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z948 84),Z5286,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z1847 100),Z6026,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2646,(R Z7741 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z398 1),Z3795,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1106,Z5406,Z1106,Z1106⟩,⟨(R u7 Z1987 7),Z6430,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z2818 126)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4426 u32 32) u96 96),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1317,Z5567,Z1317,Z1317⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z6844 u28 28) u44 44) u108 108),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u78 Z785 78),(R (R Z4836 u32 32) u96 96),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u127 Z1592 127),Z5745,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2440,(R Z7255 u28 28),Z2440,Z2440⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),Z5198,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z5794,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2505 u108 108),(R (R Z7384 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z292,Z3645,Z292,Z292⟩,⟨(R u84 Z1012 84),Z5325,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1894,(R (R Z6154 u44 44) u108 108),Z1894,Z1894⟩,⟨(R u100 Z2698 100),(R (R Z7792 u44 44) u108 108),(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z470,Z3854,Z470,Z470⟩,⟨(R u71 Z1161 71),Z5462,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2050,(R (R (R Z6554 u28 28) u44 44) u108 108),Z2050,Z2050⟩,(R u127 Z2862 127)⟩,⟨⟨(R u78 Z635 78),(R (R Z4454 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1379,(R (R Z5610 u32 32) u96 96),Z1379,Z1379⟩,⟨(R Z2237 u108 108),(R Z6972 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3445,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z891 84),Z5219,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1746,Z5841,Z1746,Z1746⟩,⟨(R u121 Z2551 121),(R Z7522 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3710,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1044,Z5364,Z1044,Z1044⟩,⟨Z1924,(R Z6254 u28 28),Z1924,Z1924⟩,Z2731⟩,⟨⟨Z499,Z4030,Z499,Z499⟩,⟨Z1212,Z5500,Z1212,Z1212⟩,⟨(R u100 Z2073 100),Z6666,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z2905⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4662,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u84 Z1435 84),(R (R Z5628 u32 32) u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2344 u125 125),(R (R Z7032 u44 44) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3501,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z915,Z5263,Z915,Z915⟩,⟨(R Z1788 u36 36),Z5978,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2611,Z7641,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z363 71),Z3760,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1077,Z5385,Z1077,Z1077⟩,⟨Z1963,Z6374,Z1963,Z1963⟩,(R Z2769 u125 125)⟩,⟨⟨Z540,Z4254,Z540,Z540⟩,⟨(R u121 Z1271 121),Z5533,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2115 121),(R Z6754 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z740 71),Z4815,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5648 u32 32) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2406,(R (R Z7198 u44 44) u108 108),Z2406,Z2406⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3572,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z969,Z5290,Z969,Z969⟩,⟨(R u100 Z1854 100),Z6058,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2661,(R Z7749 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z421 65),Z3803,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1118,Z5415,Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z6446,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2828⟩,⟨⟨Z583,(R (R Z4431 u32 32) u96 96),Z583,Z583⟩,⟨Z1338,Z5574,Z1338,Z1338⟩,⟨Z2171,(R (R Z6852 u44 44) u108 108),Z2171,Z2171⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u78 Z797 78),Z4864,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u127 Z1598 127),Z5758,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2446 127),(R (R Z7279 u44 44) u108 108),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z4887,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),Z5772,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z7289 u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z247,Z3609,Z247,Z247⟩,⟨(R u84 Z1001 84),Z5304,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R u100 Z1865 100) u108 108),Z6102,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2666,(R Z7754 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z431 65),Z3823,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1128 u94 94),Z5429,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2013 71),(R Z6494 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2848⟩,⟨⟨(R Z596 u108 108),(R (R Z4438 u32 32) u96 96),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1358,(R (R Z5598 u32 32) u96 96),Z1358,Z1358⟩,⟨(R Z2188 u108 108),Z6905,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u57 Z3021 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3415,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),Z5204,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,Z5809,Z1729,Z1729⟩,⟨(R u57 Z2518 57),(R Z7446 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z309 7),Z3665,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1017 84),Z5338,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1903,Z6182,Z1903,Z1903⟩,⟨Z2703,(R (R Z7844 u44 44) u108 108),Z2703,Z2703⟩⟩,⟨⟨(R u78 Z478 78),Z3862,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u71 Z1171 71),Z5474,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,Z6574,Z2058,Z2058⟩,(R u127 Z2869 127)⟩,⟨⟨(R u78 Z679 78),(R (R Z4463 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1389,(R (R Z5615 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2295,Z6981,Z2295,Z2295⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3470,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z899,(R (R Z5237 u32 32) u96 96),Z899,Z899⟩,⟨(R u100 Z1753 100),Z5858,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2576,(R (R Z7574 u44 44) u108 108),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z336 7),Z3718,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1056,Z5370,Z1056,Z1056⟩,⟨(R (R Z1945 u46 46) u54 54),Z6306,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2748⟩,⟨⟨Z518,Z4214,Z518,Z518⟩,⟨(R u84 Z1227 84),(R (R Z5510 u32 32) u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2083,(R (R Z6694 u44 44) u108 108),Z2083,Z2083⟩,Z2921⟩,⟨⟨(R u7 Z713 7),Z4714,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u30 Z1452 30),(R (R Z5634 u32 32) u96 96),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u126 Z2382 126),Z7051,(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R u127 Z3243 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3519,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z940 u20 20),Z5269,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1794 100),Z5998,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2620,(R Z7692 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z368 71),Z3776,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u30 Z1084 30),Z5395,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1974,Z6394,Z1974,Z1974⟩,(R u126 Z2806 126)⟩,⟨⟨Z546,(R (R Z4317 u32 32) u96 96),Z546,Z546⟩,⟨(R u121 Z1280 121),Z5546,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),Z6782,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z749 71),(R (R Z4829 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u30 (R Z1521 u14 14) 30) u32 32),Z5727,(R (R u30 (R Z1521 u14 14) 30) u32 32),(R (R u30 (R Z1521 u14 14) 30) u32 32)⟩,⟨Z2431,(R (R Z7223 u44 44) u108 108),Z2431,Z2431⟩,(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3372,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z825 1),Z4892,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),Z5780,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,(R (R Z7328 u44 44) u108 108),Z2489,Z2489⟩⟩,⟨⟨(R Z272 u14 14),Z3620,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u84 Z1005 84),Z5310,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R u100 Z1869 100) u108 108),Z6126,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2677,(R (R (R Z7763 u28 28) u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨Z450,Z3829,Z450,Z450⟩,⟨(R u7 Z1137 7),(R (R Z5435 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),(R (R Z6518 u44 44) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2854⟩,⟨⟨(R Z620 u14 14),(R (R Z4445 u32 32) u96 96),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1365 u28 28),(R (R Z5602 u32 32) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2210 u44 44),Z6925,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u57 Z3034 57)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3428,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z873,Z5211,Z873,Z873⟩,⟨(R Z1734 u36 36),Z5823,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2538 121),Z7482,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3674,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1021 84),(R (R Z5344 u32 32) u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1911,Z6214,Z1911,Z1911⟩,(R u84 Z2707 84)⟩,⟨⟨(R u78 Z483 78),Z3868,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1177,Z5479,Z1177,Z1177⟩,⟨Z2064,(R (R Z6614 u44 44) u108 108),Z2064,Z2064⟩,Z2885⟩,⟨⟨(R u78 Z687 78),Z4606,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1393,(R (R Z5620 u32 32) u96 96),Z1393,Z1393⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6993 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R Z3118 u108 108)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z904 84),(R (R Z5241 u32 32) u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1757,Z5869,Z1757,Z1757⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7596 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z340 7),Z3735,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1067,Z5375,Z1067,Z1067⟩,⟨Z1951,Z6342,Z1951,Z1951⟩,Z2755⟩,⟨⟨Z525,Z4231,Z525,Z525⟩,⟨(R u57 Z1242 57),(R (R Z5514 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2093 57),Z6719,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z2927⟩,⟨⟨(R u7 Z720 7),(R (R Z4771 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1484,(R (R Z5639 u32 32) u96 96),Z1484,Z1484⟩,⟨(R u126 (R u78 Z2390 78) 126),Z7080,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,(R u127 Z3247 127)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3546,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z944 84),Z5279,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1805,(R (R Z6014 u44 44) u108 108),Z1805,Z1805⟩,⟨Z2634,(R (R Z7728 u44 44) u108 108),Z2634,Z2634⟩⟩,⟨⟨Z387,Z3784,Z387,Z387⟩,⟨(R u30 Z1093 30),Z5401,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u7 Z1981 7),Z6418,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z2813 126)⟩,⟨⟨Z557,Z4338,Z557,Z557⟩,⟨(R u30 Z1305 30),Z5557,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2136,(R (R Z6814 u44 44) u108 108),Z2136,Z2136⟩,(R u121 Z2956 121)⟩,⟨⟨Z765,(R (R Z4833 u32 32) u96 96),Z765,Z765⟩,⟨(R Z1579 u63 63),Z5740,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2437 127),(R Z7250 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z4901,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z5789,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2502 u108 108),(R (R (R Z7358 u28 28) u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z289,Z3641,Z289,Z289⟩,⟨(R u84 Z1009 84),Z5321,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1885,Z6142,Z1885,Z1885⟩,⟨(R u100 Z2695 100),(R Z7767 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R Z461 u14 14),Z3837,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u7 Z1146 7),(R (R Z5439 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z6542 u28 28),Z2030,Z2030⟩,Z2858⟩,⟨⟨(R u78 Z629 78),(R (R Z4450 u32 32) u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1373,(R (R Z5606 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2228,(R (R Z6955 u44 44) u108 108),Z2228,Z2228⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3439,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z885 u20 20),Z5216,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1741 100),Z5830,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2547 121),Z7510,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3696,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1032,(R (R Z5348 u32 32) u96 96),Z1032,Z1032⟩,⟨(R Z1921 u69 69),Z6230,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u100 (R u84 Z2711 84) 100)⟩,⟨⟨Z490,Z3986,Z490,Z490⟩,⟨(R Z1205 u20 20),Z5495,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2070,Z6646,Z2070,Z2070⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4638,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u84 Z1429 84),(R (R Z5625 u32 32) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2332,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2332,Z2332⟩,(R u126 Z3200 126)⟩⟩,⟨⟨⟨Z87,Z3495,Z87,Z87⟩,⟨Z908,(R (R Z5245 u32 32) u96 96),Z908,Z908⟩,⟨Z1779,Z5966,Z1779,Z1779⟩,⟨Z2607,Z7630,Z2607,Z2607⟩⟩,⟨⟨(R u7 Z344 7),Z3756,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1074 u69 69),Z5382,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1959,Z6358,Z1959,Z1959⟩,Z2764⟩,⟨⟨Z532,Z4242,Z532,Z532⟩,⟨(R u121 Z1265 121),(R (R Z5518 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2100 57),(R (R Z6744 u44 44) u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z733 71),(R (R Z4800 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5644 u32 32) u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2401,(R (R Z7168 u44 44) u108 108),Z2401,Z2401⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3564,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z950 84),Z5287,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u100 Z1848 100),Z6046,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2649,(R Z7742 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z404 1),Z3799,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1108,Z5409,Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R (R Z6434 u44 44) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2821⟩,⟨⟨Z573,(R (R Z4427 u32 32) u96 96),Z573,Z573⟩,⟨Z1328,Z5568,Z1328,Z1328⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6845 u28 28),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u78 Z788 78),Z4855,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u127 Z1594 127),Z5748,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2441 127),(R Z7256 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z5199,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z5802,Z1706,Z1706⟩,⟨(R Z2506 u108 108),(R (R Z7393 u44 44) u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u78 Z293 78),Z3649,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u84 Z1013 84),(R (R Z5327 u32 32) u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1898,Z6162,Z1898,Z1898⟩,⟨(R u84 Z2699 84),(R (R Z7813 u44 44) u108 108),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u78 Z472 78),Z3858,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u71 Z1163 71),Z5467,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2052 u36 36),(R Z6558 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2863⟩,⟨⟨Z637,(R (R Z4455 u32 32) u96 96),Z637,Z637⟩,⟨Z1381,(R (R Z5611 u32 32) u96 96),Z1381,Z1381⟩,⟨(R Z2238 u108 108),Z6975,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u121 Z3058 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3446,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z892 84),Z5220,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1749 100),Z5848,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2556,(R (R (R Z7527 u28 28) u44 44) u108 108),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z332 71),Z3712,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1046,Z5365,Z1046,Z1046⟩,⟨Z1925,(R (R Z6278 u44 44) u108 108),Z1925,Z1925⟩,Z2735⟩,⟨⟨Z503,Z4190,Z503,Z503⟩,⟨(R u84 Z1215 84),Z5501,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u100 Z2074 100),(R (R Z6674 u44 44) u108 108),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z2907⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4666,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u84 Z1440 84),(R (R Z5629 u32 32) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2345 u125 125),Z7042,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3503,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,Z5264,Z917,Z917⟩,⟨(R Z1789 u36 36),Z5982,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2612,(R (R (R Z7648 u28 28) u44 44) u108 108),Z2612,Z2612⟩⟩,⟨⟨(R u71 Z364 71),Z3761,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u30 Z1078 30),Z5388,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1966,Z6378,Z1966,Z1966⟩,(R Z2770 u125 125)⟩,⟨⟨Z541,(R (R Z4261 u32 32) u96 96),Z541,Z541⟩,⟨(R u121 Z1274 121),Z5535,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),Z6759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z742 71),Z4818,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1499 u125 125),(R (R Z5650 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2408,Z7200,Z2408,Z2408⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3574,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z997 84),Z5296,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z1856 100),(R Z6062 u28 28),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2662,(R (R (R Z7750 u28 28) u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z422 65),Z3805,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1123 u94 94),(R (R Z5418 u32 32) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1997 7),Z6450,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2829⟩,⟨⟨Z584,(R (R Z4433 u32 32) u96 96),Z584,Z584⟩,⟨(R Z1339 u94 94),Z5575,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2183 u108 108),Z6867,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u78 Z799 78),Z4866,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1600 u96 96),Z5759,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2449,Z7281,Z2449,Z2449⟩,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3355,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z4889,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1674 1),Z5774,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7292,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),Z3610,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1002 84),Z5305,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R u100 Z1866 100) u108 108),Z6114,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2667,(R (R (R Z7755 u28 28) u44 44) u108 108),Z2667,Z2667⟩⟩,⟨⟨Z436,Z3824,Z436,Z436⟩,⟨Z1129,(R (R Z5432 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z6506,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z2851 u63 63)⟩,⟨⟨(R Z597 u108 108),(R (R Z4439 u32 32) u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1362 u28 28),(R (R Z5599 u32 32) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2189,(R (R Z6913 u44 44) u108 108),Z2189,Z2189⟩,(R u57 Z3022 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3422,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z859,Z5205,Z859,Z859⟩,⟨Z1730,Z5812,Z1730,Z1730⟩,⟨(R u57 Z2524 57),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z314 7),Z3670,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1018 84),(R (R Z5341 u32 32) u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1905,Z6190,Z1905,Z1905⟩,⟨(R u100 Z2704 100),(R (R Z7849 u44 44) u108 108),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u78 Z479 78),Z3863,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u71 Z1172 71),Z5475,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2059,Z6582,Z2059,Z2059⟩,Z2874⟩,⟨⟨(R u78 Z680 78),Z4558,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1390,(R (R Z5617 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2310,(R Z6982 u28 28),Z2310,Z2310⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3471,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z901 84),(R (R Z5238 u32 32) u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1754 100),Z5860,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R (R Z7593 u28 28) u44 44) u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),Z3719,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1058,Z5371,Z1058,Z1058⟩,⟨(R (R Z1948 u46 46) u54 54),Z6314,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2749⟩,⟨⟨Z519,Z4215,Z519,Z519⟩,⟨(R Z1232 u96 96),(R (R Z5511 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2086 57),(R (R Z6698 u44 44) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2924⟩,⟨⟨(R u7 Z714 7),Z4721,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u30 Z1455 30),(R (R Z5635 u32 32) u96 96),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z7071,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3521,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z941 u20 20),Z5274,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z1796 100),Z6002,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2623,(R (R (R Z7693 u28 28) u44 44) u108 108),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z369 71),Z3778,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u30 Z1087 30),Z5397,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1975,Z6398,Z1975,Z1975⟩,(R u126 Z2807 126)⟩,⟨⟨Z547,(R (R Z4318 u32 32) u96 96),Z547,Z547⟩,⟨Z1288,Z5548,Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R Z6783 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z751 71),(R (R Z4830 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1553,Z5730,Z1553,Z1553⟩,⟨Z2432,Z7225,Z2432,Z2432⟩,(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3373,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),Z4895,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1694 65),Z5781,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2495,Z7337,Z2495,Z2495⟩⟩,⟨⟨Z285,Z3632,Z285,Z285⟩,⟨(R u84 Z1006 84),(R (R Z5314 u32 32) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z6130 u28 28),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R (R Z2689 u20 20) u36 36),(R (R (R Z7764 u28 28) u44 44) u108 108),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z455,Z3830,Z455,Z455⟩,⟨(R u7 Z1139 7),(R (R Z5436 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z6526,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2855⟩,⟨⟨(R Z621 u14 14),(R (R Z4446 u32 32) u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1366 u28 28),(R (R Z5603 u32 32) u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2212 u44 44),Z6926,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3430,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,Z5212,Z882,Z882⟩,⟨(R Z1735 u36 36),Z5825,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2541 121),(R (R Z7484 u44 44) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3675,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1022 84),(R (R Z5345 u32 32) u96 96),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1914,(R (R Z6218 u44 44) u108 108),Z1914,Z1914⟩,(R u100 (R u84 Z2708 84) 100)⟩,⟨⟨(R u78 Z484 78),Z3875,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1182,Z5486,Z1182,Z1182⟩,⟨(R u100 Z2067 100),Z6634,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2888⟩,⟨⟨(R u78 Z689 78),Z4626,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u84 Z1422 84),(R (R Z5621 u32 32) u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6994 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3119⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z905 84),(R (R Z5242 u32 32) u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1758,Z5954,Z1758,Z1758⟩,⟨Z2592,Z7616,Z2592,Z2592⟩⟩,⟨⟨(R u7 Z341 7),Z3737,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1070 u69 69),Z5376,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1952,Z6346,Z1952,Z1952⟩,Z2757⟩,⟨⟨Z526,Z4238,Z526,Z526⟩,⟨(R u57 Z1248 57),(R (R Z5515 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z6737,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2928⟩,⟨⟨(R u7 Z722 7),Z4774,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1485,(R (R Z5640 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u126 Z2391 126),(R (R Z7103 u44 44) u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3547,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z945 84),Z5282,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1817,Z6018,Z1817,Z1817⟩,⟨Z2635,(R (R (R Z7737 u28 28) u44 44) u108 108),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z389 1),Z3789,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1103,Z5403,Z1103,Z1103⟩,⟨(R u7 Z1984 7),Z6422,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z2815 126)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4370 u32 32) u96 96),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5560,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2145,(R (R Z6825 u44 44) u108 108),Z2145,Z2145⟩,(R u121 Z2957 121)⟩,⟨⟨Z776,(R (R Z4834 u32 32) u96 96),Z776,Z776⟩,⟨Z1590,Z5741,Z1590,Z1590⟩,⟨Z2438,(R (R (R Z7253 u28 28) u44 44) u108 108),Z2438,Z2438⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z5193,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),Z5790,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2503 u108 108),(R (R Z7366 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u78 Z290 78),Z3642,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1010 84),Z5322,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1888,Z6146,Z1888,Z1888⟩,⟨(R u84 Z2696 84),(R Z7768 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u78 Z467 78),Z3839,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u7 Z1148 7),(R (R Z5440 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2038,(R Z6546 u28 28),Z2038,Z2038⟩,(R u127 Z2859 127)⟩,⟨⟨(R u78 Z631 78),(R (R Z4451 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1375,(R (R Z5608 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2233,Z6957,Z2233,Z2233⟩,(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3441,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z886 u20 20),Z5217,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1743,Z5832,Z1743,Z1743⟩,⟨(R u121 Z2548 121),(R (R Z7518 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3707,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1038,(R (R Z5349 u32 32) u96 96),Z1038,Z1038⟩,⟨(R Z1922 u69 69),Z6238,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u100 (R u84 Z2712 84) 100)⟩,⟨⟨Z493,Z3990,Z493,Z493⟩,⟨(R (R Z1207 u20 20) u32 32),Z5496,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2071,Z6650,Z2071,Z2071⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4639,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1430,(R (R Z5626 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2336,(R Z7000 u28 28),Z2336,Z2336⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨Z88,Z3498,Z88,Z88⟩,⟨Z909,Z5259,Z909,Z909⟩,⟨Z1782,Z5970,Z1782,Z1782⟩,⟨Z2608,Z7632,Z2608,Z2608⟩⟩,⟨⟨(R u71 Z361 71),Z3758,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1075 u69 69),Z5383,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1960,(R Z6362 u28 28),Z1960,Z1960⟩,(R Z2766 u125 125)⟩,⟨⟨Z535,Z4243,Z535,Z535⟩,⟨(R u121 Z1268 121),(R (R Z5519 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2102 57),Z6746,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z736 71),Z4811,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5645 u32 32) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2402,Z7191,Z2402,Z2402⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3566,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z952 84),Z5288,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u100 Z1850 100),Z6050,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2658,(R Z7743 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z415 65),Z3800,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1109,Z5410,Z1109,Z1109⟩,⟨(R u7 Z1992 7),Z6438,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2825⟩,⟨⟨Z575,(R (R Z4429 u32 32) u96 96),Z575,Z575⟩,⟨(R Z1336 u94 94),Z5572,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6846 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z791,Z4857,Z791,Z791⟩,⟨(R u127 Z1595 127),Z5750,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2443 127),(R (R Z7261 u44 44) u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3388,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z5200,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z5804,Z1712,Z1712⟩,⟨Z2507,(R (R Z7419 u44 44) u108 108),Z2507,Z2507⟩⟩,⟨⟨(R Z296 u69 69),Z3651,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1014 84),Z5329,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1899,Z6166,Z1899,Z1899⟩,⟨(R u100 Z2700 100),(R (R Z7828 u44 44) u108 108),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u78 Z473 78),Z3859,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u71 Z1165 71),Z5468,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2053 u36 36),(R Z6562 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u127 Z2865 127)⟩,⟨⟨Z641,(R (R Z4458 u32 32) u96 96),Z641,Z641⟩,⟨Z1384,(R (R Z5612 u32 32) u96 96),Z1384,Z1384⟩,⟨(R Z2239 u108 108),Z6976,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3447,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z894 84),(R (R Z5222 u32 32) u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1750 100),Z5850,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2560,(R Z7529 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3713,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1051,Z5366,Z1051,Z1051⟩,⟨Z1928,Z6286,Z1928,Z1928⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z512,Z4199,Z512,Z512⟩,⟨(R u84 Z1220 84),Z5503,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u100 Z2075 100),Z6682,(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z2914⟩,⟨⟨Z705,Z4683,Z705,Z705⟩,⟨(R Z1443 u96 96),(R (R Z5630 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2346 u125 125),(R Z7043 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3505,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z932,Z5265,Z932,Z932⟩,⟨(R Z1790 u36 36),Z5986,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2613,(R Z7651 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z365 71),Z3762,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1079,Z5391,Z1079,Z1079⟩,⟨Z1971,Z6382,Z1971,Z1971⟩,(R Z2771 u125 125)⟩,⟨⟨Z543,(R (R Z4262 u32 32) u96 96),Z543,Z543⟩,⟨(R u121 Z1276 121),Z5539,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),(R (R Z6760 u44 44) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z745 71),Z4820,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5713,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2428,(R Z7205 u28 28),Z2428,Z2428⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3575,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),Z5298,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1857 100),Z6082,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2663,(R Z7751 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z424 65),Z3806,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1124 u94 94),Z5420,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2007 71),(R Z6454 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2832⟩,⟨⟨Z593,(R (R Z4434 u32 32) u96 96),Z593,Z593⟩,⟨(R Z1340 u94 94),Z5578,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2185 u108 108),(R (R Z6870 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z802,Z4874,Z802,Z802⟩,⟨Z1659,Z5761,Z1659,Z1659⟩,⟨Z2454,(R (R Z7283 u44 44) u108 108),Z2454,Z2454⟩,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3357,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z819 1),Z4890,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1675 1),Z5776,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7314,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R Z269 u14 14),Z3611,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1003 84),Z5307,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u100 Z1867 100),Z6118,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2668,(R (R (R Z7759 u28 28) u44 44) u108 108),Z2668,Z2668⟩⟩,⟨⟨Z440,Z3827,Z440,Z440⟩,⟨(R u7 Z1132 7),(R (R Z5433 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z6510,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2852⟩,⟨⟨(R Z598 u108 108),(R (R Z4442 u32 32) u96 96),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1363 u28 28),(R (R Z5600 u32 32) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2204,Z6919,Z2204,Z2204⟩,(R u57 Z3032 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3425,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z864,Z5206,Z864,Z864⟩,⟨Z1731,Z5814,Z1731,Z1731⟩,⟨(R u57 Z2525 57),(R Z7450 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3671,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1019 84),(R (R Z5342 u32 32) u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1908,(R Z6194 u28 28),Z1908,Z1908⟩,(R u84 Z2705 84)⟩,⟨⟨Z480,Z3864,Z480,Z480⟩,⟨(R u71 Z1174 71),Z5476,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2061 100),(R (R Z6586 u44 44) u108 108),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z2878⟩,⟨⟨(R u78 Z683 78),Z4579,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1391,(R (R Z5618 u32 32) u96 96),Z1391,Z1391⟩,⟨Z2313,(R (R Z6988 u44 44) u108 108),Z2313,Z2313⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3472,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z902 84),(R (R Z5239 u32 32) u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1755,Z5864,Z1755,Z1755⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7594 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z338 7),Z3722,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1060,Z5373,Z1060,Z1060⟩,⟨(R (R Z1949 u46 46) u54 54),Z6330,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2751⟩,⟨⟨Z522,Z4223,Z522,Z522⟩,⟨Z1235,(R (R Z5512 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z6702,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2925⟩,⟨⟨(R u7 Z716 7),Z4722,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1461,(R (R Z5636 u32 32) u96 96),Z1461,Z1461⟩,⟨(R u126 Z2386 126),(R Z7072 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u127 Z3245 127)⟩⟩,⟨⟨⟨Z141,Z3522,Z141,Z141⟩,⟨(R Z942 u20 20),Z5275,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 Z1797 100),Z6006,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2629,(R Z7696 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z370 71),Z3780,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1088,Z5398,Z1088,Z1088⟩,⟨Z1976,Z6402,Z1976,Z1976⟩,(R u126 Z2809 126)⟩,⟨⟨Z548,(R (R Z4319 u32 32) u96 96),Z548,Z548⟩,⟨(R u30 Z1293 30),Z5551,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u121 Z2128 121),(R (R Z6789 u44 44) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2953 121)⟩,⟨⟨Z754,(R (R Z4831 u32 32) u96 96),Z754,Z754⟩,⟨Z1565,Z5736,Z1565,Z1565⟩,⟨(R u127 Z2433 127),(R Z7228 u28 28),(R u127 Z2433 127),(R u127 Z2433 127)⟩,(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3375,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z828 1),Z4896,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1695 65),Z5784,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2500,Z7347,Z2500,Z2500⟩⟩,⟨⟨(R u78 Z287 78),Z3633,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1007 84),Z5318,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1871,Z6134,Z1871,Z1871⟩,⟨(R (R Z2691 u20 20) u36 36),(R (R (R Z7765 u28 28) u44 44) u108 108),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z456,Z3833,Z456,Z456⟩,⟨(R u7 Z1141 7),(R (R Z5437 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z6530,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 Z2856 127)⟩,⟨⟨(R u78 Z626 78),(R (R Z4447 u32 32) u96 96),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1368,(R (R Z5604 u32 32) u96 96),Z1368,Z1368⟩,⟨(R Z2213 u44 44),Z6931,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3434,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,Z5213,Z883,Z883⟩,⟨(R u100 Z1739 100),Z5826,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2542 121),(R Z7491 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3677,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1023,(R (R Z5346 u32 32) u96 96),Z1023,Z1023⟩,⟨(R Z1919 u69 69),Z6222,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u100 Z2709 100)⟩,⟨⟨(R u78 Z485 78),Z3881,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5492,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u100 Z2068 100),(R (R Z6638 u44 44) u108 108),(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2897⟩,⟨⟨(R u78 Z693 78),Z4630,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1423,(R (R Z5622 u32 32) u96 96),Z1423,Z1423⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6995 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R Z3120 u108 108)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z906 84),(R (R Z5243 u32 32) u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1763,Z5958,Z1763,Z1763⟩,⟨Z2596,(R (R Z7619 u44 44) u108 108),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z342 7),Z3738,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1072 u69 69),Z5377,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1954,Z6350,Z1954,Z1954⟩,Z2758⟩,⟨⟨Z529,Z4239,Z529,Z529⟩,⟨(R u57 Z1250 57),(R (R Z5516 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2097 57),(R Z6738 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z2929⟩,⟨⟨(R u7 Z723 7),Z4782,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1487,(R (R Z5641 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3550,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z947 84),Z5283,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z1845 100),Z6022,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2637,(R Z7739 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u1 Z392 1),Z3793,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1105,Z5405,Z1105,Z1105⟩,⟨(R u7 Z1986 7),Z6426,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z2816 126)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4371 u32 32) u96 96),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1316,Z5566,Z1316,Z1316⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6841 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4835 u32 32) u96 96),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1591,Z5744,Z1591,Z1591⟩,⟨(R u127 Z2439 127),(R Z7254 u28 28),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R (R Z5195 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z5793,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2504,Z7381,Z2504,Z2504⟩⟩,⟨⟨(R u78 Z291 78),Z3644,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u84 Z1011 84),Z5324,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1893,Z6150,Z1893,Z1893⟩,⟨Z2697,Z7780,Z2697,Z2697⟩⟩,⟨⟨Z469,Z3840,Z469,Z469⟩,⟨(R u71 Z1158 71),(R (R Z5441 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2044,(R Z6550 u28 28),Z2044,Z2044⟩,(R u127 Z2860 127)⟩,⟨⟨(R u78 Z632 78),(R (R Z4453 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1377,(R (R Z5609 u32 32) u96 96),Z1377,Z1377⟩,⟨(R Z2236 u108 108),Z6971,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3443,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z887 u20 20),Z5218,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1744,Z5835,Z1744,Z1744⟩,⟨(R u121 Z2550 121),Z7520,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3708,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1041,(R (R Z5350 u32 32) u96 96),Z1041,Z1041⟩,⟨(R Z1923 u69 69),Z6242,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2719⟩,⟨⟨Z496,(R (R Z3998 u32 32) u96 96),Z496,Z496⟩,⟨(R u84 Z1209 84),Z5497,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2072,(R (R Z6658 u44 44) u108 108),Z2072,Z2072⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4654,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u84 Z1434 84),(R (R Z5627 u32 32) u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2342 u125 125),(R (R Z7023 u44 44) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3500,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z910,Z5260,Z910,Z910⟩,⟨(R Z1787 u36 36),Z5974,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2610,(R (R Z7639 u44 44) u108 108),Z2610,Z2610⟩⟩,⟨⟨(R u71 Z362 71),Z3759,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1076,Z5384,Z1076,Z1076⟩,⟨Z1962,Z6370,Z1962,Z1962⟩,(R Z2767 u125 125)⟩,⟨⟨Z538,Z4246,Z538,Z538⟩,⟨(R u121 Z1270 121),Z5532,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2112 121),Z6753,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z739 71),(R (R Z4813 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5647 u32 32) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2403,(R Z7192 u28 28),Z2403,Z2403⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3568,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z958,Z5289,Z958,Z958⟩,⟨(R u100 Z1851 100),Z6054,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2660,(R (R (R Z7744 u28 28) u44 44) u108 108),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z418 65),Z3801,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1112,Z5413,Z1112,Z1112⟩,⟨(R u7 Z1995 7),Z6442,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2826⟩,⟨⟨Z578,(R (R Z4430 u32 32) u96 96),Z578,Z578⟩,⟨(R Z1337 u94 94),Z5573,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6847 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u78 Z795 78),Z4862,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u127 Z1597 127),Z5755,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2444 127),(R (R Z7274 u44 44) u108 108),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3412,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z5202,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1718,Z5805,Z1718,Z1718⟩,⟨(R u57 Z2509 57),Z7439,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z302 7),Z3661,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1015 84),Z5334,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1900,Z6174,Z1900,Z1900⟩,⟨(R u84 Z2701 84),(R (R Z7829 u44 44) u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z476,Z3860,Z476,Z476⟩,⟨(R u71 Z1167 71),Z5470,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2055 u36 36),(R Z6566 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u127 Z2866 127)⟩,⟨⟨Z644,(R (R Z4459 u32 32) u96 96),Z644,Z644⟩,⟨Z1386,(R (R Z5613 u32 32) u96 96),Z1386,Z1386⟩,⟨(R Z2240 u108 108),(R (R Z6978 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u121 Z3060 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3449,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z895,Z5233,Z895,Z895⟩,⟨(R u100 Z1751 100),Z5855,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2563,(R (R Z7535 u44 44) u108 108),Z2563,Z2563⟩⟩,⟨⟨Z334,Z3715,Z334,Z334⟩,⟨Z1053,Z5367,Z1053,Z1053⟩,⟨Z1931,Z6294,Z1931,Z1931⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z514,(R (R Z4202 u32 32) u96 96),Z514,Z514⟩,⟨(R u84 Z1221 84),Z5504,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2076,Z6686,Z2076,Z2076⟩,Z2916⟩,⟨⟨(R u7 Z707 7),Z4702,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1447,(R (R Z5632 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u126 Z2377 126),Z7048,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3506,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,Z5266,Z935,Z935⟩,⟨(R u100 Z1792 100),(R Z5990 u28 28),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2616,(R (R Z7674 u44 44) u108 108),Z2616,Z2616⟩⟩,⟨⟨(R u71 Z366 71),Z3763,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u30 Z1081 30),Z5392,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1972,(R (R Z6386 u44 44) u108 108),Z1972,Z1972⟩,(R u126 Z2800 126)⟩,⟨⟨Z544,(R (R Z4263 u32 32) u96 96),Z544,Z544⟩,⟨(R u121 Z1277 121),Z5544,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2121 121),Z6762,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z746 71),(R (R Z4827 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5715,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2429,Z7209,Z2429,Z2429⟩,(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3579,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),Z5301,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u100 Z1860 100),(R (R Z6086 u44 44) u108 108),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2664,(R Z7752 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z427 65),Z3808,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1126 u94 94),Z5421,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2010 71),(R (R Z6478 u44 44) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2837⟩,⟨⟨(R Z594 u108 108),(R (R Z4435 u32 32) u96 96),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1341,Z5582,Z1341,Z1341⟩,⟨(R Z2186 u108 108),(R (R Z6879 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3018⟩,⟨⟨(R Z809 u96 96),Z4879,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u1 Z1663 1),Z5766,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,(R (R Z7287 u44 44) u108 108),Z2463,Z2463⟩,Z3351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37067 ok37067)
