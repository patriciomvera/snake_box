import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s41969 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522861) (lf 7231862349700968775702) (lf 57349)) (node (lf 10625612834976808796176) (lf 1053954470104891403) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161584323) (lf 9371999934020294885434) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727339076) (lf 1130534359494672422) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 9740205143286557491204) (lf 3391835) (lf 891803992664358950) (lf 9740205143286557491204)) (node (lf 58827831894059) (lf 98960341893144) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259986953) (lf 9150611991234194735176) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941677) (lf 7231754255613330292744) (lf 1941677) (lf 1941677))) (node (node (lf 10805715085) (lf 102263909990424) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622125) (lf 1116978477548437532) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714439) (lf 1130494775062216712) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 8781541966586139164680) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330428900450345598984) (lf 1053941275965161483) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524816023605) (lf 954862082686713908) (lf 66524816023605) (lf 66524816023605)) (node (lf 1794139) (lf 134700241387542) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 7453340366678639755276) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335429) (lf 3473723) (lf 7305649328194964455450) (lf 1335429)) (node (lf 1351717) (lf 1035945568885194763) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 1053954470104891456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808365639) (lf 1103490772705525816) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 80999653353768227677749252) (lf 3539301) (lf 909820590197129258) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 116553870213144) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291233317385855918090) (lf 9371999943915899535436) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17114718439) (lf 666607518621007880) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403111059) (lf 136347495104519) (lf 10403111059) (lf 10403111059)) (node (lf 3959840787) (lf 9150620974244193681436) (lf 3959840787) (lf 3959840787)) (node (lf 14295916739) (lf 1130534357481406472) (lf 14295916739) (lf 14295916739)) (node (lf 8121032761) (lf 7231790286609372577804) (lf 8121032761) (lf 8121032761))) (node (node (lf 837755303000948874) (lf 1116994971498381370) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105016045559963) (lf 8412670159695316156468) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224362949183415074970) (lf 1130514567479771162) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293455) (lf 7305604288900155785236) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 7305793446681575456800) (lf 2483101701)) (node (lf 1368103) (lf 1035953265466703883) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 1026940568519524416) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870067985174806694) (lf 1130512371275055172) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253969) (lf 3285391) (lf 909828286778523704) (lf 253969)) (node (lf 97318390243469) (lf 1053958868151468056) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921925) (lf 9371972927815693402198) (lf 44535388921925) (lf 44535388921925)) (node (lf 15973843120) (lf 6493992579054663139336) (lf 15973843120) (lf 15973843120))) (node (node (lf 117108525670547) (lf 1116978478823964700) (lf 117108525670547) (lf 117108525670547)) (node (lf 11363446580124630417428) (lf 1035922479140831276) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 117112149942421) (lf 137998105378828) (lf 117112149942421) (lf 117112149942421)) (node (lf 1810621) (lf 7305604284502109274124) (lf 1810621) (lf 1810621))) (node (node (lf 88521223397517) (lf 125351036977163) (lf 88521223397517) (lf 88521223397517)) (node (lf 851282596235411612) (lf 9372062981116543303732) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 12913288357382309134366) (lf 137999447359520) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3277083) (lf 7231862348601457147924) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 891802891542118436) (lf 13221666949)) (node (lf 11879637129) (lf 1144050653250650119) (lf 11879637129) (lf 11879637129)) (node (lf 127007486189767) (lf 8633995070778330677320) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307900137643) (lf 138002266128458) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1433735) (lf 3506553) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 810733699129049116) (lf 4228243499) (lf 4228243499)) (node (lf 1062970472097415308) (lf 9150639028225121796196) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023651) (lf 7305703361494888349704) (lf 2023651) (lf 2023651))) (node (node (lf 10256777027746147745798) (lf 1116987274916986924) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577405095) (lf 9150548925446248644652) (lf 16577405095) (lf 16577405095)) (node (lf 14430036119) (lf 134700107366420) (lf 14430036119) (lf 14430036119)) (node (lf 1148555359906676926) (lf 6789167508031340363788) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8117414155484147122316) (lf 963880277192015879) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738356228145) (lf 9150485882748046737466) (lf 35738356228145) (lf 35738356228145)) (node (lf 6913040483) (lf 1130534359360454692) (lf 6913040483) (lf 6913040483)) (node (lf 3195173) (lf 7453367392674450538516) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548869) (lf 3309873) (lf 7453367393773962166294) (lf 548869)) (node (lf 1335331) (lf 1117004867103031372) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 963880277192015936) (lf 15235342531) (lf 15235342531)) (node (lf 125909316706469) (lf 1130512369530224682) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 900799099506311300) (lf 3539291) (lf 7453277332776530870314) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 963869282075574296) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874249) (lf 9150639012831959007304) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 630578721601978376) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 109960491499544) (lf 11879587985) (lf 11879587985)) (node (lf 1369129474381430800) (lf 9150503880653881835548) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12396576851988690042896) (lf 1130507969201946632) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798679) (lf 74773770665992) (lf 7986798679) (lf 7986798679))) (node (node (lf 50029725442067) (lf 1116991672963498036) (lf 50029725442067) (lf 50029725442067)) (node (lf 1405189058732695576) (lf 1035926877187342388) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1558297154224209946) (lf 137998776467478) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293449) (lf 7453376395475658784780) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335431) (lf 3244351) (lf 7231889373497756303386) (lf 1335431)) (node (lf 10773348923200854310916) (lf 1117010364661170262) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571876035) (lf 981901273039798336) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526599) (lf 134702523285560) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000834017453136196747268) (lf 3178857) (lf 891809490222497840) (lf 81000834017453136196747268)) (node (lf 1351106279510458404) (lf 126450682822680) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 120410282221763) (lf 8486529211176512684116) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114718383) (lf 7231799291609604079624) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161240211) (lf 139647037456408) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 810742495222071340) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1130488178260787212) (lf 14430134419) (lf 14430134419)) (node (lf 2089211) (lf 8191020978444014092300) (lf 2089211) (lf 2089211))) (node (node (lf 981886983751221386) (lf 112155286831111) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 102816351084699) (lf 8634040095779488186420) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853197) (lf 137999044902938) (lf 14832853197) (lf 14832853197)) (node (lf 3162391) (lf 6051252713483388846100) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 6789149506826970382372) (lf 4630618117)) (node (lf 1324114368627269638) (lf 1117018061242564708) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 8412670170696942895236) (lf 1144034160575987776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500738633) (lf 1130534361507938372) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385035) (lf 3359091) (lf 7453376426261984362564) (lf 385035)) (node (lf 6936768500368374268044) (lf 1117010363385823256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1495239061920104516) (lf 9372062999808240975958) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 974931) (lf 7305658325498614562824) (lf 974931) (lf 974931))) (node (node (lf 117110136348821) (lf 94567060209708) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973625493) (lf 7527172396562072010796) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 1103472078591655956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523735135) (lf 6272613637970259607564) (lf 8523735135) (lf 8523735135))) (node (node (lf 103914386186389) (lf 126453166161984) (lf 103914386186389) (lf 103914386186389)) (node (lf 69823350956091) (lf 981886979388473402) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114587355) (lf 1130494776941264932) (lf 17114587355) (lf 17114587355)) (node (lf 3391773) (lf 7305658332095684329492) (lf 3391773) (lf 3391773)))) (node (node (node (lf 73735) (lf 3342673) (lf 7453250308979743342630) (lf 73735)) (node (lf 12416491657) (lf 810733698323546136) (lf 12416491657) (lf 12416491657)) (node (lf 127008023109831) (lf 8634031099575349706824) (lf 127008023109831) (lf 127008023109831)) (node (lf 129207851638955) (lf 16845176912) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 9150395794262824747036) (lf 7449600047) (lf 7449600047)) (node (lf 6376005711) (lf 9371999958209550696550) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 828737103596027912) (lf 2056403) (lf 2056403))) (node (node (lf 117657878806662) (lf 98960341893131) (lf 117657878806662) (lf 117657878806662)) (node (lf 12819161239) (lf 9150611975841031946284) (lf 12819161239) (lf 12819161239)) (node (lf 135804653068439) (lf 1103469879702585366) (lf 135804653068439) (lf 135804653068439)) (node (lf 991297) (lf 7453250294686092181516) (lf 991297) (lf 991297))) (node (node (lf 4228128799) (lf 1053952271081603083) (lf 4228128799) (lf 4228128799)) (node (lf 4362592289) (lf 8043744288718243676218) (lf 4362592289) (lf 4362592289)) (node (lf 15504023779) (lf 1130507971215212582) (lf 15504023779) (lf 15504023779)) (node (lf 3211559) (lf 891794095449096212) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548875) (lf 3424565) (lf 909809593470238742) (lf 548875)) (node (lf 11208532131) (lf 1035944469373550603) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 1053952271081603136) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 134701583761450) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 352267) (lf 3318163) (lf 828755796904312874) (lf 352267)) (node (lf 129204361715875) (lf 1053941275965161496) (lf 129204361715875) (lf 129204361715875)) (node (lf 13490495625) (lf 9371900864724097204300) (lf 13490495625) (lf 13490495625)) (node (lf 13503516619794991923246) (lf 6051198663690790535176) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1812111379) (lf 116557561364504) (lf 1812111379) (lf 1812111379)) (node (lf 11879686289) (lf 9150539909450900865052) (lf 11879686289) (lf 11879686289)) (node (lf 1513254010118275088) (lf 1103492968507588616) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 17114783975) (lf 5682263784414951669772) (lf 17114783975) (lf 17114783975))) (node (node (lf 85231410240267290920763402) (lf 918836587893719098) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 7822320306140008218676) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 1130493676758532122) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244301) (lf 8191264172823892541452) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3408193) (lf 828747000811290650) (lf 1597579)) (node (lf 12148121765) (lf 1035947767908483083) (lf 12148121765) (lf 12148121765)) (node (lf 117111747322053) (lf 1117009263874179136) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805726941351) (lf 1130512370872401982) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552868493) (lf 3359083) (lf 7453367412465659838520) (lf 112711552868493)) (node (lf 97318390292645) (lf 918844280247222296) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314800843) (lf 9150621005030519259220) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773485263) (lf 6272586614173472079880) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46732801122323) (lf 85771235622940) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824099) (lf 9371756731943835041836) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 1103475376589717516) (lf 1744981) (lf 1744981)) (node (lf 2056429) (lf 7231799293808627335180) (lf 2056429) (lf 2056429))) (node (node (lf 15944730714125) (lf 116553870213131) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224218816401005428890) (lf 9371927873127721943092) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810589) (lf 1103475377931894816) (lf 1810589) (lf 1810589)) (node (lf 3293463) (lf 7010483405318030360596) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9463472261) (lf 3342667) (lf 765702103586127908) (lf 9463472261)) (node (lf 15503581351) (lf 1117019160485757030) (lf 15503581351) (lf 15503581351)) (node (lf 47834058006599) (lf 1144039658134208576) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925227) (lf 1103503967784779846) (lf 1925227) (lf 1925227))) (node (node (lf 647215) (lf 3506547) (lf 999906875724660804) (lf 647215)) (node (lf 8707709974640019669132) (lf 1117018059967332376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793849485) (lf 8634112174264247173210) (lf 121509793849485) (lf 121509793849485)) (node (lf 679987) (lf 6494019600652427411464) (lf 679987) (lf 679987))) (node (node (lf 954862087519248530) (lf 918828887084204043) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9002839869819446395028) (lf 8412634126500250615852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672278) (lf 1103483073708097556) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14093884494345342271550) (lf 6272631652368769122316) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 103914654638229) (lf 136348502523968) (lf 103914654638229) (lf 103914654638229)) (node (lf 11732696719620923932702) (lf 1116994970222854202) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 122610245099727) (lf 1103490771363348516) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522845) (lf 6789194534027151147028) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122439) (lf 3473749) (lf 7305739406784581795878) (lf 1122439)) (node (lf 96768164659336) (lf 1053928081825431576) (lf 96768164659336) (lf 96768164659336)) (node (lf 8486466157489772093574) (lf 8412679177889687191624) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9224435015574619766954) (lf 138003608305758) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 5435957261) (lf 117656804573195) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 9150422815860589019164) (lf 16040468655) (lf 16040468655)) (node (lf 7449731147) (lf 1130480481410842632) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 7453367386077380771848) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768329) (lf 918833289358835764) (lf 18143619768329) (lf 18143619768329)) (node (lf 855785096216887446) (lf 9150638997438796218412) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14430150857) (lf 1130494776001740822) (lf 14430150857) (lf 14430150857)) (node (lf 3227907) (lf 8781415867995595816972) (lf 3227907) (lf 3227907))) (node (node (lf 6375596059) (lf 954875280248963148) (lf 6375596059) (lf 6375596059)) (node (lf 4362477601) (lf 9150566947541339553850) (lf 4362477601) (lf 4362477601)) (node (lf 15772475619) (lf 1103492970520854566) (lf 15772475619) (lf 15772475619)) (node (lf 3326247) (lf 909808493958610964) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 7305631313796454940698) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1117009263874179083) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 963882476215304256) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273482279) (lf 1130512369932877872) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1400971) (lf 3391845) (lf 7453376411968333201450) (lf 1400971)) (node (lf 8633913991695816810634) (lf 981886979388424216) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 58829979623499) (lf 8634103159368411021388) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943847) (lf 7305577260705321746440) (lf 16040943847) (lf 16040943847))) (node (node (lf 10134659219) (lf 125353654517784) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 9371927859933582409756) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 1130525561388253192) (lf 6107619411) (lf 6107619411)) (node (lf 2023655) (lf 6272559594774731063308) (lf 2023655) (lf 2023655))) (node (node (lf 102814874558611) (lf 1035930175722176523) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814629402) (lf 7822338320538517733428) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 120410684874907) (lf 1130504671874973722) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 6789077440436839301140) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 891797395594592282) (lf 7158066364012550996100)) (node (lf 15369412773) (lf 1117012563684425818) (lf 15369412773) (lf 15369412773)) (node (lf 125907571875973) (lf 1035945568885194816) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365720846502) (lf 134702925938750) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7527046280383705464964) (lf 3506539) (lf 8191246182614638837816) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 1026932871938015256) (lf 103915460059301) (lf 103915460059301)) (node (lf 8634058124478226456714) (lf 9150566962934502342742) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9372022478413690945710) (lf 7305631303900850290696) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 46732801187861) (lf 1035913683047514123) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638579221) (lf 954857684640202796) (lf 31339638579221) (lf 31339638579221)) (node (lf 1531270608053633044) (lf 1130514566540247052) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007261) (lf 6051225687487578062860) (lf 2007261) (lf 2007261))) (node (node (lf 1279039888305635340) (lf 119855827861568) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685107357) (lf 8634112153373526245428) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 1103489671583268896) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 720657311219318804) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 7305793448880598712356) (lf 10000375941)) (node (lf 11879637157) (lf 1144040758518464614) (lf 11879637157) (lf 11879637157)) (node (lf 98531217785703672605851654) (lf 1117021358502264896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545428901930) (lf 1103512763877933126) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433745) (lf 3408249) (lf 108858631127110) (lf 1433745)) (node (lf 3288719399) (lf 1117021358502264856) (lf 3288719399) (lf 3288719399)) (node (lf 990904631520952460) (lf 9372063002007264231514) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007267) (lf 765686708812726280) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 1035922481624170540) (lf 1237015) (lf 1237015)) (node (lf 12819308711) (lf 8634031084182186917932) (lf 12819308711) (lf 12819308711)) (node (lf 14967038151) (lf 1103490770289606676) (lf 14967038151) (lf 14967038151)) (node (lf 140203773386943) (lf 8191093036038052151308) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6936696433977169445004) (lf 139646432968715) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17114325179) (lf 8043681238323460374586) (lf 17114325179) (lf 17114325179)) (node (lf 1826977) (lf 1103503965503078436) (lf 1826977) (lf 1826977)) (node (lf 3277089) (lf 8191183112428646236180) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122313) (lf 3408215) (lf 828753597881057318) (lf 1122313)) (node (lf 1400875) (lf 1053936877918584856) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 9371909869724328706120) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726093) (lf 5460866824533992112136) (lf 15906726093) (lf 15906726093))) (node (node (lf 3288604689) (lf 85771235328024) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 981870486714056732) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 1103469878763061256) (lf 13893198023) (lf 13893198023)) (node (lf 2007253) (lf 7453376393276635529224) (lf 2007253) (lf 2007253))) (node (node (lf 31338296188949) (lf 1026919677798285323) (lf 31338296188949) (lf 31338296188949)) (node (lf 1107989974287171734) (lf 8043618184630142189620) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1745097) (lf 1130507970141470742) (lf 1745097) (lf 1745097)) (node (lf 3326211) (lf 7305739392490930634764) (lf 3326211) (lf 3326211))) (node (node (lf 1318945) (lf 1026932871938015243) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 8634112156672061128762) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 1130525563401519142) (lf 15772442787) (lf 15772442787)) (node (lf 3375405) (lf 6125012669280108625942) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 90117) (lf 3178801) (lf 6789149499130388987926) (lf 90117)) (node (lf 10625612834976808763408) (lf 1053954472319729740) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15235326147) (lf 9372062984415078187066) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727339044) (lf 1130500274902138922) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 9740205143287027277830) (lf 3440987) (lf 8781559997477323096102) (lf 9740205143287027277830)) (node (lf 90067113590792198824411146) (lf 900818886352863256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874309) (lf 9371972920119112007752) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676941) (lf 7305541231908302716936) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 9060220952) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 1144000075715313692) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040845519) (lf 1130496974085505032) (lf 16040845519) (lf 16040845519)) (node (lf 8121147479) (lf 909801896888844296) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330428900450345582600) (lf 1053941278180196404) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524279119897) (lf 963869282075672628) (lf 66524279119897) (lf 66524279119897)) (node (lf 52232909840411) (lf 137998776270870) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 7305793435686459179020) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597573) (lf 3506491) (lf 6789149501329412243482) (lf 1597573)) (node (lf 55528894341157) (lf 1035945571368353878) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 1117004865827602496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029808136231) (lf 1103492971728814136) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000833945388945089052676) (lf 3359079) (lf 7305766433879904206896) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 117653516058648) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291233317385788735498) (lf 9372062994310682837068) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 5903633718300100444168) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 136348502523928) (lf 12013723795) (lf 12013723795)) (node (lf 1482931) (lf 9150638988642703196188) (lf 1482931) (lf 1482931)) (node (lf 14295916691) (lf 1103463281961631756) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264484920) (lf 7305577262904345001996) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 981870491076804746) (lf 109960223064128) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105015911276715) (lf 8634031088580233429044) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956382669815962) (lf 137999044706330) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326223) (lf 7453178241490100633620) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 882793493264105504) (lf 4630585349)) (node (lf 1324083581831888902) (lf 1053967664244621323) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 8412670172896167502018) (lf 1035947767908483136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500755045) (lf 138001863278660) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385041) (lf 3309935) (lf 101162049732664) (lf 385041)) (node (lf 130304007577741) (lf 1117009263874179096) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921869) (lf 9150621006130030886998) (lf 44535388921869) (lf 44535388921869)) (node (lf 1949872) (lf 738665112659066888) (lf 1949872) (lf 1949872))) (node (node (lf 117110136283283) (lf 810742494416699403) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387137825643986964) (lf 1053936877918748716) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832804037) (lf 1130534357749841932) (lf 14832804037) (lf 14832804037)) (node (lf 1126034063100707004) (lf 7453178237092054122508) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 103914654638235) (lf 125353654517824) (lf 103914654638235) (lf 103914654638235)) (node (lf 1564735) (lf 900822184887844922) (lf 1564735) (lf 1564735)) (node (lf 105785658223678075989245982) (lf 1130525562998865952) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293467) (lf 8191093040436098662420) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221798021) (lf 3244369) (lf 891802893152731172) (lf 13221798021)) (node (lf 12416508041) (lf 1144050653854679160) (lf 12416508041) (lf 12416508041)) (node (lf 127008023060679) (lf 9150503904843137646664) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407411962059) (lf 1130534361910591562) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695879) (lf 3539321) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 7379508363183486566428) (lf 7449468971) (lf 7449468971)) (node (lf 1695823) (lf 9371999957110039068772) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 792708308187611144) (lf 2023635) (lf 2023635))) (node (node (lf 10256777031044749778950) (lf 1144008871808172043) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819259559) (lf 9371909854331165917228) (lf 12819259559) (lf 12819259559)) (node (lf 122609976631495) (lf 137998642249748) (lf 122609976631495) (lf 122609976631495)) (node (lf 9408965512754617893054) (lf 7010528436916257636364) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8117414157133615890572) (lf 981894679258415176) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738356228129) (lf 8043699252721969889338) (lf 35738356228129) (lf 35738356228129)) (node (lf 7181475939) (lf 1130496976098770982) (lf 7181475939) (lf 7181475939)) (node (lf 3227941) (lf 882786896194338836) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548871) (lf 3326257) (lf 882787995705966614) (lf 548871)) (node (lf 2617548835) (lf 1026937272333533268) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 981894675969933376) (lf 14161633475) (lf 14161633475)) (node (lf 130307497435301) (lf 1130514568553513002) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1138699) (lf 3162463) (lf 792726999885283370) (lf 1138699)) (node (lf 102816082665643) (lf 981883680853491736) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490512069) (lf 9372062992111659581512) (lf 13490512069) (lf 13490512069)) (node (lf 69826438324327) (lf 5534689829625983565832) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 792721505079361672) (lf 112159246352408) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1369129474381414416) (lf 9371864809538799108124) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 12396576851988690042896) (lf 1103489669972656136) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114800375) (lf 999873891047030792) (lf 17114800375) (lf 17114800375))) (node (node (lf 50031738724379) (lf 102263641604154) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515701) (lf 1053941275965259828) (lf 1515701) (lf 1515701)) (node (lf 1558295504352788506) (lf 1130534358420930582) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326217) (lf 891789697402585100) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597575) (lf 3277119) (lf 7305676349792728727578) (lf 1597575)) (node (lf 10773348927598900822020) (lf 1144031961552699403) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289283) (lf 1026937269984591936) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 1103512762938409016) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112709673787525) (lf 3228009) (lf 7305766438277950718008) (lf 112709673787525)) (node (lf 1351106279510458380) (lf 128649974513688) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129206375243971) (lf 8634103163766457532500) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203773485287) (lf 7305586267904576503816) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7748434236364146507923) (lf 810733704162213916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1532083) (lf 7822230229749414133804) (lf 1532083) (lf 1532083)) (node (lf 14698569923) (lf 1103469879031496716) (lf 14698569923) (lf 14698569923)) (node (lf 2056427) (lf 666609717644263436) (lf 2056427) (lf 2056427))) (node (node (lf 1286173) (lf 112159246352448) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029098) (lf 9150548929844295155764) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853149) (lf 1130534358689366042) (lf 14832853149) (lf 14832853149)) (node (lf 3211543) (lf 6125039689778361270292) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 6789167521225479897124) (lf 2483200005)) (node (lf 1368227) (lf 1144039658134208523) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 1035953265466703936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621353597059760200) (lf 1130514570432561222) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 647179) (lf 3391859) (lf 891820483728162884) (lf 647179)) (node (lf 8707709976289488486564) (lf 1117012562409111576) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1495237412451287052) (lf 8486529214475047567450) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974899) (lf 747672310303211528) (lf 974899) (lf 974899))) (node (node (lf 117110136283269) (lf 94562295316491) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996881045) (lf 7896107278036934131756) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 1103473178103300116) (lf 1761367) (lf 1761367)) (node (lf 8523735103) (lf 7231844329804901122060) (lf 8523735103) (lf 8523735103))) (node (node (lf 121506572230805) (lf 128651921014848) (lf 121506572230805) (lf 121506572230805)) (node (lf 69823350956063) (lf 1026922976333267002) (lf 69823350956063) (lf 69823350956063)) (node (lf 14967038159) (lf 1103483074781839396) (lf 14967038159) (lf 14967038159)) (node (lf 3440925) (lf 8191102047635353419796) (lf 3440925) (lf 3440925)))) (node (node (node (lf 188423) (lf 3375445) (lf 6789194543922755797030) (lf 188423)) (node (lf 12416589961) (lf 85766202163224) (lf 12416589961) (lf 12416589961)) (node (lf 7896134315035445444742) (lf 9150539933640156676168) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9224444023324234498250) (lf 134706147213392) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1140957193) (lf 3359103) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 9371756723147742019612) (lf 11879702699) (lf 11879702699)) (node (lf 7449747535) (lf 9372063008604333998182) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 828737105206640648) (lf 2056371) (lf 2056371))) (node (node (lf 18143619768341) (lf 98965375156276) (lf 18143619768341) (lf 18143619768341)) (node (lf 16577454247) (lf 9371972904725949218860) (lf 16577454247) (lf 16577454247)) (node (lf 135804116066455) (lf 1130491477466808342) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 765688907835981836) (lf 3162371) (lf 3162371))) (node (node (lf 6375612447) (lf 1117002667811340360) (lf 6375612447) (lf 6375612447)) (node (lf 35737953509409) (lf 9150548933142830039098) (lf 35737953509409) (lf 35737953509409)) (node (lf 15772459235) (lf 1130511269750145062) (lf 15772459235) (lf 15772459235)) (node (lf 3227943) (lf 8191246162823429537812) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286739) (lf 3473717) (lf 82470352060438) (lf 286739)) (node (lf 11476967587) (lf 1035944471856726100) (lf 11476967587) (lf 11476967587)) (node (lf 55530236715075) (lf 1117002666804314176) (lf 55530236715075) (lf 55530236715075)) (node (lf 9003074083391570215076) (lf 138000118644778) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 614411) (lf 3342687) (lf 7453340383171314171946) (lf 614411)) (node (lf 129205167022243) (lf 1116991671687872536) (lf 129205167022243) (lf 129205167022243)) (node (lf 110514207752328) (lf 9150548943038434689100) (lf 110514207752328) (lf 110514207752328)) (node (lf 13503584176538449985582) (lf 6124985639985762959368) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 3422724115) (lf 117656804573208) (lf 3422724115) (lf 3422724115)) (node (lf 1450157) (lf 9371900838335818137628) (lf 1450157) (lf 1450157)) (node (lf 1728595) (lf 1130514566271811592) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 5903624713299868942348) (lf 17114783959) (lf 17114783959))) (node (node (lf 85232590831888008332066826) (lf 981886982408585274) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 7896107282434980642868) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 1130494776270176282) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260685) (lf 909804097522712588) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3522881) (lf 7305793443383040573466) (lf 1335443)) (node (lf 11611185285) (lf 1053962168901124186) (lf 11611185285) (lf 11611185285)) (node (lf 125907840344261) (lf 1144030862041055296) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 1130514569895690302) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552966797) (lf 3391851) (lf 882806687403638840) (lf 112711552966797)) (node (lf 103915728511147) (lf 963880277192015896) (lf 103915728511147) (lf 103915728511147)) (node (lf 129207314768067) (lf 9150639019429028773972) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773485231) (lf 7305604282303086018568) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 29139004497941) (lf 954848892238331932) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824083) (lf 837764092986343468) (lf 12550824083) (lf 12550824083)) (node (lf 186922681647172) (lf 1130496974353940492) (lf 186922681647172) (lf 186922681647172)) (node (lf 2056413) (lf 7453160222693544607756) (lf 2056413) (lf 2056413))) (node (node (lf 18143888187405) (lf 116557561364544) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227823600260169882) (lf 8634103146174271488052) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832804045) (lf 1130496975696117792) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 7305631310497920057364) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000343173) (lf 3375437) (lf 7453277329477995986980) (lf 10000343173)) (node (lf 1892519) (lf 1117019159478976523) (lf 1892519) (lf 1892519)) (node (lf 56630687899719) (lf 1053968763756265536) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076604459) (lf 1130525565549002822) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81605370723245044590002182) (lf 3539315) (lf 107759119499332) (lf 81605370723245044590002182)) (node (lf 8707709976289488437388) (lf 1144039658134208536) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871693) (lf 9371981937213971415130) (lf 130305886871693) (lf 130305886871693)) (node (lf 1666396739890462770) (lf 7010528434717234380808) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 954862087049461892) (lf 954857684640038923) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857884217955877012) (lf 8486421102795223040044) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967038163) (lf 1130504671472320532) (lf 14967038163) (lf 14967038163)) (node (lf 140204310388959) (lf 7010501415318493364236) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 103914654638221) (lf 136347495432203) (lf 103914654638221) (lf 103914654638221)) (node (lf 11732696719620923834398) (lf 1144016568389730362) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 140202699612375) (lf 1130512369127571492) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178785) (lf 7305739396888977145876) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1237127) (lf 3490133) (lf 7453313359374526644262) (lf 1237127)) (node (lf 101166211170440) (lf 1116978477548142616) (lf 101166211170440) (lf 101166211170440)) (node (lf 8486466157489704943750) (lf 8486466154184659615816) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444022773874507946) (lf 1130534363252768862) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 2214731785) (lf 126452897726475) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 900805692213428252) (lf 11745452199) (lf 11745452199)) (node (lf 6375989319) (lf 1103463281693196296) (lf 6375989319) (lf 6375989319)) (node (lf 9224480056518695862450) (lf 882780299124572168) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 31338296188951) (lf 954862082686615563) (lf 31338296188951) (lf 31338296188951)) (node (lf 1107989974287270054) (lf 9371999926323713490988) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16711868629) (lf 1103475377260806166) (lf 16711868629) (lf 16711868629)) (node (lf 3252619) (lf 7453277316283856453644) (lf 3252619) (lf 3252619))) (node (node (lf 4228112407) (lf 963882479503720524) (lf 4228112407) (lf 4228112407)) (node (lf 11806208975238511067168) (lf 9371927876426256826426) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15504007363) (lf 1130514568285077542) (lf 15504007363) (lf 15504007363)) (node (lf 3195179) (lf 909808495569223700) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 7453205266386399789082) (lf 1106053)) (node (lf 12013887651) (lf 1117009265149542484) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 981896874993221696) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 1130514568956166192) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1663115) (lf 3424613) (lf 891806190077001770) (lf 1663115)) (node (lf 8633913990596238000266) (lf 1116994970222805016) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 58829979607107) (lf 9150611993433217990732) (lf 58829979607107) (lf 58829979607107)) (node (lf 17114718443) (lf 7453151213295266594824) (lf 17114718443) (lf 17114718443))) (node (node (lf 10403094675) (lf 126452897726488) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 8486529180390187106332) (lf 3959857203) (lf 3959857203)) (node (lf 5839151123) (lf 134699302060040) (lf 5839151123) (lf 5839151123)) (node (lf 2023639) (lf 6493920523659648335884) (lf 2023639) (lf 2023639))) (node (node (lf 120407060603027) (lf 1053944576715079738) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814563866) (lf 8633995059783214399540) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224371956933029675210) (lf 1130507970409906202) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211535) (lf 5903651739295679725588) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3227973) (lf 6789149504627947126816) (lf 1089541)) (node (lf 15369281669) (lf 1144034160575987719) (lf 15369281669) (lf 15369281669)) (node (lf 125908377247941) (lf 1053959967663112256) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071983720075411622) (lf 138001460822078) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7527046286980976582794) (lf 3539307) (lf 891813888269008952) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 1035940071326973976) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058123378647646346) (lf 9371927891819419615318) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040960177) (lf 720650712538939400) (lf 16040960177) (lf 16040960177))) (node (node (lf 83417800140907063963435012) (lf 1035913685531148316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638464533) (lf 963864884029161516) (lf 31339638464533) (lf 31339638464533)) (node (lf 186922681532436) (lf 137998105182220) (lf 186922681532436) (lf 186922681532436)) (node (lf 2007229) (lf 6125012663782550487052) (lf 2007229) (lf 2007229))) (node (node (lf 1279038238836817932) (lf 119852807749643) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058221) (lf 9150620987438333214772) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451415) (lf 1103492970118201376) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 8781370836397368541204) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074117765) (lf 3490125) (lf 882795692287361060) (lf 11074117765)) (node (lf 12416508069) (lf 1117021359509012586) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768226848774) (lf 1144042956669141056) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630361895557480490) (lf 1130534361642156102) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695889) (lf 3424633) (lf 999907975907491910) (lf 1695889)) (node (lf 4228259887) (lf 1144050653250650136) (lf 4228259887) (lf 4228259887)) (node (lf 1062962225558880396) (lf 8634112179761805312100) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007251) (lf 8191120055436793167880) (lf 2007251) (lf 2007251))) (node (node (lf 47830836387863) (lf 1053936877918584843) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819308695) (lf 9150539918246993887276) (lf 12819308695) (lf 12819308695)) (node (lf 16577716439) (lf 1130512368053829652) (lf 16577716439) (lf 16577716439)) (node (lf 1148555360443678942) (lf 738667311682322444) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8117288054694580748428) (lf 139647305891904) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 140200551866543) (lf 8412616119798322495546) (lf 140200551866543) (lf 140200551866543)) (node (lf 1810593) (lf 1130525563267301412) (lf 1810593) (lf 1810593)) (node (lf 3293473) (lf 828743702276407316) (lf 3293473) (lf 3293473)))) (node (node (node (lf 9739988966106397196292) (lf 3424599) (lf 8781478932684030279718) (lf 9739988966106397196292)) (node (lf 32438747504683) (lf 1116987273641295896) (lf 32438747504683) (lf 32438747504683)) (node (lf 40136939708425) (lf 9150566955237920948296) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726061) (lf 6051162634893771505672) (lf 15906726061) (lf 15906726061))) (node (node (lf 5436088337) (lf 94567060045848) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 1026906483658850332) (lf 16040452263) (lf 16040452263)) (node (lf 14966972619) (lf 1130491476527284232) (lf 14966972619) (lf 14966972619)) (node (lf 2007221) (lf 891787498379329544) (lf 2007221) (lf 2007221))) (node (node (lf 31337759285257) (lf 1026919680415924276) (lf 31337759285257) (lf 31337759285257)) (node (lf 1107989973884518550) (lf 9150422829054728552500) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 2040021) (lf 1103489670912180246) (lf 2040021) (lf 2040021)) (node (lf 3350935) (lf 7453313345080875483148) (lf 3350935) (lf 3350935))) (node (node (lf 35736342732825) (lf 1026932874555457612) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033746499) (lf 9150620990736868098106) (lf 5033746499) (lf 5033746499)) (node (lf 8634112179769926238370) (lf 134701315325990) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3440941) (lf 7305604289999667413014) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 7453250300183650320406) (lf 155653)) (node (lf 10805813393) (lf 1117004865827602439) (lf 10805813393) (lf 10805813393)) (node (lf 13624729795) (lf 918844280247222336) (lf 13624729795) (lf 13624729795)) (node (lf 1603336999258325028) (lf 1130507971483648042) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 13490004101) (lf 3473755) (lf 6789194546121779052586) (lf 13490004101)) (node (lf 90068884478223274941366282) (lf 918833285130780696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 8634112164368642523208) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676909) (lf 7453115184498247565320) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715081) (lf 9328656408) (lf 10805715081) (lf 10805715081)) (node (lf 1369121227842879504) (lf 7896107269240841109532) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1071978770998051014) (lf 1103483072902791176) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8523800679) (lf 909801898499457032) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 1116991672695062580) (lf 1269787) (lf 1269787)) (node (lf 66524816023577) (lf 981883680853590068) (lf 66524816023577) (lf 66524816023577)) (node (lf 1558297154224275530) (lf 1130525562327777302) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227913) (lf 7453367388276404027404) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1138823) (lf 3522875) (lf 7305658335394219212826) (lf 1138823)) (node (lf 55528894275589) (lf 1117010364392734806) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926681115943860034904068) (lf 1144026463994478656) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563847118798918) (lf 134702523088952) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000834017446539126980612) (lf 3408231) (lf 7453376415266868084784) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 119852807749656) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813212455107) (lf 9150548947436481200212) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040911023) (lf 6272568599774962565128) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 136347495104523) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 9371999917527620468764) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 1130484879725854732) (lf 14698602707) (lf 14698602707)) (node (lf 16712130745) (lf 7453151215494289850380) (lf 16712130745) (lf 16712130745))) (node (node (lf 981886983818403978) (lf 109955995140107) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 105015911276699) (lf 9150539922645040398388) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810651) (lf 1130525562596212762) (lf 1810651) (lf 1810651)) (node (lf 3178773) (lf 693635711844433940) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 891800692518862880) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 1053967666459263076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7822338331541218279556) (lf 1053962166686400576) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273498697) (lf 1130525565414785092) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647185) (lf 3342703) (lf 999900279326097464) (lf 647185)) (node (lf 103915460010125) (lf 1144030862041055256) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 9371981935014948159574) (lf 42336231399437) (lf 42336231399437)) (node (lf 1933488) (lf 6272640657369000624136) (lf 1933488) (lf 1933488))) (node (node (lf 99516339626117) (lf 837764092583575563) (lf 99516339626117) (lf 99516339626117)) (node (lf 1387139475112755220) (lf 1116987273641459756) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14832803989) (lf 1103464382010146836) (lf 14832803989) (lf 14832803989)) (node (lf 2089087) (lf 8191048000041778364428) (lf 2089087) (lf 2089087))) (node (node (lf 121506840682651) (lf 126452897726528) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738356244527) (lf 918836583665762362) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967070935) (lf 134700912672800) (lf 14967070935) (lf 14967070935)) (node (lf 3326235) (lf 738671709728833556) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7231862348606289805445) (lf 3260753) (lf 6789167522324991524902) (lf 7231862348606289805445)) (node (lf 12416589989) (lf 1144050653250650123) (lf 12416589989) (lf 12416589989)) (node (lf 127007486173379) (lf 9371864833728054919240) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407411962027) (lf 138003608223824) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 7822230220953321111580) (lf 4228243495) (lf 4228243495)) (node (lf 5436465227) (lf 9372063007504822370404) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 7231952413996934955016) (lf 2023603) (lf 2023603))) (node (node (lf 10256777031044682629126) (lf 1144008872681259052) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819259543) (lf 8634058105779951190060) (lf 12819259543) (lf 12819259543)) (node (lf 135804653068487) (lf 1103466581167652886) (lf 135804653068487) (lf 135804653068487)) (node (lf 1040505) (lf 7231889365801174908940) (lf 1040505) (lf 1040505))) (node (node (lf 2214846491) (lf 1026930675263766600) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 9150503897146556252218) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778806339) (lf 1103483074916057126) (lf 6778806339) (lf 6778806339)) (node (lf 3309861) (lf 8191237155624174780436) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3375413) (lf 891795194960723990) (lf 155659)) (node (lf 2885984291) (lf 1026937269984591883) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 1026930672914726976) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820260036) (lf 138000118448170) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 106507) (lf 3244383) (lf 7305739408983605051434) (lf 106507)) (node (lf 102815948431523) (lf 1026919677798285336) (lf 102815948431523) (lf 102815948431523)) (node (lf 110514274869385) (lf 8634031101774372962380) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438291503) (lf 5682263782215928414216) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1204243) (lf 112159514787864) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 8412670146501176623132) (lf 11879702701) (lf 11879702701)) (node (lf 1513254010252525584) (lf 1103490769484300296) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16712130791) (lf 1071931485487693832) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738740763) (lf 102258876825611) (lf 50031738740763) (lf 50031738740763)) (node (lf 2039993) (lf 1116991671687970868) (lf 2039993) (lf 2039993)) (node (lf 12765570287405265141786) (lf 1103469879971020826) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178765) (lf 891789699013197836) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3309887) (lf 7453250302382673575962) (lf 1204363)) (node (lf 12148056227) (lf 1026940571136852058) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311491) (lf 1035944469373550656) (lf 125907840311491) (lf 125907840311491)) (node (lf 127008828350631) (lf 1130511271360757822) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293082253) (lf 3309929) (lf 855785091249979448) (lf 95118293082253)) (node (lf 1351104630041640972) (lf 136347495432216) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129207314784459) (lf 9150611997831264501844) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411994831) (lf 675614716265152520) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1220629) (lf 85770967187484) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 8633886968994110799916) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 1130493675819008012) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 8781316788803793485836) (lf 2056411) (lf 2056411))) (node (node (lf 18143888236565) (lf 112159514787904) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227824150620029082) (lf 8634058110177997701172) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810645) (lf 1103472079396962336) (lf 1810645) (lf 1810645)) (node (lf 3227927) (lf 6272613642368306118676) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630683653) (lf 3195211) (lf 7231889378995314442276) (lf 4630683653)) (node (lf 15503515811) (lf 1144039659006836836) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172896167501956) (lf 1053967664244621376) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1621361843598311496) (lf 134703462613062) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 385055) (lf 3424627) (lf 8191246189211708604484) (lf 385055)) (node (lf 8707655931444491223180) (lf 1144034160575987736) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871749) (lf 8634103167064992415834) (lf 130305886871749) (lf 130305886871749)) (node (lf 811091) (lf 747672311913824264) (lf 811091) (lf 811091))) (node (node (lf 810733704834072708) (lf 94567328645164) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857885867424759972) (lf 9150485875051465343020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641372183) (lf 1130494775867523092) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523604031) (lf 7305631306099873546252) (lf 8523604031) (lf 8523604031))) (node (node (lf 103914386186381) (lf 128649974513675) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823216705583) (lf 1035930175722225722) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587351) (lf 1130507971080994852) (lf 17114587351) (lf 17114587351)) (node (lf 3473693) (lf 747678908983590932) (lf 3473693) (lf 3473693)))) (node (node (node (lf 319495) (lf 3391829) (lf 7010591501604692099110) (lf 319495)) (node (lf 828759099600830600) (lf 900805692213133336) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8486430125394151096454) (lf 9371900862525073948744) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023324234498218) (lf 138004682096720) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 2214731789) (lf 3383707) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 837755296893321244) (lf 11879702695) (lf 11879702695)) (node (lf 5302214727) (lf 9372063010803357253738) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 7305766411889671651336) (lf 1859795) (lf 1859795))) (node (node (lf 13745439023113) (lf 900818886352863243) (lf 13745439023113) (lf 13745439023113)) (node (lf 16577454231) (lf 9150620983040286703660) (lf 16577454231) (lf 16577454231)) (node (lf 9076798001593970114710) (lf 1103472078725873686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 8191120057635816423436) (lf 3187075) (lf 3187075))) (node (node (lf 2080595991) (lf 1117002666804314123) (lf 2080595991) (lf 2080595991)) (node (lf 4362543153) (lf 8486484160886587736122) (lf 4362543153) (lf 4362543153)) (node (lf 15369789635) (lf 1103490771497566246) (lf 15369789635) (lf 15369789635)) (node (lf 3260711) (lf 891794097059708948) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548883) (lf 3506485) (lf 6125039693076896153626) (lf 548883)) (node (lf 12013838499) (lf 1053958868151468043) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 1144024264971190336) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008066820014244) (lf 1130534359763107882) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1155211) (lf 3514795) (lf 7305793452179133595690) (lf 1155211)) (node (lf 6862972516324592599178) (lf 1144013269854748696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 9150566957436944203852) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 6272559592575707807752) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5570207763) (lf 119855827861528) (lf 5570207763) (lf 5570207763)) (node (lf 11879686289) (lf 9371909845535072895004) (lf 11879686289) (lf 11879686289)) (node (lf 5839167571) (lf 134699301863432) (lf 5839167571) (lf 5839167571)) (node (lf 2089207) (lf 6051198665889813790732) (lf 2089207) (lf 2089207))) (node (node (lf 85232590957989897477251082) (lf 981886982677020730) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 32439015923739) (lf 8633977045384704884788) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066907) (lf 1130496975293464602) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293453) (lf 8781559983183671934988) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3547567) (lf 7453376403172240179226) (lf 1597587)) (node (lf 15369347237) (lf 1117012563415990362) (lf 15369347237) (lf 15369347237)) (node (lf 125908377215173) (lf 981902372551442496) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805189808295) (lf 138001460625470) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 6346382602072256233604) (lf 3441003) (lf 882806689014251576) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 981894675969933336) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043708269824413548682) (lf 9371999948313946046548) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203773452495) (lf 8191047997842755108872) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46731190542357) (lf 981870490002604060) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 900814488306450476) (lf 1482805) (lf 1482805)) (node (lf 186922681647124) (lf 1130507969470382092) (lf 186922681647124) (lf 186922681647124)) (node (lf 2056381) (lf 675616915288408076) (lf 2056381) (lf 2056381))) (node (node (lf 10477894764999764770828) (lf 117656804573248) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12685107381) (lf 9150611980239078457396) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 1103483074513403936) (lf 14832803997) (lf 14832803997)) (node (lf 3408153) (lf 7453205263087864905748) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 792723701350400036) (lf 11074084997)) (node (lf 15503515811) (lf 1117019160754192486) (lf 15503515811) (lf 15503515811)) (node (lf 56630687883331) (lf 1117019159478976576) (lf 56630687883331) (lf 56630687883331)) (node (lf 1630363545429098570) (lf 134703462809670) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187979) (lf 3252619) (lf 8781560015069509140550) (lf 1187979)) (node (lf 1433647) (lf 1117019159478976536) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 9150639022727563657306) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023669) (lf 7305676339897124077576) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957683957892) (lf 981879286095626284) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424645268) (lf 9150503889449974857772) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134471) (lf 1103486372243030036) (lf 14430134471) (lf 14430134471)) (node (lf 140204310388927) (lf 7231862344203410636812) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 121506840682637) (lf 136348770959424) (lf 121506840682637) (lf 121506840682637)) (node (lf 11732696719070832476190) (lf 7822320309438543102010) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1144036915530088654) (lf 1130514568150859812) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3211553) (lf 7453313349478921994260) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1368199) (lf 3539285) (lf 828753596270444582) (lf 1368199)) (node (lf 101166882275464) (lf 1144000075715018776) (lf 101166882275464) (lf 101166882275464)) (node (lf 1646665) (lf 8634040106774604464200) (lf 1646665) (lf 1646665)) (node (lf 1941739) (lf 134706147213416) (lf 1941739) (lf 1941739))) (node (node (lf 3288473609) (lf 136348770959367) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 918820090991345692) (lf 12819226795) (lf 12819226795)) (node (lf 7449731143) (lf 1103464381204840456) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 8191237149027105013768) (lf 2040053) (lf 2040053))) (node (node (lf 31337759301641) (lf 954862086377865268) (lf 31337759301641) (lf 31337759301641)) (node (lf 1107989974287270038) (lf 9372062976718496792620) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1761481) (lf 1130496975025029142) (lf 1761481) (lf 1761481)) (node (lf 3293443) (lf 792710507210866700) (lf 3293443) (lf 3293443))) (node (node (lf 6375596055) (lf 981896878281670732) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 8486529196882861523002) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 134701315129382) (lf 15504007331) (lf 15504007331)) (node (lf 3244331) (lf 81370840432660) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 6272631660065350516762) (lf 1138821)) (node (lf 15235113123) (lf 1026938371845161046) (lf 15235113123) (lf 15235113123)) (node (lf 46734412128261) (lf 1026932871938015296) (lf 46734412128261) (lf 46734412128261)) (node (lf 61029942616103) (lf 138000521101360) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155085) (lf 3457381) (lf 891806191687614506) (lf 1155085)) (node (lf 8633913991695749628042) (lf 109955995140120) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99739700883462732043010058) (lf 9371972922318135263308) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 666607517010395144) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013707411) (lf 126453166161944) (lf 12013707411) (lf 12013707411)) (node (lf 3557187619) (lf 9150611967044938924060) (lf 3557187619) (lf 3557187619)) (node (lf 14430150867) (lf 137997836943368) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 6789068428839538032652) (lf 2039929) (lf 2039929))) (node (node (lf 120409073885339) (lf 1116994971229945914) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414162721943142426) (lf 9150503893848021368884) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224371956933029675162) (lf 1130511268944838682) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244303) (lf 6125012668180596998164) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3342661) (lf 747685504442744864) (lf 872488965)) (node (lf 125906229502117) (lf 1144034161180262490) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 1117010363385823296) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108012517094375590) (lf 1130534361105285182) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7527046286980775231620) (lf 3162479) (lf 8781541992974418231352) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 1117004865827602456) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634058124478159274122) (lf 8634103164865969160278) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1949932) (lf 720650714149552136) (lf 1949932) (lf 1949932))) (node (node (lf 83418980732527781374738436) (lf 1116978478555529244) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1387139475112869924) (lf 981879282807078956) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295916741) (lf 1130525561656688652) (lf 14295916741) (lf 14295916741)) (node (lf 1941725) (lf 6272586616372495335436) (lf 1941725) (lf 1941725))) (node (node (lf 1279039888305586188) (lf 119856096297024) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685058205) (lf 9150639001836842729524) (lf 12685058205) (lf 12685058205)) (node (lf 12913148743045081579550) (lf 1130514567882424352) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195163) (lf 6789140490831622602772) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221601413) (lf 3539277) (lf 8191237164420267802660) (lf 13221601413)) (node (lf 11208532105) (lf 1117021358502264843) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821735768159698950) (lf 1144050653250650176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407546245323) (lf 138002265931850) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1433739) (lf 3449251) (lf 8781650087062056714310) (lf 1433739)) (node (lf 7449485359) (lf 774704902110019612) (lf 7449485359) (lf 7449485359)) (node (lf 1062970472097464460) (lf 9150621013826612281444) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007219) (lf 765686710423339016) (lf 2007219) (lf 2007219))) (node (node (lf 10256524826167014998022) (lf 1053936880133685292) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16577454265) (lf 9371900847131911159852) (lf 16577454265) (lf 16577454265)) (node (lf 14967038103) (lf 1130514567077117972) (lf 14967038103) (lf 14967038103)) (node (lf 1148555360443678910) (lf 6789149493632830849036) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 8117414157133615939732) (lf 918844284206678088) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17114325167) (lf 8486403096093294919738) (lf 17114325167) (lf 17114325167)) (node (lf 14899970208) (lf 134701181108260) (lf 14899970208) (lf 14899970208)) (node (lf 3326241) (lf 7231979442191768993812) (lf 3326241) (lf 3326241)))) (node (node (node (lf 79791760533807327459983364) (lf 3490135) (lf 7453376409769309945894) (lf 79791760533807327459983364)) (node (lf 58826892337187) (lf 1144008871808172056) (lf 58826892337187) (lf 58826892337187)) (node (lf 57729796874311) (lf 9371927884122838220872) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941733) (lf 6272523563778688778248) (lf 1941733) (lf 1941733))) (node (node (lf 5436219409) (lf 94567328481304) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 1035913683047809052) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 1130493675550572552) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 8191246156226359771144) (lf 2023543) (lf 2023543))) (node (node (lf 31338296188937) (lf 1035926879402246196) (lf 31338296188937) (lf 31338296188937)) (node (lf 1515577) (lf 900818886352961588) (lf 1515577) (lf 1515577)) (node (lf 2040009) (lf 1130512368188047382) (lf 2040009) (lf 2040009)) (node (lf 3514795) (lf 828739302619283468) (lf 3514795) (lf 3514795))) (node (node (lf 87045020344130017658339344) (lf 1035940073541779532) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13356277955) (lf 9371981919621785370682) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 137999850209318) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 6125039690877872898070) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 286725) (lf 3244337) (lf 7305793441184017317910) (lf 286725)) (node (lf 10805805200) (lf 1117004865827602443) (lf 10805805200) (lf 10805805200)) (node (lf 14161600707) (lf 954873077803057216) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727093284) (lf 1130511270018580522) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 13490069641) (lf 3490139) (lf 7305703380186586021930) (lf 13490069641)) (node (lf 90068884532267570048622602) (lf 954862082686615576) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 57729259970569) (lf 9150620998433449492552) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906480301) (lf 630578719991365640) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456905) (lf 109960223064088) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 9150485866255372320796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1513254010252525640) (lf 1130504670667014152) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 8523800663) (lf 999873890375827464) (lf 8523800663) (lf 8523800663))) (node (node (lf 32437673631771) (lf 1116991671687872523) (lf 32437673631771) (lf 32437673631771)) (node (lf 1405158271937314840) (lf 1026919677798383668) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1558297154224275482) (lf 134700241584150) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260681) (lf 8191237151226128269324) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204359) (lf 3162431) (lf 6494019610548032061466) (lf 1204359)) (node (lf 10773132750418740527108) (lf 1117010363385823243) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713432342723) (lf 963886874261880896) (lf 112713432342723) (lf 112713432342723)) (node (lf 108203214782563847118798886) (lf 138001057972280) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000834017453136398098442) (lf 3457383) (lf 891809488611885104) (lf 81000834017453136398098442)) (node (lf 26941055082509) (lf 125351036977176) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410416455883) (lf 9150566961834990714964) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718415) (lf 6789077433839769534472) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013756563) (lf 136348770959384) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 9372062967922403770396) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 1103464381473275916) (lf 14430134467) (lf 14430134467)) (node (lf 136905708437688) (lf 666609716033650700) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 8043618171440365453450) (lf 109960491499584) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911211163) (lf 9371900851529957670964) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853205) (lf 134700510019610) (lf 14832853205) (lf 14832853205)) (node (lf 3195157) (lf 8781343814799604269076) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 891800694129475616) (lf 2483134469)) (node (lf 1324114368157466630) (lf 1117018059967332363) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8412634141899923931268) (lf 1117012562409111616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 134703328591940) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 253963) (lf 3482023) (lf 1071957873766760504) (lf 253963)) (node (lf 130303739076749) (lf 1026938369496236056) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 9150639020528540401750) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 6789149491433807593480) (lf 974947) (lf 974947))) (node (node (lf 117108525670533) (lf 837764098019508268) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517816152213) (lf 1144008871808335916) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295802005) (lf 1103469879568367636) (lf 14295802005) (lf 14295802005)) (node (lf 8523800639) (lf 8781343810401557757964) (lf 8523800639) (lf 8523800639))) (node (node (lf 86322065875085) (lf 126450682822667) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244511) (lf 954865381221597242) (lf 35738356244511) (lf 35738356244511)) (node (lf 14967070927) (lf 1103473179177041956) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 6789149498030877360148) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3293521) (lf 7231889380094826070054) (lf 1105927)) (node (lf 11879620745) (lf 1144050654123114616) (lf 11879620745) (lf 11879620745)) (node (lf 127008023044291) (lf 7896161336625625464904) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407411765419) (lf 16442523728) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 927837190414745734) (lf 3219847) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 7449468967) (lf 8412526031313100505116) (lf 7449468967) (lf 7449468967)) (node (lf 5436465223) (lf 9150639029324633423974) (lf 5436465223) (lf 5436465223)) (node (lf 2056419) (lf 7305739390291907379208) (lf 2056419) (lf 2056419))) (node (node (lf 14429642899) (lf 98965106720820) (lf 14429642899) (lf 14429642899)) (node (lf 12013854871) (lf 9150566939844758159404) (lf 12013854871) (lf 12013854871)) (node (lf 122609976533143) (lf 1130488178931875862) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040449) (lf 7305676342096147333132) (lf 1040449) (lf 1040449))) (node (node (lf 2214846487) (lf 1026930672914726923) (lf 2214846487) (lf 2214846487)) (node (lf 4362592305) (lf 9150539925943575281722) (lf 4362592305) (lf 4362592305)) (node (lf 7181492323) (lf 1130504672680280102) (lf 7181492323) (lf 7181492323)) (node (lf 3162407) (lf 882786897804951572) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286731) (lf 3391797) (lf 891795196571336726) (lf 286731)) (node (lf 2886000675) (lf 1035944471588290644) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 1035937872303685696) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099008066820260004) (lf 1130525563669954602) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 221195) (lf 3277151) (lf 7453313361573549899818) (lf 221195)) (node (lf 129205167038635) (lf 1035926877187244056) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490512009) (lf 9150539935839179931724) (lf 13490512009) (lf 13490512009)) (node (lf 13503584176538450182190) (lf 5903624711100845686792) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1543675923) (lf 116557292929048) (lf 1543675923) (lf 1543675923)) (node (lf 1450159) (lf 8634031075386093895708) (lf 1450159) (lf 1450159)) (node (lf 1513254010252492816) (lf 1130512367248523272) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2040055) (lf 5534689831825006821388) (lf 2040055) (lf 2040055))) (node (node (lf 50031738707987) (lf 102263910039610) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622837) (lf 1144013269854847028) (lf 16711622837) (lf 16711622837)) (node (lf 122610379350219) (lf 1130491477735243802) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195149) (lf 909804095912099852) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3350935) (lf 765696604417376282) (lf 1335435)) (node (lf 15369281699) (lf 1035947770123173978) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182403) (lf 1053958868151468096) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941383) (lf 1103490773108179006) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112710479126669) (lf 3342697) (lf 7305793459875714990136) (lf 112710479126669)) (node (lf 1351106279510409228) (lf 139646432968728) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120410416439491) (lf 9371972926716181774420) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411994799) (lf 675614717875765256) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 29139004465171) (lf 85766202163211) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466515) (lf 9150395803058917769260) (lf 1466515) (lf 1466515)) (node (lf 8043744303020015894674) (lf 1130494775330652172) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056379) (lf 5682272791614206427148) (lf 2056379) (lf 2056379))) (node (node (lf 18143888236557) (lf 116557292929088) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224227824150619963546) (lf 9150566944242804670516) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810637) (lf 1103473178908606496) (lf 1810637) (lf 1810637)) (node (lf 3277079) (lf 6789122476433113088020) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 7453250307880231714852) (lf 4630814725)) (node (lf 1433767) (lf 1053968763756265483) (lf 1433767) (lf 1433767)) (node (lf 1630279) (lf 1117018059967332416) (lf 1630279) (lf 1630279)) (node (lf 1621361843598295112) (lf 138001997496390) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 647199) (lf 3473779) (lf 891820485338775620) (lf 647199)) (node (lf 8707709976289488486540) (lf 1035953265466703896) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 9150612001129799385178) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 8781397851398063046664) (lf 811059) (lf 811059))) (node (node (lf 954848892909928580) (lf 900814488306286603) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002857885867424759956) (lf 9371846803936382615596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672326) (lf 1130496974890811412) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 69826438225983) (lf 7453205258689818394636) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88521223348365) (lf 128652189450304) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732417495893935505438) (lf 1053944574500143162) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 17114587343) (lf 1103489671851704356) (lf 17114587343) (lf 17114587343)) (node (lf 3490077) (lf 7453250299084138692628) (lf 3490077) (lf 3490077)))) (node (node (node (lf 581639) (lf 3424597) (lf 7231952430489609371686) (lf 581639)) (node (lf 101166882275492) (lf 1026906483658555416) (lf 101166882275492) (lf 101166882275492)) (node (lf 8486466154191170060422) (lf 8043744296414825070664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023324234301610) (lf 134705073422430) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3288473613) (lf 9059893259) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 7822257242551085383708) (lf 12819243183) (lf 12819243183)) (node (lf 6375989323) (lf 1103458883646619656) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 7305793433487435923464) (lf 1859763) (lf 1859763))) (node (node (lf 31337759301653) (lf 918833285130780683) (lf 31337759301653) (lf 31337759301653)) (node (lf 16577257623) (lf 9371981911925203976236) (lf 16577257623) (lf 16577257623)) (node (lf 1761493) (lf 1103473178237517846) (lf 1761493) (lf 1761493)) (node (lf 3195139) (lf 765688909446594572) (lf 3195139) (lf 3195139))) (node (node (lf 4228112411) (lf 1117002668079775816) (lf 4228112411) (lf 4228112411)) (node (lf 4362543137) (lf 8634058113476532584506) (lf 4362543137) (lf 4362543137)) (node (lf 15369789603) (lf 1130512369261789222) (lf 15369789603) (lf 15369789603)) (node (lf 3309863) (lf 8781541973183208931348) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548899) (lf 3522869) (lf 6272613645666841002010) (lf 548899)) (node (lf 15235063971) (lf 1117009264881107028) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 954875276826345536) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 1130507971886301232) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 3375461) (lf 7453367404769078444074) (lf 1269899)) (node (lf 8633859947400709554314) (lf 102258876825624) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50032947060803) (lf 9371927886321861476428) (lf 50032947060803) (lf 50032947060803)) (node (lf 110621361574202983892762670) (lf 6789068426640514777096) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1812127763) (lf 119856096296984) (lf 1812127763) (lf 1812127763)) (node (lf 1450129) (lf 9150566931048665137180) (lf 1450129) (lf 1450129)) (node (lf 6107603027) (lf 137997836746760) (lf 6107603027) (lf 6107603027)) (node (lf 16577781975) (lf 6124985642184786214924) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590957989897410068490) (lf 1026922976333217803) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629418) (lf 9150485879449511854132) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245001371) (lf 1130500273828397082) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 5903633724897170210836) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597603) (lf 3178821) (lf 891797393983979546) (lf 1597603)) (node (lf 12148056197) (lf 1117012562409111563) (lf 12148056197) (lf 12148056197)) (node (lf 117111478853765) (lf 1026938369496236096) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365720846534) (lf 1130525565012131902) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7526974222789667537028) (lf 3457387) (lf 891813886658396216) (lf 7526974222789667537028)) (node (lf 130304007577771) (lf 1117002666804314136) (lf 130304007577771) (lf 130304007577771)) (node (lf 8634004080183119200394) (lf 9372062998708729348180) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203773452463) (lf 6789122469836043321352) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801155093) (lf 1035913685262712860) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579237) (lf 918828887084367916) (lf 31339638579237) (lf 31339638579237)) (node (lf 1531270608053633044) (lf 1130512367516958732) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007277) (lf 5903651734897633214476) (lf 2007277) (lf 2007277))) (node (node (lf 1279039888305635348) (lf 117657073008704) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685107373) (lf 9371972909123995729972) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 1130507970812559392) (lf 14832738461) (lf 14832738461)) (node (lf 3490073) (lf 720657309608706068) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221568645) (lf 3440973) (lf 828752498369429540) (lf 13221568645)) (node (lf 15503581351) (lf 1144040757645852683) (lf 15503581351) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 1144040757645852736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545429098538) (lf 138001997692998) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1187975) (lf 3375481) (lf 999907975236288582) (lf 1187975)) (node (lf 3288719403) (lf 1144040757645852696) (lf 3288719403) (lf 3288719403)) (node (lf 1062970472097464516) (lf 9371999951612480929882) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056437) (lf 7453250292487068925960) (lf 2056437) (lf 2056437))) (node (node (lf 954862087519248516) (lf 1035922479140667403) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12416606375) (lf 9371864818334892130348) (lf 12416606375) (lf 12416606375)) (node (lf 14430134423) (lf 1130507970007253012) (lf 14430134423) (lf 14430134423)) (node (lf 140204310257855) (lf 7453223273088327909388) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 103914386137229) (lf 139647037456448) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325103) (lf 7896107285733515526202) (lf 12819325103) (lf 12819325103)) (node (lf 1827037) (lf 137999715794980) (lf 1827037) (lf 1827037)) (node (lf 3244321) (lf 828743700665794580) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1630343) (lf 3359063) (lf 8191183122324250886182) (lf 1630343)) (node (lf 101166882259080) (lf 94562295316504) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535120453701) (lf 9150548940839411433544) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726117) (lf 138004682096744) (lf 15906726117) (lf 15906726117))) (node (node (lf 5435957257) (lf 85770966892568) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 954848888547180572) (lf 16040452267) (lf 16040452267)) (node (lf 7449862223) (lf 1130488177992351752) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 882780300735184904) (lf 2007269) (lf 2007269))) (node (node (lf 18143619751945) (lf 981883684142137396) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107986675349635222) (lf 837768491032854580) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2040023) (lf 1103483073842315286) (lf 2040023) (lf 2040023)) (node (lf 3318163) (lf 7231952416195958210572) (lf 3318163) (lf 3318163))) (node (node (lf 6375858207) (lf 1026932874287022156) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 9150611983537613340730) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 137999850012710) (lf 15772442819) (lf 15772442819)) (node (lf 3309867) (lf 999880488116797460) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 6493992588950267789338) (lf 1204357)) (node (lf 8338730055520019054755) (lf 1035945571099918422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926090784102505085681668) (lf 1035940071326974016) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 1130525564072607792) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 42334217805837) (lf 3506533) (lf 909820588586516522) (lf 42334217805837)) (node (lf 1417261) (lf 112155286831128) (lf 1417261) (lf 1417261)) (node (lf 99740291179273090748661770) (lf 9150621000632472748108) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 8191020976244990836744) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161191059) (lf 128652189450264) (lf 14161191059) (lf 14161191059)) (node (lf 3557187603) (lf 9371972895929856196636) (lf 3557187603) (lf 3557187603)) (node (lf 14698586323) (lf 1103512759717183496) (lf 14698586323) (lf 14698586323)) (node (lf 8121147449) (lf 7010429357724455305228) (lf 8121147449) (lf 8121147449))) (node (node (lf 120409073868947) (lf 1116994970222805003) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559979) (lf 9371864822732938641460) (lf 105016045559979) (lf 105016045559979)) (node (lf 9224371956933029609626) (lf 1130512368456482842) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260687) (lf 6272586620770541846548) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 7453250305681208459296) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 1144034161448697946) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 1144031961552699456) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720617126) (lf 1103490773510832196) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 139275) (lf 3244399) (lf 909828285167910968) (lf 139275)) (node (lf 103915460059277) (lf 1026937269984591896) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 9150611998930776129622) (lf 1679437) (lf 1679437)) (node (lf 15973843120) (lf 6272631650169745866760) (lf 15973843120) (lf 15973843120))) (node (node (lf 99516339626131) (lf 1116978477548142603) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387139475112869908) (lf 1026915279751872556) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295916693) (lf 134699570495500) (lf 14295916693) (lf 14295916693)) (node (lf 1941693) (lf 6493947545257412608012) (lf 1941693) (lf 1941693))) (node (node (lf 88521223397525) (lf 125353386082368) (lf 88521223397525) (lf 88521223397525)) (node (lf 12684992669) (lf 9371999930721760002100) (lf 12684992669) (lf 12684992669)) (node (lf 12913288357382577569822) (lf 134700912476192) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244315) (lf 7010501419716539875348) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074183301) (lf 3178833) (lf 8781532974780047196196) (lf 11074183301)) (node (lf 12416589991) (lf 1117021359777448042) (lf 12416589991) (lf 12416589991)) (node (lf 127007083520195) (lf 7896125307828606435400) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407546245291) (lf 1130525565817438282) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1695883) (lf 3473785) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 9371720694350722990108) (lf 3154468903) (lf 3154468903)) (node (lf 8707854107422429315212) (lf 9371981942711529554020) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056439) (lf 8781415865796572561416) (lf 2056439) (lf 2056439))) (node (node (lf 84023517438318590189256710) (lf 1116987273641295883) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416508055) (lf 8634040091381441675308) (lf 12416508055) (lf 12416508055)) (node (lf 16577650887) (lf 137998642053140) (lf 16577650887) (lf 16577650887)) (node (lf 1148555360443547838) (lf 7453232280287582666764) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8117414157133615939724) (lf 918844284475113544) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139650796044462) (lf 8633977048683239768122) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859683) (lf 1103512761596231716) (lf 1859683) (lf 1859683)) (node (lf 3178789) (lf 7305793440084505690132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205138888510980100) (lf 3359067) (lf 891803991053746214) (lf 9740205138888510980100)) (node (lf 58827831877675) (lf 837768490630152216) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120453641) (lf 8634103157169387765832) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941709) (lf 6493884492663606050824) (lf 1941709) (lf 1941709))) (node (node (lf 9731940489) (lf 98965375057944) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 1053928081825726492) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 1103473177297993736) (lf 14966972615) (lf 14966972615)) (node (lf 8523817079) (lf 891787499989942280) (lf 8523817079) (lf 8523817079))) (node (node (lf 10330428900450345598996) (lf 1035926879670681652) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737953542169) (lf 918833285130879028) (lf 35737953542169) (lf 35737953542169)) (node (lf 136353804878024) (lf 1130514567211335702) (lf 136353804878024) (lf 136353804878024)) (node (lf 3383707) (lf 828739304229896204) (lf 3383707) (lf 3383707))) (node (node (lf 10625473221738958618640) (lf 1035940073810214988) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13624713411) (lf 9150639005135377612858) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 1103512761730449446) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506477) (lf 6789122477532624715798) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p41969 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bac36f923b04b20dca6c8c7350dae1bac37386df0e621cac6c89249069a0dcc12987271b52183c9238bb31772190c5de52478e56491a924c6d70dce1cc4395860f07162e2c923c2231899366636b86e70e521cc43958d991b2249241c59246a4931cd436b86eb0dce1ca4398872b069a491e5df860f0446338a6ccc3c30dd61b7c394872b248e0dcc6cc82591b2e0f8462d52478e6247f613286c48f5345fc1e187a707921ea23d7d17f0dd61b7c1ba47a9a2fe1bac36f837522fe1e9c395838d0eca31623d3c6eb0dbe1ca43958375071a316c190c76919d906961cc839b06420c6c13d813b834a490c09d47a584d609a46cb82a11b2104ee14f8d9b1a1245fc6bc87a71a6a03fc8fe81a70382355c6db816b22fe35e407f91fd038236dc0f381a71aae01ac0ae87a90f5e239446087a50fda04ec8c0804b1bd209746e647a7854a0a8c6e682671c2d0696396872f2486366c04b917f1af21e9c6db81a92382046c69a8d5701d605b40d247a7a2fe35e40798171034b4914034807b0f021e0c47288e70fce1e9c8c08de9027634d415282a31b9a096470b413b812e1cb439781a71aae04ec0d581a4834f025c396872f034d491604b872d0e5e00f401f8d351aae069e08d81c7034d490e8cd924185fa0bbc8d3517b820245ea91fcd950ca6368287cd0f919ed48f65b385bb16c148ee39886c4a47318f435c523787f6006291ad16f234d488e07f91fca437062c18d92229ad7486c6b381e51ad546be06991af0fe548ce3b48b46a4631cb43958e0b22663822917c0d323ae4602916c8d50fd548ae3eb922991aa1e1290bc06d242d489e03580d323b205923b6c76d10060c22912c2dd0611488e19e915f07314886476881aa43f1cb439591331c9d487662c876518b5486e0f381ed1b1d48660299128a42f00fc03d521596e61d9c5a152139be6188c725521191ce1e3a907ce4f23ca39928c6c6d3231a225a66bc74919ad483602d80b4a4170b748f1520991ce1fca8ebd1d70fd5481e03691eaa3cb13fc8f2520583ca06bc901c0d3014648063cc88e50f1947fe02e80b8a3fb025402880b4a3f7014402981e0a3a313c427a8e4a8ef72124069877b0f451dde3f387ef0eda1ddc3c0884723a147e63ce80d28ee7034c3cc879d0eda1dcc3c0884323a3474403f51f781a611643ce91f591aa210a8f9c2bb053147c6036806f1bdd47be27d85d4a3db082414e51eb841e09128f4c3fb0a9a11728f2c72d0e5247928f3c033053947962b385d4a2ff025c8bf51e381a61e643b68803060947868998e52a3bf01ac07a817501a61e643ce876d0ee61e043d691dd80f600140ae480591ce20128ead1d501a5476e46a87aca3b31eb48ebc8d50f3947563cf912502b9474e3bb8808a3a3002422c51cf811e02446ca517b812a073c8bd51cd91ca1ea28e5c06b008203cc0b891c980f645f6069917d0f011f0646087c0a38f0bd41ef5191a3221f9a8e2c1ed02b9470e17c8376a38307048cf51bf91ca1f9a8dec8e70f7946ee472883ea373139c03781f1236f034c3cc91b58eda217c28451b381a646c63de91af91ce1e6a8d6d1a723571cbc39491a985de0f7a8d3c7310d7d46963e981fea3470ddc8d0c2f907bd467e397872d233b025c0d2519b8e5e466639483dea32f1ebc46087eca32b057403d91938f5246464728780a31f239c3d3518d91da23228c5c72f0e56461604c9184a23b026c88e51898eee1fba459c8e91165461e3f780d30eee1e828bfc72f0e5a45fa8c2c2f50531460e04b917ea303083c121517f824206a28bec8e50f3145ee02c80b4a2f31cb439584f309de45de72d91331cc545d62a38152a2e71cbc3969171812e06a28b7c72f0e5245b617e83dea2d71a843ae515fa2be206a8b4c0af09c1459e0c581b6901f23a440751638df6458a8b2c70908a6153a8b1c323069d458610b8038a2bf23b4406515d8a2e14d2466c8cd0da5456e3e5886f91ba21ba43fc87f11da1f1a8acc70b0f6f1bd4393477d8efa1eda3bfc77f10fe16128abc5330b0a4556435915391da21fa8a8c54f10d621de4768876a29f1cbc1d683af06620a5a8a6c33f102a1df44398534a2972dac3b38b3ea293451437951478f96204646e8810a28b00cc01a85faa28716dc057820503bd450610e82f7052d44fe17a8294a27b0bcc14b513b8cf216a425684d6a27314542995137803e00d42225135875a44b404c821305ea0a5a15cc21305720a522b1c5670ac604aa87dc40521f544ce04d84f9080a12f2898c119029944be18287e711ca200a1d8c72f076e0ec2896c72f0761209e4728826a25701dc236871708d544a603881050111449e422912591821eba891c3b5064a0d32890c0df01c600e210bc215042e1bca88fc07709f211aa88ec4fb0979446e1a4814ca2331af436282f1222f140c0735115823e14ba889c5af09b94446272850ca21f0414038849101114436472888aa21704640a751098b5e1382883cb45076e2f42882c6870e85440e394872b0e5e3002880c50921ff20fc87ec8e510bd43ee04d84f9096943e668985831a3143de37d82390c2943d634386e90db643ce2db83bf0e8543c62db8742a1df0bdc14c50ed84320a52875c4990cb143a646c889991d22262873c5af0e85439624c858a91d723b447550e38252068a870c5210a4600e286fc5190b09) (q (ReplayFast.packedGroup 6 0x380c04d84fd005612f2968c07323721ccc39687310e56380c17092d7013613f425c84bd01ce0ffc96884e0a5af160c0f8808f00d21ca43958e5d01ee13a406987990f3a239446a885f0fd64b5c96dc6b90c2e4b64725926923d637ca96cc4e901ee4a0296bc08f0b06397407b81f100d213a4069879d11aa210c3cd88e70fe61ef43cc88e510be1e0403980df01b61404725847f250e0a0c9658191021a005422b92d58a9605a2943c069250d4b2e0d587330e620a7c96580b50176017426b52cb9cba13a469c809f0a11380e2c181f1011e48dc9668e03246148de395872f1cba382c274809915820a7495f8209259546e60c6818f23724b5417e92371c6d4b56394872f246e47761ef8e3690134774448880906114abe2c192938e5e0f7c71951b9a526023c396872b255e026c27e84b9097e4b5416a82fd1c6a46e495852d58e621cac957809b0e5a13f425c873325a712f41ff84e10056039c968c10324754abe94985830e521cbc8b68e32a527160c396872b0e5e0e4c9578029004a00ac07080e3053a4a4a91bc08f0e561cbc1c98e0f01322b0417b92cd053a37e472f820904260b946ed80411cca01a4394872b01ee13948c380d30c2e1e6c35c88e70a021dbc91b8e52a59f397427480691c66397407b83691be64b0616f922ea55f160c0c6808f0e561cbc1c992c1255e026456082f7053a082496592cd8e5e026439582f7053a00dc39684fd09794b2e03487290e56392c72e8df30a0203dc27482e525931ae4963c617230d4b061c9818d1c074b042798583011e1ccc39687310e564afc04d84fd097212f425f803707fe138470181012586039c962c2f71c194afe034872b0e5e382c72e809915820bdc07b92bea58313cc2c1808f0e661cb4398872b0e5e4b0404d84fd097212f425f803707fe138470192c31c1a0bdc14e52c3811e46e607b847f2371380e395872f05aa0b6c073829d0206380a960c0690e561cbc6de8e0b1cba03cc04c8ac105ee4afe14e847f1be6084c1728dd5254b034c02092a4a57b49a472752bb9ce615346c552b999ae38ca95acd8b256a38f295bc74f0b7d4ad608b8393032d499e3a792668f471e8c0694c0187261ca4395872f18014ace6c285831afd499693282e105c638c49348e3ca4cb493c7028e0924d24992956d265255945de396872b22ed4ac6396872b1c6238dc89985831c654abe91885831c1d4ab670282e31c794a5e25e929707fe38b246dd1cf0e5a1ca439792ad17e6065c08b88daa55b49741c98d751c1e1d3c2a685c2a5571d3c1ea52a98e621af2953c0d3254b1e64472878100fd36ce6d981ad1a9d4a8e25f8508a54305b40af529f80d205c40af529d80d200ec03f523f827648fc6d5529b8ca6128a58cc72d0e521d3c2c18b18a4cb0b84932529981a64a5e3cc88e50f0201a494ac04308f601fa949c4bd1c154a4691488629803194c3a58c00a4d31ca43959268a51f0b841c98015002e065c24d82888ee701a43b9528da266397a945c54d244d440e0b89102a3a3474472d84ed1cc54a263cc80d2a50f001c03f5285a39e3654941c20f230d4a0623f850ea4ff49fc17382e91bd149fe70082e51c7947868f08e5ea4f71e0493d527d8ca62fba8c3d1870489335e3298cd6a4f711b423a807e919723a446586d2a4f30c4c14c5277841e0e4c14f8282a237017c88d527180d249c293ac5591c6149ce079808380d2020a938c04100f549be0b880f305b24652936ce15249a3782935c7330bb949a631986b8a4cf194c72f526585d23852931c3e50611465603491dd11221fbc1218013000e46528eec0690f121ec48ee517989ee45e28ebd1d7049120ae460882a8fef22443fb526185e21ae292ed25d1b554936109924ca4bf01cc2ae8168a4bb0e4c70a525783de023c92b483b91aa20ea92dc82f1091496604a872b0e5e0ad414c5257879e064441687c391221f0a900d20101a549563cd80d2a3630e4c06991b10321494e06990fd8a1e43f43cc525185e21af2927c09915814936395872f01320ac414d524ba45607f2924d2290f21491e0488282a41b45cc08d81e2a3db1d9c5c54ac18e561cbc560481d91d22072881c06901e6079c0fe815d1c2f476c3eb4dcd90d22dce41787969687025408182c124192b0610c82f3053929c65388133026e2c3a538cac1027229c246dcd850e9e362a440c8e9110121b646e88da90371e8406947af9b3645fc6bc47a791d221b23b6c31b067d09ee18d8398827704ec91d41a780da1cac3979181048647b46ca413b8276069c394872b0ece0c4c5b941a78e560c4c5a1413b8276440c395872f0ece2f3a09dd2430275069618d833c82771db46cd917f0f4e04ec70b81a504ca37343b39248834b1db43d78d9a82771db46cd917f1af20a7c6cb8e0504f6069440d88ed101a0a841518d35034e355c087813b06360cf41be87ae9b2f025c395872f0536364601991728edb1db41e186eb0dbe491c1e48d971b2245fc1ba52478eda0f0c3d3917f1b21365e394872b071a48720d2c6eb0dbe06941e1876d073a0c6c6c8917f0f4e0f246cb87af1b33096c1bd4d978e6a1b5c375872b17160e2c1a64d91853e1cc4395872f1b2a026414c87a985d61e9617b86c08edb0f0c13d87a91b320f246c892470f4a096c1328cf71b26365c03480f523021db43f352479b22) (ReplayFast.packedGroup 6 0x36c28180b91a85378622782830dce1b7c394872b1bc2398c2818deb85e248e26f0c18905c2023c0f7806901a61e7446a88430f36239c3f987bd0f32239442f839305064a3c6f08dc905e239b26f0c0690e5a1ca423f849708ae12642a582890baa083c2818e009b9301a439687290e5635342ea854b08ba185c35c8e6c9a9b140c736449788fe14220c4c1ef0506023c0c48495092e35349668dc922ee13ac90f4dc989ea139c7364d4d892a48c42738e0c95830f9457944978e5a1ca427d85d50a96026c39584bd07fe0fd401b9133078601a4397849715824b3414e927f05d6034c3cc879d11ca23543c08843236a35346e48dee9a9b01a422b845d08f6188c6f544978e5a13ec04d872b097a0ffc1fa84b9097e12549188e07092e11ec41f88e510be1424706418985064a640c48dd323a106266f082e903de0a0c04780690e5a1ca4069879911ca217c0c4924f1a9a34b47044d4da49e4a04706449780d21cb439485d50a96115c23f8e0c8313378417481ef050638540c48497050607bc0478d4d1c331cb43948d2d1bdd3536174806901a61cb43948d4d01ca17542ac8dc981321e7446a87eb0f32239440182e900d21cac3978e191b920a7c14d82090485372617483049a9b026439687290e561cbc14c829f1a5a1e64472880305d238641f38302892f0ba404781ef00d2034c3ce88d50fd6113c24b8df32426092224bc08f00d2034c3ce88d510861cb439483fb092e353407285d50a96115c23f8df69a9b02643cd88e70ede1e6447287df0f02023c034872b0e5e0a6414e829f004200cc10482131b92010400c822700fe044419a847b1a9a45d46f5449787f6026403480d30f3a2354421872d0e521cac397862308ba152c2ea80e5053a08248c341898132023c03480d305061cac39782eb249a496414c829d053e08240c48dd3092e392a6e9c72d0e5234b627f85590ba9125e3cd88e70ede1e64472878d011e01a46e98d370082125a0c4c08f00d2034c3cd88e70ede1e64472878d1a5a01046ea8df31a5e0fec0c44dd580d24a4a696c79b11ce1dbc3cc88e50f1a023c0348dd51a5a0fec01e81898312028270ac2e9011e07bc03480d30f3a2354421872d0e52382c6f18e151c12479427f91f31ae9385631191ff1c19378614192991cc637842728e6c9bc3385404c8ac1078649fc0f7808f00d21cb439480d30f321e7447288d50f02210c6f08e5b23ca13fc6c591f38baa045c2a592269bc30fec6f0847f1cd9378604c80690e5a1ca4395872f08ae01fc2a5803d008217546a18de101ca47ca936c79d11aa1fac70a8099158238041e1927f00d249b41058242a53307bc04785032532493c17d92691c124ac49528e13107e1204472885f0a1e3832958d2af1c96139472752af89da139c72e5299a53248ea952c72d0e52140c2ea854b00d21cac95f83fb08ba115c30b847f258a1ae294cc72d0e52140c2ea86e70dbe1cac17886b90ab218f294ac117244d4a4e3119186a50f188c5fc525985d6496224bd0ff0142125c0c4c18900314a0e1ef8e34a4f71e64472885f2501477695184ba9cef187c73b51b988ae14241fa84bf097538f68d68e3ca36b01a472d92951c9143fe01e80a49c8b188c3b947a181a61e8444888c30d29386e30d8e609c0701a4395872f01322b0414e8df3005200dc104821305ce375406980410f32461c472861724f6484a141d2a90e5a1cac1418e03013644cc27e84b9097a394c25f83f507fe3914021847b1c36399270fd2290fe9386e047806901ee139c70d82d505fa38dc0f792a69c37139c07b87290e561ae430b850b21fe48da701c2831cbe023c0348e6501ee139470d82d505e20bf470f8e3703de380a70dc2831cca1ca43978e1b2372383c8da81ef23b946d6394872b0d72185c1418e5f09ca03dc047806923d638dc8da91ff1ca649a46fc82df250547fe272806907f647fa8f5c7290e561ae430b84e501ee023c03482e101a61e6c3ce88e711aa1ef43f988430fd64a3c91b8e5324d247ac6fc523780d247fe23f8458a3731cac398872f01320a6414e802901ce0c543624e1b8506397c73287290e5e386c8ee51b59cbe139407b808f00d2210c46a879d01a60b5c8d58e1e9c370a0c2808e5308fe036c06f84e501ee46e4047806903de376c70782e101a61e643cd88e511ce217c3f9850b097e126426084c3050e391469e829f23fd376e034872b0e5e2b0414e8df904260b949528dda85070a0c17e82d501ca03742c1872d0e56386c9588e331c6a12e425f92c29c370a0c17882d501ca03742c181f1011e01a4396872b1c3644cc25c84bd097e0ffc8da8e1d1c9e390c07a84f3253146d60f8808f00d203dc27492c301a639043cc84852369386e0348e5d1c3603dc2748e0381a61e64472880307ce0c22141c7330e5a1cc439592370506026c70142838e520a0c9575237850648dc2c181f1011e138c28084fd1c9638cc9678e5d256603dc08b854d244e0b5c8d58e1aa46f160c394872f246e4b341ef8e04a46f1ca494942838e661cb4398872b0506026c27e8e03a5a612e2141ce0305c24b442c181f12372023c03487290e564acc72e811701ee13a406987990f361e7447288e711aa1e0442f87bd0fe61fac0c892db1cba03dc06f80db0a02392c23f928725960a0a701c58303e2023c396872b246e))) (q (ReplayFast.packedGroup 6 0x5400b81970726398c2a5846f0c2e0912731c1ef09c6039407180df0e561cbc8da8e411b0a383c14e85611ce106563cd88e70fe61ef40f7808f22ee49b494781949c9307bc2718ddb9bf24adc7004d438e561cb4899879f1182223c3cd88e7109a07bc27181891baa065495b81ef09c6039406f8189011e376a0cac79b11ce21343de81ef09c6036c06f8189011e45dc936849d072612fc26084c3032a39246a181ab00ba02da6edcddb1cbe4a6c7074e418e9e170a6eac79911ca1e046f04d7181ca037c0c4872d0e521cac3978e531cb61d3c5f9839324f2382269bc1ef09c6039406f808f0e561cbc27e85011c9637bc17280d30f321e6c47288e70f1a1ef43f9884d10921274004928f11b7382492c82991a6e0a7c052484985ca036c06f808f097e13042618e411a6e496402e8e0924ee02e222ac08f00d2113c273847f10920a1c93f84551c6e07c49294455889e2124143927f08fe139c0c4808f030a01a4396872b03de034c3cd879d0f3e239c46a88c10f7a210c4478b730a9649ac0848455013612f4015803501ce0bac0b488da88ab1e7446a88430f36239c42686df089e1b9c32084e70312023c22a92371ae2484c311849d1a5f4a6c2618de324b234ba6b8c79d11aa210c27381890dbe113c373864108aa48dc73b8e0088ab1cb439483fb08aa397c731874f19a52dce227845708b60fd41fd92c52426398a424c47f09ce023c03488491c6e37a40f88b7324fe494a5b9c4e70312023c03484fd1c660fec5b991ff0c3e38ea5b9c8411086239c46a884d0f3a127406984c305be34d492c8e04909311fc273844f011e01a40f7884924fe1414069879911ca217c5b9854b1ae2038c06f872d0e5605a401a91dc9ae3023c0f7806901a61e7c460888f0f36239c3de80e501be06240c2872b0e5e236c95d8ddb053a15341048dd51ae12dce3ce88d510861e64472885f01be11fc27380690e5a1cac8dc484983de039407180df09ce023c034872b0e5e21242a58b7301a60b841728df91bc6153414e8d711ce300cc0b44b7388fe139c87e484989fa07bc07280df08fe139c04780690e561cbc73880d305c20b9495f8de307f6496414c84571a5e0a7c42484c316e643fa738c0690f361e7447388d50f7a210c14184569b13362430f8df90a9a35c26c4ce710a9a36226d9c0e302d207bc07280df011e1cac3978033021a046414e819703260e4c6d9428383de0624047801507f6065c1c992be83131ca43978189050603d407b8e3523523872141d1a7235a0a0a8ecc0d323b2057a8d3d16f0507469c141872d0e52487c2ea818924e9469e94191a7253a1ca40c4872f22da38d2957c3f507f64b1472e4dc981a61e643ce88e511aa1e044218dc908ad4a9617d92a4a53b4a0c39682830e52487c2ea854b0312469c23f84e700d24a9417e929908ae0fd41fd92c51c654a0e0c492af253a4a0a6b5c18503ca35ac1b48db6a5070bb4394872f25054a76957921f2526062494e91ab1c654a76034921f05061cb439485d50a9611fc273929ca54b139c394872b0d72185c95252af83124abc959d1ab1c69385627a844f0e5a1ca42ea854b00d24acc1fa83fb258a484c70a845aa58b1cb439592c3813612f2959c4f50e5a1ca42ea854b00d211743118df6a55f0624227921f050e38f49578623235637a2957c069243e0a0c39687290baa152c0c4844f050e38f423f84f5254b4a6422d529d87f6115c94cc83f11ca48e642f850ea43f0a0c28192a88f1f00f426180a30f1e239c43084969c8713fc72741898506062407980f70bb237026f5c07505da039a3f3cd3b24b23832143c6e70dbe1ca43958dea83130a1c0c4809b0e5a1cac14184fb097a0ffc8998e41097212fc90f804300d2121403f878511aa218c2884189a4720a0c14384fb03121cc427387e725261b123f3c09b0e5a1cac27d84bd07fe0b840348df71c86010c23d807f0f0223943f39180a4731cb41418729050e13ec2ea854b01361cac25e83ff07ea12e425f913303120b840f7808f00d2034c3cc879d11ca235442f88432472390490f9295890a1422949c09b0e5a1cac25e83ff005612e439882ed01ce040c8845281a36a15746be523980d2125c22b847b1c850a1e141872d0e520a1c27185d5255e48e42ac8e4aa4d30bec934523985060a1c95784e50e5a1ca427185d51c3315647274d2d8dce1b7c394872b05e21ae46e9863c850f0624141872d0e520a1c70c8c011a5a392a70cc28703120b8404781ef00d2034c3cc88e510be0a0c39687291c3617542a591f3241e38648da8e4b23ca35fa907ce57247547ce39687291c3617542ac8e5a9caf0bb495e92690a1e122472b4e198e5a0a0c3948e1b0baa152c0c482e1011e07bc03480d30f36239c3f9879911ca217c1c985b91c32083c1448499236a44448e8d20f1b0546d60f7808f252945d603487290e564b2270dc4ff0a06396a70ac47f1cb90a1e0c482e1050e300472e847f011e07bc03480d30f3a2354421879911ca1e046f08e1b246d37860348dc9801201fa143c7310d8a0624170808f03de01a4069879911ca217c6f082ed050e4a0472e428783120b8404781ef00d2034c3ce88d510861e6c47387f30f7a1e64472885f0f020e4c141872d0e521cac397928f1b9211fc24b8457097e1264261854b253a266c14385d5053e) (q (ReplayFast.packedGroup 6 0x23c034872d0e560a0c95680d30f36239c426888b1c0a38f441f8e3301364a5a445c281032a0bb492780750312061439687290e5e12f408480e7132a28fc3a7925c85070a040ca82ed00ea0624399872d0e620a0c4458db70212039c04a809b1a6a13747198b19898627d2445c5b916310a0e0ca82ed05021ca439586b90c2e01d40c4808f00d21cb439784bd0212039c04d8995147e0a0c1e680d2897b16e49354427932a2f6425c84bd084e124a140c19505da1ca439783df0501212670b8202907f0fec94d4281a552065492781890e5a1ca439785030a021e141408e311c122dcc729478583de07c471b42818a060654927808f00d249ec0698849011e01a493d80d308fe13f40ca807503121e141708e3307f648e4472883f0f76212c22b84a30a9615341408d79032e04340b44785832a493c047806924f6034c0c4847f1c0a023c034850f10c621a442f88d5105e23943c287c5111601fc2df8005079a065a58cc733147b07e42ee4a2f862602e2424ce3705c2383a141c79d11aa210c3cd88e70f7a47fc91b82831c6506568d581948fbf475c069422785be46020cac1951c6a06540c4872d0e52089c27187df0baa34b470c84f51cd91f7e271872d0e561f7c8bc8e7309ea13c49468a3c8fbf138c396872b050e44cc73284ef1cb9089e11381950fbe07bc04780691a5a49fc069879d11aa210c7368e150e5a1ca42ea854b0b7246d48e847df83121cb437386df0e521cbc27f85031a9a390c6fb86410c462fb466983c91885089e0ca8df703de023c0348195044e1f7c93f80d303121cb4394872b0e5e21248998e6d145e0e4c5f7926717e528be395872d2266113c0f7808f1cca28bc91882eb1c0528be03b81890e5a1ca43a78a3f145e039c1758e0c945f061439a8733020604243f38dc103be06bc58c484983121cb437386df0e521cbc3208a3d1a6e188c5178bed19a60e4c3a78d411c1d1f7e14382f100ee35c46fb8e0d05ca083c8ba422783de06540c4808f00d21cb4394872b0e5e037c072884924fe034c3cc88e50f1a1e043ef8e651cda1d3c5f983931c1a1f9c926829d053200f46eb80210066082414f9271044e028419a8133035605346af4d3783121cb4394872f1ce649b45b9c3930e9a2fca424c1ef032a023c03484fd0a0239746fb8e4f07f60b94069879d11aa210c22a8459090239a222ac61f1cd106560ca8b7308aa37a40ca872d0e5234dc2ea8d2d0a9649d423f9299109134de0c4808f09fe140c27d8e311c7a38cc31183fb23fe34dc4208d2f91ce213222ac19508aa2dce27184e709d61394696917688ab0654396872908aa1754696927f0ab22dca63ec09905d6039a5b9c72d0e5217542a58d2d011e07bc03480d30f3a235442188492501236e04d84b8909301a423f8b72892f0e4c4ca445583de06540c4808f00d213fc28184fb24fe034c3cc879b11ca239c42f884d08aa37bc6f98e0107f634bc24b4455811e07bc03480d30f36239c42687f30f3223943c684fb09fe039406f81890e561cbc22a847f1c36392c42484a1093a194c00488da88ab023c0f7806901a61e6c473884d0fe61e6447287810dbe140c37384ff0c8213ec071818908aa392c4248de10939115604781ef00d2034c3ce88d510861e6c47387bd03121cb439784550726065c5f6810d002a045c311845725aa362a22ac08f03de01a40698e4524d906560c4808f00d21cb43958455032a335c63e8e371bd238c40f88077226638cc6ed927f1c7a034c3cc879b11ca239c3c0884d1a6e0fd400b8de108ea37526edc7290e560bc435c8d710c2e38ec702848905be39c266bc72d0e5613a427291e098fb07bc0ca84550312023c0348cd724fe034c3cf88c1111e28f463e8dda9bfb0bac69ec10901cd31f6395872d2266023c0f7806901a61e6c473884d03121ca43978c7d1bfa381c1c98bf31a7a07bc04781890f36239c3de8393032e043403b92b51c9315840b44e078f3e2304447879b11ce21340f78189011e39249364dfd88ea01dc04781ef00d20fd400b8dd5a58e11b263ec79b11ce1ef43cc88e50f0207bc0c4808f00d2375463e8393032e001403f4d3da536398a63ec72b0e5a44cc03b879b11ce21340c4808f0e5249b469e874f18fa3504918849d091613047034a3d8e5a1ca43978e531cb61d3c5f98a3d072638246a0c2eb1ae1335e0f7808f00d21cb4394872b050e0bc435c80772266185c6b88cd71bfa07bc0c4808f00d21cb439782e501a61e6c473884d1ce212247308e13093a130c1c98d41132a040c0734e7180d2034c3cc88e50f0201fc003918699af07bc047806919ae37f66fe84891bc643f417080d29ae31cac39780990532350e18a80e699af005c0f7808f00d20b948c3419588aa062404780690e5a1ca439580df01ca138c0ca8e371c6207c489985011c6649fc71e80d30f321e6c47288e70f1a213469b80091a86335c7024d438e561cbc92c82991a6a0a7c26180a49a6f4a6c24e8e050986496469a419589c611540c4808f00d21cb4394872b0e5e07bc69b927f01a61e6c3cf88e7118221344478d71226606546a18e4907264a6c5f98e638e9e397a724d2b71a7b397c707849d24b2130c69e4d4388aa01a40c48d3709c6023c0f7927f01a606546b8879b11ce1ef43cf88c1111e39246a184750f3a23543f580e307ea) (ReplayFast.packedGroup 6 0x152c6d941a98a060a1a09dc13b24821cbc8cc813a830f01dc724413ba4764aa40c387350e661cb439782f10fce04ec6cd8e35012e467c0d48027023612e40c387af1b361cb439780970352046c6ab816d248a01a427184fd0a0614047198e371c620fec6a0413b85e2061c39a87330e5a1cbc1408a3f050204ec0c3842708aa0f3414387991ba6335a3ccc72b0e520bc414086b90c2e1f9c0c380690dd61b7c14380771ba635c43c7837b22fe364c172928488ab113c1e68286884f1ccc3968731012e025404d8d2909ba2c646d043cd862e37aa140c13b0fce061c39686df0e521cbc37480df09c613f428185010f1e109c1408da3050639748bf81a90126360c2b6810d0a9a32ec5f483cd244d109e0c385030f1e140427180df0fce0bc40348bf301220b84069879911ca1e046a64281830e140c3c784fd09c6037c3f382f10e5a1cbc1408cd11b42397c04882e108a90a06140842722fe1bac36f877b84be0dd2213c281249e061c281878f09c6036c06f87e71b2a0b843bd84bf0982130c6ce8d2900ba28ba140c1870a061e3c27e84e301be1f9c178872d0e5e0a046f98cd11b42397c172809108a90a060c385030f1e138c06f82f10e5a1cac397828122fe06a4019829d084e0b8424dc2e51bc5109e1fd809308fe1f9c034842701a61e7446a88431b12115a140c1870a061e3c27187e71b260b94213861f1b5104ee3f382f1030e1cd4399872d0e5e0a046cd8e35012e467c0d48027023612e40c387af1b361cb439780970352046c6ab816d248a04ec03484e309fa140c2808e331c6e126c71842818fce0bc40c387350e661cb439787ad050228fe6d18097233e06a4013811b0973353c07342818fce1eb40c387350e661cb439784b9050249a46cf8097233e06a46f5811b1a9d0a06395872d0fce1eb4143913309721ca417886b90c2e0a041708091030e01a4696878f19ae034c3cc88e510be28fc6f98e61091239c251fc7e7030e04ec24c911089731cac3f387ad05020b84048818700d21cb422784e708fe0a1c51f878f01a62fb43cc88e510be4b642858da51cbe12fc04b84b88fcf061c07980eb01ee370469d91c11b451eb60c385030f1e140427e84e301be0a04170809100d21cb439780d30f321e7447288d50f021eb46a687e71b460a0c8bf81a91b06043408d854d2542357a6a6c18700d21cb43978d9f22fe06a46be811b1ab600fc0b6807a8fcf061c034872d0e5e2fb46d08e5f22fe06a46bf810d023615349508d5c88ab45fc0d48d7f021a4a2a140c2f1030e1cd4399872d0e5e1f9c22a924f1c1a36541408097233e06a408d8d4d1bd6353e081810903c535360c38d9522fe35d4396872f012e06a408d8d4f02da00fc09d806909fa140c2808cd11c1e2fcc24dc49b1a8311fc2a6807d08ae34de8dd878088ab1f9c17881870e521cac22a82870d7201dc22786171ae248c47068de31c26024c27282e50912374c3c78e7088ab1f9c178818701be13f428185011a6e2fcc668878f05ca11523f3c0eb01ee1f9a22ac09309c6061c03480d30f3a23544218bed1b460a0c22a917f23d2360a5f9c1870e5a1cac3978d9f17e6382269bc1870e5a1cac3978d9317e6378a668c1870e5a1cac3978da11c162fce8f381a897db061c09d84990ef51e3e0f981f71b0a45fc6d2477b812611fc03491b6884f01a4049877b23fd061e0c392352356061a0c4cde91c7a1cb437386df0e561904718862319a1061e0c4818701ea03ac07b84270f1d2de618780e68f1f1cb437386df0e521cac3978e1d1c6a39b43f383931a6e2fbc5f98e650ca61a2c72e8bed226613ec3c78640932746f44204427830e03dc07580f501d2062439a86d70e5a1bac36f872f1c3a38d469d87e705e20e4c04a899301ce109c12c825f069a389c3938a9996f22fc41c18a98884f1404213872d0dce1b7c3978df708aa18f45f64cd3a2661902445c3e10611065631288cb1149061e91d8195249e0bb40c384e30502334c95e888b1c7a13c43c7488ba2f206244458dd31c9d334e14084e309da1e3e9498e5c8503138c27384eb09ca45dc93492931c95061e0c3828103de4aca140c19505da1ca439783df0502061c0ca82ed249e06243c792bd1c6a334c7068d371cd91e3e72184271c1a1e3c71a888b1a6f1cb4394872f07261d3c5f9478f9cda109e2808e4e85030654176919b030e0654176924f011e0a0495480690e521cac35c8e0d0c2e38d49578e6905c212048fb42818502061c95482838a063992140c187032a493c0c4872d0e521cbc71a8b731c19061e0ca82ed00ea0624047872d0e521cbc140828303de07b46b591ab02121e146bc80e70baa159c04a809b132a38c469a8e33030e1e3a141c283032a1cbc176919885070a040ca82ed011e01a4141926501a61e64472885f084e483c6698e371ba638c2669d24f03121cb4394872b0e5e222c2ea91f32526334c1c98bef0ca6374c7254cd38ab23822445c72d0e561cbc7298e0f1ce644cc1c9927d1cbd109e047806905020654176828324ca034c3cc88e510be493c0c4872d0e521cac213888b1c0a38f471891332571109e1408e5703290a0e1408283255211fc227819505da493c51f84271c6d28fe23f80690e5a1ca42ea854b2549109e0c480790e5a1cac3978e0f23d60e4c2138e5e85070a040ca924f0312)))) (q (q (ReplayFast.packedGroup 6 0x1bc22c40a1811a028224fc093093d115e037845688bb01bc22e445b80de116a123c06d048d0926036824882cb01ac0b2415f80d6057a0b0c06b02c1058e035816282bb01ac0ae449d81261272250c0930941028e04680a2814f0234053428981220a22251c093094522f646e88cc90f7237443d489b91ba226a42ac8e910a91f2647487c88ee323543b848ab91aa22aa3f1c8d50fc5225647292888ed723943b5484b91ca22f241ac8e5109520ce41a8832904b20d44124817906a205a400c83510011f4641a87d08f7320d43dc4887912a221a43ec89510f921ce44a887290b7225442d47cf912a1f3a45bc8c7116d229e46388a690b3231c42c489d918e22723bcc8ed0ef122c647688b0914723b4451482f905e2312457c82f115d224e417889290d320bc434483d905e20f2448c891118522b644888ac8fcb22443f2488f9182223a40cc8c110311f6646087d88edf239c3b7483991ce20e23f0c8e70fc11b4e46986d2919f234436948c9919e1b4a3bcc8c90da500663bc80188eeb1dd400c47718ee200623b7c76f00311dae3b580188fd703cc03487ea97db0e4c0f782e1079d089e036822697d3045c03591c497c71ca48b54b738132450258cc09922792a6604c913e8573026415c44b5813612d205ec095017902e604a80b88c1f1bdc30743518df60d421a9c6fb06a512de04d84b68977026c25d466d8e5619b214ec09905390a5604c8294852f026414b429981320a6251fc09921d90a6e04c829a8ec71ca43b147618e521d823aec7290eb90eb639783ac8eb71ca43ad475f8e521d7a2cec72d0b3919c639586708b3f1cb42cf45a18e5a16822cdc72d0b3511b603b846c811301c404440b7812a02da05ac095016902ee04a80ba82d301cc0b4460d8dee183230ac6f70c29184637b86108c271bdc30945498df21522337c72b0cdd19ce39586728cd71cac335434f8df60d3a1aac6fb06a90d3637d834c87671cbc1d943af8e5e0eba1d5c72f075528be04b90e28347025c0d141a1812e06822d1c72d0b4511be03b846e88e301dc238446b80ee11aa428c6fb22452136202911e9087015c887482d82763462402c13b1a2d1ff609d8d0e8fe704ec68347ef827634723f5d24b00f51f9e2fb80388f87204c3dec8c70ff91eee07a92168f5f19d436241db8202081a0ecc1db0e8207623d6c73f0d891e7e3cf81af035a3c923cfcf4f03623ed23cec6830866135a3cdc8050fe51e662d7878f8d0e135a3c2c85f0a190c1e16d830688e701dc239477b912220b2393c0f502ea465236bc7c30fdd12e617281ef072646041ea87eb11aa20a224dc82f10a1125e47287ba88ab46ac0c4c18924750a06087816b02b906260c4917f0dd61b7c3bd8280850f00d42254281831245fc1404189a4760a1c0c4813b04c233da143c189050e48ec09d8496850f48ec0c482870936098409d8d1318023482143c189027611540c48287093609841c9810902761cd436b86eb0dbe1e1404a825904be341c393834d09721cb43978a988f0b04ec68b81090e661cb4398872f19e21374261899117c612e687c85031bd5126e0c4924f027609846814287a476062409d8497031204ec22a828703120984927813b1a4230046814287831204ec24b8189050e493c8e781ef0936382c72e879b1c963984170806f09ce11f4929449b83de062417687290e5649ac28186b90c2e0a1c92791cf04c204ec681849b1a2e343c68e82e109ca01bc1fd847d23ed125e1308d0888ab09846894427a35e0a22143c50124d10a0e04c90ee848b13fc32041a980da09120d3c071034d034e3cf80d28313062491d41a78aea02220c4d2a902760a0c0c481a90a0204ec0d384271a1106a6397872b01320bac14e80291ae1069e04781a90e56062404c82eb0e5e0a6414f9259249a47c49588427034d0a0636f86eb06f5069e09d8d130276340468b8cfd19e20b9402384c301e2480405241898dce1b7c395872f034e06a491f81ef03da1e147198de91c0a38f46bc91e50ca6190471881890c4606345fc41a98502366c0f9878f0352359a140c1ef03da1e146bc81a9a3ca06a20d3c6eb0dbe0dec22a81a7247e109c09d872d0dce1b7c395872f1a0234246898d210726194c5f790f923ca19049438d0e834f1154039813b05e2069c0848281050e039c8f2842719ee04ec396872f21f2125c684428182760a04141c42719ed0a06281813b05060a042138d18850704ec2138d128503069c22a8281239e0a0c47387e9084e14048f8813b23023402141c5830a02138c4268283097238d471883fb093a130c2608d351c5a014488742838b0604ec39687290e5e2dcc68441a785021ccc1418da31b1e03ec0d38799050d0a0e14182870e661e668f285dc850711541408503034e1e643cd84b91b8603ec141479b9cba03ec6de47999c6a03ec6db44b98b061cb4394872f16e5126e09d8cfb01f6345a22ac13b1a06109e37586df04d60dca140c28105c20b7c6f44281893638120d3c50123e2140c27191cf01a60a04271850123e2034c3ce88d50fd6037c1788427034e364a213c6eb0dbe0dcc271850123e2034c3ce88d50fd61e6c47387bd0a0604ec213839308aa09ac1218d0088ab004c10781971be6160c6fc4427827609ac68442818f3e2304447879b11ce1ef42718e051c16365470785830b7a) (q (ReplayFast.packedGroup 6 0x228e4518896a4cf16b43a152658e1e1eda52bc5250b39055e08d81a082a3055c00f8150862b0c5452b5263a2b606ea92ec5c7096d4966202846ca49b180444d88b4949f19f4362444d949e132a221c44300461132925c3ff08894926370860ea48b205c19e5241864a44b2366c7a7113218043668532a47f147c2a4523b8e3615b291cc71b06e9484e437853aa3d71bb4307860d00c6100422251e986460d428f2c8b10ff13d1621d86129e5f457c3b6481f90de207a6a1c5eb0cd5294e2d484ad0b35293e4588852948306742ce4a3d811e024c8f085171463220c510c86f0a69271e41c88609333051c2a449578bde17b401c48f38a3e166a18ac999062916361868d42862b28842e7858d110a22dc8f487bd11e6022c04680910d820bfc4e38a310eba0bbc07383150556255a518c70b14a5288651e89998b1a221445b91e492730edc3a1458d811e024c49c85130b1a162c518458d8b1a24e4371875b0d4e1aa490988f30116023c049808d012214ac292852d08e628844cc85dd239e3d147a0854d02d23cba4ccc52d0dc61d6c35386a90ebe166450881a1074e17748e78f689273266449c858d242623cc0458a11147b47ac3ad4a118d521a9c91b85dc9333484c2c685dd03f2284451e899923d61d7a508c58d011e023436a86f70eb6290434d81b9149e1f3445b91f093330f0c909858d142228c42ce8729011e0234048874303720e843e3899924420e6a529c76914a548de10280e6947b023c04691e911761f4451e81b8a3d71c2c8f5458d811e024c2dc85c90b9a28c451085190b1948d68e785dca46304e40dd521f90ba485e40082ac9423023c04991e10b16284428c856f1441484e04780930b4a16b451891e11421483e147866ca40b0a3c1d5520190b222128fbc31b073947ce1098296a3e3024c04891e690db21b445a51eb94a61da44e351e581260244344869b23c947a604980910cfa19d45208a4f23cf178c32d4a5794ae1d9c4e351e58cb2293a8f0c5170b1547763898762a3af01b442391f5231247e400781a8a3a3024c2788894a39f025408080e6a3971cfc3a084d6a38b16a42d051b987fa122c23551b580ba02da1eac39307a946c646d92c307fe44228d7d211108146b61fd8481235711648d3cd3700fd46961028594a33347343c6518785b60f941e75181808603d4243807ea2ff17c4335517985b60f9440d877b079d45de2d881e2a2eb010c23d845922d734dc03e51419f2a188c7c4513f8b4a16bc0d1801f016d44f602880b6a26b14942cd512f824206822cac595145d448e09383250341447e29285a50b8a166a6d9c3fd0ace36ca88dc0f10092131c0524dbd8cee36f288bc1a1233a04a42cd510f808201fa3f3c5f90fcd43fe01a811d023e11cc87ec6290c5e1bca87cc6bb0e8543be39f86bca1db16d43a150e38e2a1d6a7dac409080e1bca73bd25b08ad39ce04882e1236139b60a78e69877a0d32213c09105c20e4c21347e58b5e135a3bac7e50ee939968c881a89cc733c42224e6182a616d40ef4e0d8232383272fc8bd1106161272ec5cf1cad396e2e68e578d4e1d6a729c6230d211fae1f187ea9c9f082c9388e4ba322090a724c3230699391624780889c8713fc2394e418f0238f627488949c771c4c2e6875e9c6f00f424284c700fa38d692480a29c671e2c718c8690a1d38b633c86709c4f35fc9384e1d8d621d6a70dc6750e8538662f5860c9c2f19d470ac69b0cdd384e1ef83b91c01360e16f820f012201b46c14e0d834e05a2704c07301cd381e2f086049c0b04241034e0385c647e2700c32b225937e61df868105a137de1fb84569be71a740734def8cfe1d0a6f4cd7f00f5378e03184449bb705a401a846a8fab07fc05192110fa9375e6788448899321642644dd58352005c22c4dd386da0d943794dc385b218743484dc185fa445a6dec5eb0ce136de33a86709b6713fc2354da986360e5a6d2c4c7014535fe6bf87869b471aa40734d9d87fa11126cdc00908ad363e37a87429b170b6430e912f035136262a681649b0b22548d24d83903646241214d7f8fb207fa6bec3fd08e535e62ec875a9aeb152c30b84729ae31d642ea4d6b872206426b3c07f1abf46441134d5da45201fa6adc50107fa11b26abc8950f09353e455864e9a9b0fdc22c4d418e261d6a69dc2fd059b140407342c9859a1cfc1644d358862135a696d22d10c534a602d8101058a34860e980b49a3b00cc091834f047d3466113919717d1345e17e80e690fb21f44674d13a39a2fa2687d22901053426914807a9a0f0ff42244d0387e21faa680c67b059d33f60d5922299f7464c03d4cf783a607543a14cf18806100437942c780b60b1c26a80b899af07c444a4cd18cfe02e265dc07b23262fa2600c7130b9a1d6a5f9cbf302d12fe608c911a97e71c6c1b943798ac211aa1b8c3710dca0de25f7c06d230d1f7e03687de91db03b4902477780de1dda474c1e7239512e603684b891cf03dc94a48e589d2143a46ec2db24c520fe049883e91ab13dc72048d385ca46d2468c4ef23d1233639791348503079c14048c783ce4a7a462c1e724dd230e27392369183023487f407f80d201fa03dc06900f50206034808080fb01a403e4191811e0642121c06d0485029604680a481530234054428581220a120c9c08f0325065e047819688b3) (ReplayFast.packedGroup 6 0x151c9db53d18056006c9dbc449088a1a0c9e050f1827611d4015802700364edc2a38449088a054c0a786f70d0643c29dbc07700e64f4423f90cd200e17649db53d1a1a2402c2ec817120854f3e24490baa74701dc03893a31d323fa49e6c4891fd94e8e9d193cb88fe3fd62408ff4a74701c49d153c98c460b9c8fc91f508ba005491353a3a7463a729e3c84523ea44948fc800d02bd4f1623c8ef2a78717a430753c1804e006c0a9814f277f1bec87848ed811e23b29dec2e523294eee49189298eca24a285ac80f068918fe31f86e10c7540560f39014a15f42bc24090b4a77342dc944c47b2165406601e928901453d369dc901903623d329dcc1b3035a3d029dbc17120814c1637b9304a76b1a1c05984e0a767082c9bb53b18056006c33f867d088d4e563889394a75f0ee41ef53a981c600ac9d453ad87f61272746ce8f1cf206bc74653ab8446181a9d4c67f0cea12da9d3d39b1dcd3bae03b80711dce11f477553a380ee01c49d153a5871a49929d1cea108fa3a628d5c017000e46aa757c07700e601c4757847d1d553af603b80711d7a11f475c53a18cfa18329cfc42110721e0a9cec5e10c014e6e23f8485215d4e663c091bb08ad46be8d780a29e1711fc23e8f0aa48b1a143a1517587ee45d28cbd24524d53ffe0b98e8a9d4f05ac7534f97804e006c0a783bd02a505ee0bd817d02e205dc7cc417b82f63ebc0ba8f9682f705b40bd8ffe92fb06a48cb8164926f25f48788936a72f3a6430f8ea0a72b01dc03a86a10c7d4e4e9c28448a7230ed43a150f1877a43c29c7c5ab0e854e3609b937f2717407c3b6538980ea01cc1ec832b06f5241e48d890708a6244a9c3c07500e60c8c1bb538580ee01d49c1c5e90c794e06384887d22c94dfe09b9268a6fb082c9bdc8472312091a9bcc787108a11fc22b800900f9461e0f49186a6ef0b645f747778eee06a29bac29d052e0cac9b9c3b707594dc6105936f85ce06a29b6c5091abb3574431536b80a203fc0445369a24211b29b3c50108d929a65398a6b070229a29b2c0db01b21d6435c536387fe12d29b0c7150eb94d7e05a80b926bb0ee4878535b8b06065a955c1f705d24aaa9acc1ed022e05929abc06b03ea206a9aac101038202d29a9c52726a31034379534f8b2e43ea9a6c1c702ad4d2e0f98164a6930efc8bbc1df22ee046c8b8534789fa198c20684b6a68b48dc9975343916e19529a0c8b711094cfe8d89112961b22c44064ae782d20dea55fc4950ca929be5738abf14de04dc5864abf826604e455f4ae7951a2b9c09a8ba0a67b01cc0b4802d01cd4cee2c3887f90fe06e298dc09f26354ce635087110eb54cde28e93358e361bca1a0c4190a7621c443a889d102e18143678340a6671064998c5e30c01453636486cb22994cbe2d885dca65b14942cd92590ad94cae20b86490c014ca639f873d03be077402c80b8a64f12b426f53258bd21832991c85b113d492e307860d00c6492a926c5e3249a1952990c5e3112e4c7e4588654a63b10a421c8038a63706f48ad8538850f007c143531980ba02f298bcec720de11ec83853158bc6180c922d24511414c4e04a80990d0a08f416853119cca01fa987c86b10ee1542986c13524d12f8e3888be29e6b19143004f31a61a3cd42608f30a61b130c262900aa6170b7c44a53098e1a1eda70ac6751c29233e467930790e614ca982c67d0e854c0e11181a4a60316dc26e52ff8d321afa7cfc5a51f3d4bf62d792fb8cfe4bca97cc60325ef227440952f5846a0b223d0c4f10f414bce04d809509b94bc62f186029f3f026c04b85c90b3d3cfe04c8f9f1e7e06bc0d88fac9e7f3e7c04a80991e3206b47a44f39812a026404b818b013e3ce479f82a11e794b962f1827f0cad25d624c85849223026c04b85a725c923e647c897511fe04e44884975826a04cc4ba48f991f224ac09b8932a5df09fc24c904ea5db178c13f92eb8932196a974c517026e4532973c33f203f205c43a4e61812a00b400e80971cc2076279cc0950132025c79c901d0546407a96fc09501324b7a972c51f0b414b8e28c90e4a5c316e43af52df8d020b3a410c8b710414b7644e86009f3f025404c80971e7a405c0d98f9ea5b722dc32b52d9807a46b627691ac9c2b026c04c8e14a5af1da449852d58136025c969c5250b414b4634d86c0a59f1c4c3af52cba3260572964c05d01714b1e10d821d0de54afe379821d22594af604882d710354aee036820b0ed54ae625b92c30b52295a95bc09309de225295ac2e503ee47e2959c103056a02e2958c3a7034113362d784cd0e854abe17582b1255b084c14a52a980aa0222952c5270aca102437952a18a4a290294fc769142d4a762f1860493ef4a140738097225927964f289dd083227da4f2c41b082a279294dc4c309823c828b5d16b08ad4a660808f26a52f139c23f91a708b54a562ac84090eb618a42365293807a130c051528f8b061272946c05f02a54a2e948850aa51334243c852878ca61a4a942c09905ea039a923c6790cd9476603591d89c3f387c923528380c600e2940c5f30e321bca3cdc0b1059d0c0e16b83030f36491a93fc2d7041a0a84142527d89ea186c22c527b8ab249e627f8470a4b313e492c527786460ef41a75275874e2a62937c56f0aea1112161c2c324db040c05c526b8bc2180a934c5150a69))) (q (ReplayFast.packedGroup 6 0xa0424482c5036601dc15f8f8c91ef16a426e42bf857e0a0447b80d7003602dc05a8687004e068c2d4807700e21ff426793890e8523de06b801b016e02d43438027034616a403b80710ffa11d426b882d0e850d2603b802705b20b9416f90a32562421a162c1ad00ee40e215fc281027601dc06b807500e6006c47b8a1d035606b41a484850912243c7a69025206602dc05a84cf057e0b1481a902b2042024c2728ffb05be23a21a4c0771f160d2481b4a1d850204ec079803f00ee01cc50e900d19a3079c7504a1d850204ec0bb88f701e600fc03b80730912243c03d87870fb207fc0f381e51ff5243e03b83491f1923de3a085dd0e7e0a0409d8177025a11d40158027003602740d988f7077207648b885c90b2e444c4878485143a11142bd93ba943b06cc0bb80f300ee43242619018921f01dc039900d00ea01dc83f81e702ee03cc070802907720efc14a909b05be4652330c1e701e63a821a4c0d7004e006c0e68e8701690a0603b807102763b9c1a486611d723bec038807700e63aac0f3810f02d6057c8ed87d71a1a1ff406b801b01f607fc14081ab036606b47418eb3016e02d489f910491e306cc478490b8122083c3b748f181da028a330c07100ee01cc755810f08ea176477d8efd03ea242c33088f1144a4f2c4878ee11dfe19243238a1d143e09942f493b10c1d243e038807700e63aac0fa84e900ea3b2416c80fd244d198603b807100e63aac2ec8efd03ea3bec274865f0b6211d42b793cb00e201dc68687fd2086243c3a1465f81ae081a1a4c07100ee3bec09d80731d56043c68687fd069205ac0ad8eb90bb6176477e84e9121e1d0c34084e900ea01dc0388ec919a2197c16c82e71dc21aec780465f9a3201d403b80711d920384033802901a647e43e0882b245a089c76a8295052e0e44330865f1df23c049ad92ab1d660e9c7764d1981c201dc03880290122024c76a8ef90cc20a5a668c0d700ee01c400d80f119a23a0a487c07500ee01c476480e101ae019c014820703a60ee41df8e83052a023407892c11da9242e03880771df6176477e84e90bb601d47648d0d0ffa11d407080d700ce00ac00d80290af64f2c82184450e8612fc10381ab03a60ee41df8e83052a023402280f101463b54985878c8693242c2ed807500ee01c476480731d5634343fe80e101ae00a41a48743040e0ee41df81c3052a3acc68c8ed4869311d403b807106924ec4777490b80e201dc77d813b1d7203ec140890f0b5a04ec03880771d723bec07d82811a1a1ff423a87430cfe242c9d893a91dde130477c490f80e201dc68687fd08ea243c2d793cb20861d0a140c07100ee01cc75581e700ce3bd40ff87d723b60a0277ac07700e206cc74180d700ee01c4013801b035606b477a80b48fab06cc3ea490f921e11d403b80710056006c4858445082a3bba9e6c6ed0a910d2620893ca82770d2409d93cb80ee01c49e28eef1df6120c77f53c580e24f147fa8ef6a78b11e423b8a0aa19f120c77d50cb83f216e42ee504180ee01d438b863c9feb11f49e2492988ea24a2750c1711bd10d267508487090a0d2403b90d89f2f0a9c0524ea1869204ec03b8e9da19612248674e998cfa4c92745c8930f650d26240847f08f6434c09dc13b08ea00ac00d8e99069211142a393cb00e211d4015801b088a151c223807500e63a2c7498ea10a9a187c9378a1f100b1c649c24349a08211d4015802700363a742a38f970892054c1a4860f0dce201274ece99279a3fd40388e9ca79b3a64038847f08fa3a8274cc077279e3fa403b8071279a3a629e8c20b04854f3e03b80710ffa11d42a393d0a7830ee40d150af90ea205c1a2504180ee01c482085471d2e3f4c23f8fd6a08301c482093c1215e3ba29e0d04108ea01c423f8e9700e21fcc9e8504180ee42dc038807720823b9a9dcc47f215d4ede07a82d9112a47643c0800500f54e8e03b80710ffa1d0a8cdc0e301c200ac962919b03114e2672684851c7d481e1078beea1e3088c1a290d1a5ee181a781c2df240d3bd67598e87876e0682489c6810e8520b6015801b0df21bdc22448058a8e434209dc13b274611d4038802b0036244c402882d1e0e11dc9db8ef4900b4e8c09d8913100a11d42eb8e8708ee3c0a868cf9727813c0e0388f031dee3e5e2a390429e0701c43f780711a363bdc2a38f970e853a1e9d1813b12262014505c0711e1127c678184c51d0d24a64f289f1082e282a402c47500e200ac00d847d08f23bcc40293b6922704ec9d1847500ee01c4015801b0ffa3bec4898483276e3bba48ac7152711244e09d807100ee3bfa09dd3a300ee01cc09d8485090e11ec868856f0af6435c80685d9208a05c449189130e061c8c46b88770a9e146448a85c91251434623d8485082201dc039802700364ee486b900d0bb2054c0a79045069206ac079817103ce389c83050af8902430a820c07708fe4f3a09dd3a3027611d403b802b003641049db90aea0834e8c86885d92082175c87893d30af64f56491876912054f4e079813b08ea01dc039802700363e5c0a9814f0df60d240d5874320864f5423f900727a641629eac0f300e6402c82d93d383ce389a821c02b003611243418444a08304ec23a80770056006c9db904108fe410a868c13b08ea00ac00d93d308fe4edc86853d380ee00ac00d90cd276f) (q (ReplayFast.packedGroup 6 0x8fc14b8f9300aa018c17b8e851f0a3e548c0861d1cc918ee0468093126e287435d82eb1f263e5414b861d0052087418a8c7d09fe18ea77ec08b04e201c43618efb8a063be617b80e69deb024c0468f811ee63d3c4fcc3e513f2252a776c93712a212fc05c802100a2016c775c29705d609c2770c94312a21a0425f873f017e000c064808f011a024427d84b711b600dc01183ff081a10142cb8ee11e7a40a481580b90586040407f902f204e405c75884771dc701fc3c491d307e20c22770c08f011a24dc14d829701b20bd417b80b9075a3d1c7a08f3b0dca3b76311864106293b3627f85592371256e340895a92a7106c4a94a01811a02444a58981138127e611189c0932f023404889631302292a4a2c08d0122265c4a2898184460ab24bcc19d141d18463db86390c6e13fc2ac91b904b618424b9c5791431254633e89510cfe27e24a8c67f12a125be8f88223242e22ea4a8c681011a02444a886750446280415691e523e125b61958372928719d44c0867d12f247c445c885b0126023433f896f09961a044a18091117620044b685ff055925b633e89790cea26048f888b51136178c33f896f0c02105c4b6841b0af225ca765c3c326c134860808d209d93225400884569d8746ac1234ebd8dde18f275dc5eb0cee183a75cc0f50eed3ad637883768eef46ac3bb4eb382ea0202757c5d314ad29fe1c2838114fd3ab620d929c9d571c24381870719d53a8638d871908dd3a7623f88fa9d133a245be838315393a261c0838515053a1e38d856706ed390603880ff1b81387e10582e504852c6607f913c943f014c8854a0f8a3e1672505c5f5007127ce1fc84c1093924de10c8b1892270b943ef490f809e120c2ff84209217438c1ef49078cf217dc255866a91df16c41df89128fd707a43f5482d9fa23a5c1338fbc900b0b6c07e92528fab0ad43c2c05d01690a06311936e809701cc038804b05023abc75642c58f221f8c11442818502012c039847f0902404a025c281058a11ec23f84810096434a392c5b30a91150e36d86d50ad913560e080b6858b012c9e282808277173499c40678a2e14ca025c04b08ea0b14140813b00e2019c26a816d14161c942a18ebb00ea01c4765861f0ade176450f854d1e0d150e23a93b108ea00ac00d8543100a111a2a1c07700ea1c6431e85f108ea20b40b687250a86466c3a1853d00e23aec07180d700561764103890f0386444c2ce92c28e4b466c416802b0036112422290430f0a17a49c290410e4a15fa3c2c07500e2282c3c2861f1d951e165078137026a24da26ad3d50af60b149ea872508ea0a04015801b08924e142bb890680cf04ec0b582c5050211d4015801b00ce1c942bb857b2726241a033c13b02d64f52025c475050204ec015801b00ce05ac025844724de2014483404b8276019c0b588ef01f6079c140847d08fe0b1403a8071097e13347448ecd099e3c143c28ee309aa012c1328ec28f0b0b6470f44d585020fec038847f08fa01d4766813b02d603ec47784e7021e0b1477182651d864aec3c244cd808a1f52033c067050211f423f8475105a01c4266919b12163a2426a890e921711d4140847d08fe20b4038802b0036111c744919b01ae006c05c8685121d133623f8ebc80cf0a0423f813b021e011472084cd0ade3af42ec806708fa11fc0388f051e16130c2a689f280cf1764078809d011a11f4273847f01c201d403880670052444c3438679052e3b347828edd1e160fec16f890b03ea4952266c13b050203c4022808d08fa139c23f8475105a043c071807500e2019c0158ebd1d9a176478581f50a9a4f2478684cd096a12dc2c086670b7a3b7444782df01a539060228e40899b00ac07192c5097e035c03885d9099a081c0d581c301461e448ed935902ca07d475a4e4188ea20b423f802b01c6027472092c50036111425f80f1011a11f427380e101ae01d4038806700523af476685d9099a3c2c0fa820703560efc1dc80a3052a1e349858edc9c8311d4821802b0036444c2224e3f87f64aea70fc0fb03ce139c0338d569a3307fc67bc7dd19a321a4286439f8b2e068a15cc39f0571287604680931ebd24a623d90d2858b01c41628eeb1dd10b169dc8280857f07d42a6815e85030a0403b82bf2176122485b42bf82760a0416282be8f7707d40ae43498ed20c22162c2c500ee01d41a4816d11de17643dd848920fe429c86b82d901ea07d48ca47bb82da01dc03a80672102436485490db05b203dc3dd81f51c810d2603b8073201a122480742c592520d24162492988ea01dc9d888fb9d3a121424390d8858b176c162807700e21ff407080d700e600a4103874307720efc14a82651252122480690611f1623ec84d492980ee01cc8079063213a3e3447dc16d054a23ea162c07700e21ff4162867f0692243e06b8cf7040d0d2623a8077105a4e22162c47501ae01dc00d80b7058602e40ea83bf27461be437b882d125238fa15fc281057e01dc82280770912411a15fc2c50502122415f813b01e600fc668807700e6403a162c2bf050204ec0398077201a079c079803f1d410afe140813b02ee03cc06b807700ea01cc013801b035606cc0d682bf20fe40347c5903703ce02d40d0829f07220b145a182b520c2426c938820b05be387a162c07300ee403403a907f0692465215fc13b0356) (ReplayFast.packedGroup 6 0xa340cf84a90136177410380d701623baa7a3c8bd11693bf610385dc8f4b3bf40d08033004e0a7463e87a49e830c4c51f4f3b827214ec8ad81b69e1b42bc29d4f0b8eca30c2783c76518a13c1610c82f305393bf606c829d0066068277ac11b02a93bae77580389ddb08cc1694eeb89c2018c18882d29dc71d945c74ee181ee4db276ec5b1269139ce397935e9ccb157c94a4e4183de39ca213c1ef084d347608c8d1c8fd705f43f544cd81da133271bc0f726f1222e16d888a9bd303f41844dab80da4ad26d2c0f7252d0f5617083d49b43140487f472785b21c9a6cfc0951c8136560238f969b2712047fa4d4383e24d6a5b9c5a9264d292e37c9336948703c46d24a4185de34f251fc67f0d8928760788e3691cb03ec47248dd81f2237241fc4ed107d23560fb88d491a301bc46849f98b5627e24bcc5a712f127ce27289f28fab040c3ea48f1808a23c24f3c5b72769258e090818692a316ac95048c181d623024a7c08f0e561cb40498da12266367c0488d95249e364c9668dab0dce1b7c76e49458cee350a15cc2f50571250e1dd93128fff19945b9463b85e628fa19dc6810cea19fc161833b01b602ec05c89e9004612ea19dc6810cea19fc16188db096e27a401180bc858718ec50a80b8817f19d405f40cb80b608fa05fc945011e0234049833b1e8602447b482c31f22250c340867d126e287405f80e5052e0a6410983a71eae3e043ff8f950ec2032a3ffc093011a1a8c2808f93062a187c7c440cb8e9e292c1118962817f251419d80bf011a2514048809306763da434089370cfa023c7a1894301b20a5c14c8213074e3d5c18b8eec817f02340498f8f017e3e2403b808d0122024c7b480cb18fa1b0a05fc08d0122024c7b48681126e113c50e8093011a02fc74280710196450431f83148197023404980911ed2022c77c40bf817e032c0648093011a11fc3bb861f1f2516661ff85488677250c340894512a212fc04680910cfa0cec06d863b096e00dc01183ff080a08fc7b28f671ea23dac23b894f010e124a19dc94305861a044a28951097e1cf405f80110006023404885990ffe279c27e84f91ed63dc47b3833b1ea237a45208e7c867702340488f711ed6023c79e8e651cfa290c7b0833b1e3206fc2ee4e65817e0044001808d0122290623f807f0f0246ec93e8f6e93cf2514048808d0e7a250c4a884bf05861a042cc87ff1eda4ea433e808b096e00dc01183ff01ce08fc7b28f51061e02340488f6f0d8617fc17e86a914961d347b147ff811e023449b87ff01ca13f427c8297053200dc10e84bb033a167479d8f471e821b8c76e47ff91b612dc01b840b14820a6a2ccc7ff12862514046809112a212fc7b58599004612dc27e84f91ece279c73e805500a63d4478c833b14863d822ccc945011a02447b589430d02023c79e8951097e166427e84f91ece279c73e8de91ea2290c7b0833b1e32046c0a64de984ce1b0a521c26b0d85279e05f800308fe290c03f4599811a02440478f3d0cfa1cf446d84b70b3200dc01a83ff047e3d947a88f6f029a17fc78c854914dd253e4f38223129d290e05f80cb1c6528560108023132f0a5c07284b68fff250c1618681126e1ffc4a884bf142a039417a82f7096e1d842028996942b24dc4a884bf052e0a6401b84bb096e13f427c8a43132f19f404980910c7e0c544cb8a1494871cf43ad87610dc628061d3859c932f22ec40089970ece280250ac5e70cb528363118776928b250c1618945141a1cf408085dc941b1a044a884bf0172016402880bb035602fc00180c7011e024c0488a0d205a3b5c7e781c1207e05dc6f44a0d897e02e402d8051004224dc77549f9833a167a4a2c9430586254425f873d13f2036c07f88db096e00dc01183ff081610142ce86810c7602f40e385491286254425f80bd0cfa08fc4a249f992a212fc39e8681259202ec05c80210046014402d89f9097612dc07284f9052e25124f4c73f0e7a256e0ce89538b3a1bc4896494592a21cf404780910cfa25144a9901d038217724a9c49312a6279c20a8a0c92a7088c4a94945811e024c0468091099640a4429885d033a48844008d0312891ffe4a88093011a02444ad867d1486088c15687ff10b6132c20d8417142a15e44f44d03811e02448fb49f98046016491f84ba8c77036406d8297006e12da161c94312a212fc00180c7011e024c04680910d023b8431d902d1ed227e402d80b9058602f49aa80ff211206ac0e38d0293f3024c048808d1ed219f44a88681097e022c82789f902060b0c850909f2592006c02890971dae12142ff89e709260c3c27f80e693f30244049904f011a3da433e89510d0212fc05f8003019242247328ef5020203fc84f903f1dae27e477e9319212e12147714efd81260244047902d011a3da40e38fcf06760d6484749f98122024c81f908913f2424a77ac08d0122024c7b4808f205a000c06380bb017206ac0e081c700a2340e81f8fcf1dae05dc6814e65812602440468f691cca0244049904f011a3da4047902d12a212fc05f80c7017602e40d581c1038e014481f8fcf1dae05dc713463b9dc2250c34089370c76036414b829904260c5c33e808f012602347328f431eae0e9c776cef5020a09c2732c0ff04e118ee4a18681126e3b8433e800f0192024c0468eed143a18ec7b98efd0426))))) (q (q (q (ReplayFast.packedGroup 6 0x2c564cc895b1e762c54592cb250ece2bfa58ad155051a26644ad8f3b1ea23efc56f849516162c543b38afb0bc6088c20d89971d5a12dc44b803700460ffc458823f20ba1d2432a4b1596162c9c58f822308363ab444f857710e644e458a4b0b96161d9c57a4adf95be1d9c56e4fbf92b63e027a8caeb0ece2b824adc5ab0772256a79dd155051a3cec7a88139035612547e18fbf242a027c927876724623132927cce32463106c2d2921c9f7f0a3490b8c99194216947df5213896e44fe20593509f871c741904f3ba2aa3cea7b2d3c30c7e09643614f3b8b4a0a3489f92310ece3cec24a9213027206ac7e1809f1eca487420a9235989e15f46064fc38ece30747dfc22321120a3439790a7132e363c25b80370046102c0aa823f0b3a3f0c1d0874d1f7d48c62d28f3b092a0a3489f9213027206ac8449231013e3d9490e8ce5082a15f46415231994632741118997096e00dc01183ff02aa08fc7e08fdd883215f46324f3b8b4a0a3489f84952426485c09c81ab1e761d9c59f841b1fb9457e8af833e9fbb1d9c844828d0e5e2d144cb8d8f096e008c20583ff02aa16747f283a10e9a3f7279dd089051a485c09c81ab0e5e2dd45b58d8f08362d1c4cb84b70046102c1ff81550b3a06141d08fdd07d23cea90ec1390996215c42e886f0fa214e49188513030a167290bcb570ece2cda909c7690eca47b68d58c25013e31447b2c22308363d928d5c7652465457e86b8814a27f44fc8aad019132e12da8a0c5e70d16195289fc5a5051a1cbc24a90351b1e28542f19105083644f404f84cb10a622c432a868921dd44f65988767165144165cf876716fd28565c38767176d164604f84ca8587164450a82c30772067487ac15303c1427e2ce8f638db61d0a700c8170685280627e80e693330a344cb84b7006e1ea63d48296932f13f435e4591806600d44cb428d876e1cbc500828d1b1e1644700428d876e0a344cc8a0121ea1cbc84f8f631e15427e1db828d1332280487a872f213e3d8c190509f876e266487a872f1ec60edc81a909f0dee441409c90c9a1923e063b48f80a20b44f4853913f0ece4414627513fa20a339289ec7690eca30946289105883644147569115913e228440b887321bb43741a1510584420c4c1654f63813616947b184b70056163491a82cea1ff094c31e50f581b2039418684b7059e008c05b50dd8da214e286dc6890d79435e439853aa1a71c0c61f4f659d5a4c8c2654a019eca434c5008f0a9ecb3d94869c6f5213d428620685fa9ecb3d9437b909e9ecb4284500c3b70e5e169484f8f650db62802850c32104f20a344cc84950b4a427c36d859d030a40d47dd90a72142432659390a98ece2c02850c1392152428462750a982721d9c67291e7083622d445d881110de1f4429c81b70da20fbc19f50a79846428e3b38ca29f771d943b49035184a2c0c628841b02723eec8f350a1a3ce106c7ddd21311693e9e7d38fbb035e3cb284fc5a512714226296819f0b39421e1ec90818e2a1d7a83fc3130d89418e20d9138a0c31cbc19592809dd7101427c84b6933316ac0ce8eea851b0edc2d4828d12b6197a3cdc4fd0d71197e14683b70f360a3432f89390dba17741d88999040d1e6e268879a8cbf0a3404d84a70b52197a823c769130941160d18e00a08710647c4479b86260b3a32fc3b70bba24e436e83ab0cbe16343cd904185fa1b023cdc58d0f36039a51ec139147924e63978938a0731ca438986f2a06f050401c4f958d163e52819c5bb0b09166604d8039029a16624ccc1a301b600d496146598b6610f44cc428d851a1964813d0270d79404e80987670eca311a809cc490ed2336232cd0130cb20edc39790370b5e363c785d0330ece3c2a819cc330ed232da32cc3b705161cbc13c8495206640dc2d78d8f0e861bdc19086590ece1da466c8ce520722c9a32cd0410eca2c0462381390cb141065818c4918a240e609c85171442479a190d21d0ece0c8232cc5170a6a21c443588b722a619643a48584a06f0edc39790370daa439a81bc3b705161cbc0718e570ebe4b0c1d1840b081a0ffc37989f70e7202c427050338e5e40cc2d78d8f206b40d4771c7691dc540d65e08767171940ce39780e30b5e17747b191cf23612e2e5de8769171540be0198035053a0394961502b806a008c0a95029916e479a4f3c43313cd038e01580e2a04f13f496183ff13cd038e07192c2a04b16343605021a2be36a2809d0130d794076439889ea02713f417b90128c831c443205019881a0ffc3065013853a00dc961500f88664c927fdc12103453fd646c880f0f4e0cfc36885349fa308d430a4a21944222d27cac5bb1f293ef613a82b104e53e5e38686369f2b114c86e4a75827204dc53a4f91a22a1bca7c7c03906663e2e29486f29f13145c8f091550a653d8e7b18e569f031d945814f738a52059c91d4f6b827204dc5354f658ebe3d8e36a87429ddb13f4360428d9dda0a327afc2f526893bb677685a91ec53bb604d84a9094e3d9405983bf03363dac14e8f5f05d63bb27b8c7670ed2300a7b6d1f722be06927b5c029042616341694f658b5206747b1d0f50b390ace5d3876717010a3614685a90b3a16a439686db05661d0a7afc29d01c200e27a8d1ed177d0ace15986c49dd7167436d872d12711e962198492851b129c3d285a9076e) (q (ReplayFast.packedGroup 6 0x2dac5ab8b6314fa2dbc5a7841b08a604dc7ef4b318cfe236c25d9133081a13f47cb86810cfa12545988767264d2d66161828d0cfe1cf434084bb006e008c33e823f07fe00d419d873f16b240d43b28767189e429c5a2841b0446054c55681371f812d6646d80e5097600dc14b8023006a12545ac90452026054c0f081851f12106c5cfcadf214d2e669198b7496b33f746724b31973e2edc5988bb10836145c2998871113a216445b8ead21b6132a587c41b20be1d2482e42c3851a0b0c39784c9051a0b0c37a89390cbe2d62585c41b08323182161c2c30641266609b853485870a3439782c30dea2c2c2d789390991265e397935c8cbf16dc32f42c3851a2c3c161828d13322e642d785dd132e2d725ccc4bb006e008c1ff823f206a2e8c5de87670e5e42a45a290a71732313a5dec72f194633945ba8b99164d2e8e3b487650e5e43245a38c2518a22e661dc85b10836088c6e7874293330b0c14684952026145c86490271732429c4cc8ba199ca2e6e3b38c4e97331d943b48c51133230925aec0e301364b0c8d88023020234847399355016a1b748968f5f07592cae0c2827922591b3620d86cc9333106c4cc88710a650b0e5ae82c3051a1cbc19084c9932e132446d42c3851a0b0c587d019132e4b0a161cb0b16ba2cac587828d0e5e2e643b385af058604e46278b4504464a5a5cccb0b16ba2cac587828d0e5e13245cc42c3858617725ccc139202633945ba85170b5e088c2ee81f922aa14d25c8c09f03792d760d5828d0cbe2d6646d83131dd92cb664e8cc119be320c22984151fbd2cae587828d0e3a2cac59681392026145c2d785dd03f214d443a87d1037a02744cb91b0965b1da43b28495097640648f64b2b8e3a06ac1468495076e197c46d84bb1dda00d420683ff208a09e415886131f750b0e2d789971b1e4b0c16191b0964b068c8964b0f83560a343978b0b0cbe2c3a58fc13515292c3e81a84c9932e1322585c28d15cb265c46d4a918daa1b6431b4a71a4a21e6a264d2c3236216bc2ee8d8f0587008c690428da10e0a32159cba50ed22e02146c4c9051a19fc33e833b0d020b0c54882b316b232d46468b0f1956027c3b28cb30afa110c634815114e2105c79042b3851a1a0433f82c309920acc548828d0992125457285e31616088c58f809f1f7e105c785857d18da1d9c6034b1f8cfe32443b38c1696171a045ae876716712b9633e8caf0ece30aa548c28d0d0219fc16184c90cfa0cec24a8b2b17322e8c5728ba71742027c2f18765174a15f42218b91082e132c7c388530e924c7a264d0870991217613c91e689930a3433f833b0d02125416184c9164a19fc39e885d15222c2c7ac8ca10ece3082585c67f0cfa1cf464c8ce3013e1d9490e8ce1082a15f463f4a918d02485242ec67f0cfa1a045cd8bbf17662cb404f841b0eca2ef42be844302a22a4409a8f2089930a34340867f058621742648b0b163e088c20d8ead1ea2227c4508873102e437409b8a750ece29aa7f3cf81164d2c7e14686810cfe0b0c33e8fe7163e1d9c57d4fe796162174264828d0cfa1cf424a809f243a10547f387670eca48d286bc8ad108d3f9e146873d10ba13245858495013e487420a867d19063f9c2be8ce49fcf0a3433e8fdd8ed23142585c28d0d0219fc1618b0b10ba1324146867f0cfa3f747f382231ea210643b390d70eca429a86bc67f0afa30127f3c76718393f7633f867d193a088c56f8ca31fba3d4609c911525392b7e3b48c2489930a34340867f0586132456f4f35826e27a2264cf351ea2106c2f1828d0d0219fc161885d092a04e426487650ece19fc33e8681168a15f422181510a763f944388749268513267a88495051a3cd420d885d02721a0433f82c31dd62d1c33f867d0d021da45ba857d08862d3c0a8853b1fce3f7c438847d09913d4614686810cfe485a79ac28d0d0219f48a54a158bc61a045a08b45228215f445a8b3511363cd24f4d0d7113d217614686810cfe0b0c7a88495051a1cf439f867d13d22854882841b013e132c429885d11621f448f3827912a606140dc81f90e7a1772882c67f220927a6146868122790b0e39e82c313d14c9e33f867d16fe2e1c5c78b890836178c8a088b51136180432193a517194c96129863ea6471b8c3af531384421044786428d851a16a484f92c0a6170c5c36252e78d9e1952966d2f70689494692886c4a4c3498436252c18bba3bf408486c4a5770cac38c8376a1ff1c6487f52b5826e29b2950c31701cd427e39783b9033a427a87ac0af21e94a5e2ee81f922aa14ec29a84190a2a304c2ba8c3ca2ab21c443a889d0fa2455494e529582720d14786881508221f3c270809d0379493e1bf8adaa4634b9c9bf5155837a104404e84e096f30c5c5bc50db854a479a1c6c38d0f6d0a36843828c9f871c2c3ad4fbf89964c8c3024f598836027c90e49998bc622dc4cc4b15862e3c6a4ccd0db0ca9256e265932326610a364cc895b162a0a34159cb130ece2bda146d155162a0acc1468fbe9ea71a2436043a180b602f2146c7671332256c146872f1e162ce44cb8c171856169425b809f0446363c01b8023081602f411f859d1eb20e843a68f529f7f2c5414689991e760acc4ad8c91196e2d74657809f044632bc6488997096e00dc01183ff017a08fc7aa84170afa31b279dc71d1e15) (ReplayFast.packedGroup 6 0x9e429a835310e21a2445b91e7092a27e42e3923703be4acc3614dd9882e4c7a64bcc83220a0ee464e85b10e5e325c33f91fd277e427c9a880af202640d43b389d1168a30f42dd935b0446327446691191bb14d7685482aea13f19fc1dc819d213e00a45b54c978e5e2dd4531867f277e2f04111909f26a202bc531867f0e5e4efc8fe83b9193a16c464b935b838244642ee53518cfe444c01584fb2361325e5e08cb7192e0ee44668b6b00422b6c0a981371a91427e2d883b9033a427c1d6912d2286171c94253499a5e21824fec0db0ba9279620c8c6293bb4ce49a189fd13ba27949a45105877216c488253498c8a2c2a9a1c5b114221d6a652c5170a3232929a0c04b13454cde9a090e48ba30ee4397819d0a4a17445b5912d0e361bec96351eda3da0cf292bc11124ad282e2f98a0a9a6b19fc69a424d8bea093431e53278856152287ac383155527de43487dc8ba3325c1dc819d0a4a25442d583ad16d616842e883d7004200a401b84b721ea27da927d24f18b93d462dc8f50a27b226c4088345067a04b4367913d0a914c7e94e8499112e454c2c45307845a08dc01c52cd8e32094c2f9845f0c794b0646681bf069d4afe230863ca52f16e424a8584a503217465152358cfe1382756c41b13d23ab2293c527250148c69a091e6a43b373428452178d421af2510c6c70c050d4e19288cd225a0d4c13c812d1441485644088b30b0e43a42dc86890ec5482e07e920aa3fb19fc4cb501fa03e14e2821d04325393e5e7cb880ca3db4bdc94e501da03a4a72882c72f22091dfe3bf8896a2d3034c44785bc868304dc1a04b6f86562dbc4b64c97877200cc64b5159912e4bc28aac3170d85453e0c281dca29717844654a21944243a289ec4110c09441633f8d8ea1d3178c32b50db84460ab43e18344a19b1cbc95f8b6aa1532004450508984464c5282fc4fd227e4b0a82ed3410ca9416e03b82cca0b314e480e9330a09b19149355045871e456242ec4990836019c7c48871030a22dc42e912ca087454c44b50338d8a409e1338492a01f3ed42394f95804200cc7ca500183ba077c02c81529fcb04dc7864fdf8cfa47f43074c6d8e5e31b2308c5e90c213f7634485b91f853f0627d88da9f77149c3794f97a2a6161a7cac15319993e1e37287b69ebf04dc9184f59851a3d5627d84b69ea31a243ad4e738d4e1af266fc71719bd395e1098c8c9b9f19f49e14ce38cfa185266fc4630c7922f63bc88bd101a214c45a833d09960a9432d4cdb91b21c8a666c1dd03c2040405c4cc18a2e439265ec021006e111265ac23b0c2932be7448b97156e0dfc6094cab812e009464c4ca186620eaa64ec097005e2daa64cc3ad075e02641984c9783322daa641c3b9176e06641dc816919050cc619883330071324604b809503c13236175829699070cac1ec871516de0dea63fc5030eb931b61d587ff0de531a638c82530bd218e2632c63d0c723186280846a977f1a0c8074bbd8dee1a0c4cb4bb98a3240ca573c3b907560eb449b819915cd2ede19583d907592ece19583d907552ec6911849296bb0ffc25d487b90f6220a42dc05901691666340893881c70c3c13640bf8e5e2d72015c0bf0df21cbc04d802b01c616b42ee885b11b612ec0728037006a008c20583ff0b3215241dc81bf0e861a0414b8b6b229e384c3728e56975b1b3c1a144c9844613225d4c035004605325d1c7190bea1bca5cac059020602d25b7c93707552dae89683ad05ea0a5a42dc5b30cfe1be44cb885a96bb0cac525485b9272216a45dc6ef0755216e2d9867f0bba2d3c5ae44c99022226c1a184c90c09197e45d88b90fa2216c32f4b65a1d21c8a5b1c5ef045e183a5afcc25013e2d1a015c0bf12f2147c2d39089005619fc9604b59a59a4a72015cb4f096e00dc01580230b312d3e06d8efc8cbf027c26581bb099310440968548851b19f480c40bf8cbe2d3c05f828d0cfe1cbc264465f969e19fc05f86f50cbe24e25abc67d0d792d3e14680bf0976102c20686f50e5e0cac38786f2966319f480c84ba817f421c05f8f0a965b0cac1d94b258ed22e92585cb0b26612c3e20c933316174c1c44f40bfa10e02fa569c7410b622c9253ec41b1ea129e628a8cb8942b04e498d433b86fe29ea161c5b722d104c620d8f88817f0a3489982c30e7a1cfc34080bf067619f433f88db0976039427184fd006e00d4011840d07fe08fc14b8b590afa3e5c2bb815302d2285453e8b0f15a62c2c098822316ca29e45af81370b763f92098cfc1209a417482c8f552002416c82f8131026e0b8c07881f50a9a4762569cccd193232f466d8c7f082a2b4a587cbad17662ee45d48b9516162b4e2dd8453219929f625d8023006e08fc53e8bbe942b0a34161867f0976008c01a88db16b2054c39e857d226615dc20684fd1f2e1a0401b867d047e0ffc19d873f166229f43b38ad3142a088c5878c1b1832307c7ca8c04942b19fc25d840d11b613f48998f970e3a1a0424a8b3708362852569c28d05861cf439f8681067619f433f84bb004600dc11f88db16b215f48998577006a054c5988a7d0ece103427e8f97186e30346258f95188129f625d840d11b613f48998f9701ca00dc14b83ff006a125453e8ad304462cb40c281e120892cb6596841b1f123f0409b8acc965b325c8218c6495a72cb409b8ad294fb))) (q (ReplayFast.packedGroup 6 0x183c2ef86ef0dc2398c00e801b2836505c91b81c30b8e1672a0dd0ef0d124f6c19090131e16019c43888b70caa195c24c8adf27253f969ed90351e163a9c7f281370ed22b6aa0cc5b10cfa1bdc3a186e724961152a0bc5b101ce171c2ee50538cfa17ac9259052a82b19f49e185e904a6504c11d8d9ca8271c6431e54118dee19f49e4540d9e0a503431c540f8dde1b848fe540d8d321a9414e540b80c2054aa04c6e70e85501e2f7904a993300e40cc8c989f771c6c7dd4cc39d56330a186c2d105a60c3414e5085877a078c0ef813f2109072603081c9088a10042d0505784fe0aa2786c5c514ad3ade82b8f7f054a4242753d0351e1a3c2a74bc17b1d6e3a9c74b5405961a195aa01c4531991500640b93ff91c61c8a9f4c6990cd94f9e9f492af27cd3e2e38b8f8aa10b025c01c453f8c7614fa829d3cf1d75413e04b809922593d5e7ab90530546413a825c67d0c1d3d86842904b054e3d829fed3290d854fbe04d93ee998b1cb498093348a7f18fc29f884c8337066c66253fb85d60a6299ac52526690a3614684b6a7f30bac178866ca7ef0bac14a53f584fe0e5a521c04914854fc6109829aa7cf4f3c9f893e6a7e70c941a753f18cfa1a747768944a41b48340ef53ef87fe00e29f6c4bb0bda0ffc30952e986364ba29f5c10f02bd4fa62f5867d0cda19c434e93e7851a12d29f2c10326b54f8e17a829ca7c34b140c453df881612d29eec16906ed4f6e3b2876727b3308c6238c13171a2f4462a8c31082a0c6c3828517119d16267558588a4af0b841c99256a7af0bf435c53d389fe11b29c9d39316e94f3e2f5867d128a19c41099378a7970c8c99a4bf397e60dc2652c5ab0a5a066c92e85ab1dba167425b819b224129e66528a79194d4f2639783b919053aa613f8ea8a78b040c36253bb9c120dda9dcc71926021bca9dbc03f00f94ed64588656a7632f4c13f8c5aa7530ddc9d1c1250de54e4e676827f18054e2638d8f8aa70b183c377834ca6f319c434f8294a6df04fc01c535f8636233a0e6c1cd0e850ca6193832900714c0619693009bb301d40708dd8a6b71b04994c0d901b61ae2980c32f00714b0635c86c2a50345bc0c4524f80da4eda8fec3df06e5434638d8529065e1bca866c5190b764592851c0b3260114168518505249e2f02851caaf18ba0e0c5c7450587021412821c061088a054c1918cf0a017047408f86f2a00f19ec39587429fcb2abc7f28c329e770cbc1b94edd8b56166a754c1a507924082213c20f084d376603983df06e1333691b80e7015a3b72662c52d0b39330e3808cc492a70efc2f5867b051e19b4661819d0b56254c1d782fd0eb2384a661cbbd0bd619ec147866d0ce213f425a83ff046a184a64ec67b077e1cac641c5b10e852d961dc92c106992b9e29584b6894b444c8d884a5223925e601685d08a7f1c5c31c4513a1a20cf21aed00b1d5211fc80343538656144c1a986f923fa0d7438e85790ade2b9c3b2876906422abc61f8c25182a178c1c187030c922d94995451386ba1c7479d8ae7206914165c7838515290eb60ce85a086bb320c79d83530df215e42b7857b23fa0d7481a9281075a0cac666819d064206144bc43ad86560d4c37c91fd06ba33342bc857b1e76320c2b7819d064240d494081850b6214142a4841123da1b441d64505864240d49408513075b404c2828c8b1946105c82190e486bb3cec64183530ade15ec37c91fd06ba06741909035250206fc0c2853f0af216c41d689798a0a493a2c4c7051985141680987671bb10eb62ee85b9206a4a0489e8883202616246ec849921450d7629f83b90656327439785b10df21d0c8fe856f0af223341d68b6b219a0f5c014803706ba3a844bc84bb2652176490c923726b61412994c5b113f24ca24bcc5b112f2497692e85a0a5034d7c1119280a6db2db41118bbaa6bf2e341118b44999b16c41dc8b6b00423332641c3530ade320a9adc6bb04ed4d461fe846ea543178c32a51ef84ea4aa41374f3b87720c941a9814907160d3a6eccc3d1846317460985bb1bb127e64fe85dc90bb012c4f5435386560d4c38e8ae706420d4c3b48ae706a621743b28b4690bb2b9c1a98f3b254227e438e85b107721d94809903510ba088c33f901d0822106426b8c15005615d48f752a18ed21bec8fe83b92542217638e87652026217461252a187720674466838b06993cee5738f3b06a5427e2dc932e93f3427c4fc4ae78e2a0f6471d8ae69f2b4ce43508be30b9e1b0c1ed92a094b74c1c1a64a358a2e145461a49e587b238ec641435386560d4a4eec41b13c9254620d90a68ba300740a98c9086a70ee464e83530aee174452d85b126a20c822e8d35b06a617442bb857512a20ee47ca8951077232742e68c010e2628d428b885d13b928d62d88a3514213e567ca901310ba1d9c611535b86a615dc1dc8c9d1e16285c2d893518b9a284460049518b8a25422e8c3530aee325c1908c970ba24c7e5a292818ece2dd22e8cc970ba23c2c33f872f277e404c81a82230aea407420c910599161d9c609501da03a019a64bc5cd210d0d4e6418c97274a0d4a7cad28119b10d4e1dc8f0b06a6404c190885d214d0d4e19089f906a63c2a4fcc3b90b6206747ca8b6a86a70ee40ce83ad225a0bd45b580290042233464e86fb069a0d748668513077216c40ce8ccd025a) (q (ReplayFast.packedGroup 6 0x3d5e24c8f56a92b00c42235493822e057aa48c1170325523e9638294a91b13ec2cb9362a9170e9c88b548989f64d8a7fbcff70a9a3fb2a43c403088d52169638a98a90700f403e54818d0219fc5a6809f18c551fe04f8a7aa8f706847ffc01f28f505e60bc81f902f63ffc74b547d8122023c79e4303841a0a84181547b806a111a424c1e710920572a3cc16b02e63c72a3bc2d7061151d641e8796a8e704840b4547180a6054aa37c4f9080a11caa36c61d26e21fc4457864aa6fb187c9be8458a8d7475c22c94698022519e00b8beea8bf0ffc7aa54458cee511234bc4f70d2d492625691c49f0f16942e4859c96a7517c5aa4b5189ca142a5a4c063047d0e3ea2f8b551f0e2d441c787b70e1a2d4c322857d16913e1e1c782391f0e0d3439f9248a8cb0d3439f860ea8c717cc233863ca8c3052493b545f8ed22cdaa2ec6ed0b3a16842068f54a8b713ec25a54598be218e234ec69d0cd9492692487b6a8af018c9f750bb8c46187485d4eb985b23ae2a2ac0fd0a154a9e03492a6a8a703f4182850b10d2202aa28c03f022206b40798f5983263d6403e544f8982243aa26c09905e6039aa25c4ed07f6115aa24c11103ca064a10ec299052a0874335544782420e7a6c4c1f51b1151162f5866ca8871a6c3364a0f8b4e283a970c3c325c1510607a807ea87f20ec2105147a28e06da28dc10f0a361542a1ec383070a259a915c667096d07f607981fd245601f2a1dc435274150e638d838b270d50de03a8073286b1bbc3708376a8670c6c3bc54318a9a45aa902c3b7240950be20c9058a41f19ec907542d85ee4b1c9ba4e3789ce38da6f4c2dd1bd10f560f783d4a84f05aca1353e98cea4fa21d6c5ab075934d62d98d34a8571ca49824fd18d0a3f427a2c6831e8936560778d9496e719e45b94f0d8b4a3c320cdc5ab03354fce1da93f2a78f04640b447a181261e828eac06b23a945e60f491789c4f03cc713461180d64f1a26dc70d0c21136626d873d09b150a616d881b23a6222aa13c1e727d55096242804300f945ae0b88e3708fe44944638015000a45aa3cdc5a50f35508e0309137029d50862f9846aa83f07ec7f2541d82661db2a0dc053011150661dd823106991ade38886b70eb9505633e9216a82318345b1931ca81f04e43b653fb87761d0a930c0610889456e8b391470ed9368e3538da29fcb145c09a853522b6459a6ecc2f11a791e6e2e485dc851b498435e41c98dee19f40e483bd04720a320e4c1c90b6e19f437b93c90f36376421d93fa9bb337647f2479b8cfa494435e8e990c1a135c2f5879aa7f719f40e492fd0d8a0c5c92886bd087e2d8c21680390afe039c2e585011ee5137e04a809b09bd4f9e04b809b0b414f6e38c825327b3059c1bb4d999b320dd2655d30127112b5e18786a50d8510fe33e843f196916261dc8097013203747098caa839319f437b81c9077e08d4146c60f0dce320a0e4c67d16c61bdc2c481c90b6a2b5c7a393c91bb20a34488803903361b1418b9118851b162433e8b6303922b5c7a386f7279214149ec828d27b64f9c2f492d8a7cf1bdc33e93c916c64f6414d8caf08de1d943b38c47187a2d1462c8c5518462f4424c845304fe42629edc56f03914f6633e85eb27ce183a9afc92713aa0dfc4c452d98e32094c632505381fe02e26ecc37d1bb13d1e2f6842f0c1907260e48ca5a82a3a620e4c6f70cfa4f242c4837d1bb24b6465286c50cfa1bdc3968c83279216c48f58b63061e0724a0781c3226e4fbc2d04ea786363d1a0e4c67d0dee1cb464193c90b622d8c18b830f0172503c753913727de0722652c67d0d8a1bdc33e93c920a616249af8505194a0c829afc6f70cfa16249e49053061e503c208935ea7871d94282535fa02640d478587650e3e1da428b8bd324664d7a652c767283a4f62598c6150c1e17b4222428d851a2cc46529120a5b319f42c486f70476183c9e4857f0a0a177c35e9347223e4f6a8fec0eb25b116262c48a4e9fcb4d04676c76910b92b5e33e84411969162633e85892786096474c8ad7085e17a42b7871918c91626a088fe527f616242f7822f04960cb410f4c498ece275245ec76523f9162633e9411061e503c56b8441085e3f942b7846f2832506c1978ca5166219f4187940f08224fec1ef858904b209941b986fd189222f4919876919d6179c676523398ae179c62d4c498eca1d9c62c8c550bce507a2c4d3fb0c1e177c2c488bd917a322c6758ca319da336466493930932114c84c48bd998648cc3b48c49187e2f4c62d8c25117a2e3a2c4c5df0eca16243b3941f98b2311c61e8b8d168a2f4461188bd8a320c6c24c88bca837448435c90eea83319f437b8c830e5a2cc422a540f8c2a183412c8265281d505e37786e106e947f63b489da9fcb0c3c18b8ad7282219f42f5860f27ce09949e784b11bb224440734ad78cfa1b1433e8ad70c1a1b84377861528220c3c12c826523f93d668de878295af19f456b86c48c6318c43794e638a2e14e256bd411062e4b24a0c830f0b6244dc829867d23d6502c7318dd915ae3a9c0e185a11eb21672753c1d9012e505a56bd4112832505420890530cfa2b5c110860f0bbe506a56bcfe5283e0c8481a8f0b1d4e179c09b8ad6a83f0c843b28767283b179c62a4e63a8220c5ca0c8735282a0c3c2d8841120a619f48f586f704ca) (ReplayFast.packedGroup 6 0x254018802d003a00bc0a781530b5642121e4c313047d0f1624c905d0b090e3633f86bc85570aac06f8031071a15dc2be846a871b0e341e289610b120f247528c488793275497e8a0901324fa452f89a104fe23d451c849907924ce490b8c010b7219f45148975246229221e4c9a113aa037404d809914ce0f7c1e490928b1316241c643c5871a1a044ea92171da50ec634390f2871b0aac06f803108e60074017802d0aea4da2155c3b113260f1476093a513420e2c191941912c2295403c838d1b7a08e452f82771cd209fc17f894105564bf404f8a08932b08c418982c88b1327543508ed287634e944ea83c5274a262403c8095013216241d883130d024b7c83482c9077e292435f899513de29524cac9411342037438c82530d423af413a83df1b322fe44ca89268b130f149d2898900f20354018802d003a026401789611cfa1c6412993e90c7e4e0c52f86a1293208fc533827306fa3aa449389a10b1225040a68207143539f61e293a512c2026452a8e7d0bfa36f45278a5f05fe3d344d0827f055628cc2408489213539f61e293a500f2542a519c03d0c9e526c457878a8557179c04a809905563d9c3fc861b276923ee24088fa943707ec0998fa8932b035404c8097035607ec09982071f363eb41c98fb091eb3e7c76947c38f86415a1e3c99504fe28ca1e2ca1b149e3b0450d8dbd0132025c9d288f514be29544ea867d06262584767860f1f421bbc724912d134209fc84683c504c209ac9af8ec4878b037c06e80950116026404b8ebf1d6239f476a861b09da3b7c35c8ed91d1611f407884c3078e0f148db4ecf94364e94760831312c229546de8a5f01be026c04c809704b2099c75f827f13422cb475293d714ce41f43458ecf0c3e3c027d0c74114364e94760831312c236f452f867d14aa1bdc30786ed27ce28e497e8a090932423413f89a113264f247d0508d8136026476b82611db53e864ea83c11e9b3a947694e61877e39821d8c099012e0cac1d84ec5a0ca187c8464ec1943617a487f4ebf9daa187c7624e7f9e9a3e8273dcebf1d8239ec1508e7e9d830a8c1528ec0a0d3025404c92f4a0cf09843614ebd8dca3af27b0cf150bfe3c8279cc5a50b41286e9d2838d871a286c6244ed38ece299a50dd3a51da62f8c52a8e1514be3a944d08a1b04c20c4c79c4a1ba74a286ca7f896094374e947698be314aa28fc5048ea51342385452f9067006200bc2fd87150e52037c06e80d5012a00b400e809904fe286c12e8f6126be1bec19191e91cd20dd4379814f0a3a4cf2833c095013209ac134826305923ce679c827f12c13b4e9d28ed324822952769cea51342385452f8ed31e7209fca8089609e73543c50dcedb2a1a286a76dc09b0132426430f9068943712fc5248031003a026450d844b0836425430f90669da70254016801d0132098c130836304ba28fc1648a0912c209fc7b0935f23d239a40a7894112223ce451c4ea58132025c1ec8b2c871b0e34a834e8b8e8a026c04c8ed71da63b7c27683690eb23a9476d811703da15342c185c31d163622a88c09b013236da767cec50ca63b3aa87d2fd141152de0d781fea64b151c224438d871a4904624cc4914cd490635093249da3488413d49938132025c1da924091a323444c98d429d7f39f475f82a71da11c3638885f1296d0e36386838caa0f541c9d2950b949227be322950b13dd543624c89111471542e018801d25fa52c424955098a4a168aa83d3a514a941fe39f907eaa0b1d0439f843309c218545a18a3ea8cb1b843729464aa07496426e5501862653fe34086c49b1f1a046c753cd8b6610ec9e68f44a9fb1ca43a14dbd8132026c6de4d4185a2040c05b431f8ba63502097c31f025e0cfaa7dc41b2661395668d8e551ccd53e615a9222a1530abc8548604a9ef1d9c56d54e7a9ce2e92a7ac105255153ce3b48a80a9e30e145c354ef812e039aa76c5011c1153ae39b86c49cab11fc72a54e98aea32ba0afc10f03ea057aa73c41b173953960d591aea9c737ac31c54e1821e0582a6fc20b048d5376367833ca9b71d9c55654d9a31a1802a6bd1bb106d46be078944b098646baa6ac1f327d5534e07b9424a9a3084ca2b54cf89863b82a66cda31801532e39b9118a9932a4c1118ad0a98f2c4409b8ae8992304b439c873b0df21bec64888f8a98b1d9c66454c3861e093c13a439d863609fc1ce5019a03212daa60c0ad05a552fe37c83bf21d952f62ac884c8817102c2c992c2a9771be41bb93a9149605a28e2c157238952e69638296a96f1aac31b4fc380b202f211ac2350d0a183a26dc4db1f8532ae65580389bb3140c6ec54b58e221aac31c54b38a4a4f7aa58c44b0af2111a18ec31d067d52be39e873f03bd52b62d285b10345414e0289052a9574f841ff81888eff145c2f1841b0c0212643bf5151a27214548a849758a3225d29f4c5f127d152a63418614823f046c08f859ca94f16d42a44e4987163922a52c69922fd528e39d873903b942ae855861f20d9528637d834f0e6a1bcaa4fc2e50491527630f946a941b13d4506539f80860fe4262939f293703ac03f50d585ee0a72841c4170c0141f686a907d0c36420a86ac61f0c3a43527d0cfa11e453e767ce8f169f433ecc0d78fa09f3b3e740d78faaa93329244b0822313110b1602382a7058a3652a4bc04100f9)))) (q (q (ReplayFast.packedGroup 6 0x1fc01d8169024a4ee252cc0831cf1291679588ab948a37a407e847d09ce22ac526c8630a1d22ae30d847d11561da43264a4588fa03f42738e311015222e78d82dd09ce03f423f8a0d1e2e3cac522825b1e3a29648e98305053e0c244458a4d1e3d296642387891bc249f2526ca0d1e2e0be478e82110c3622b4448864b0c9a1a542fe83850e8a45d41ef8f2127e62d22522cf1b08fe139c07e8f15008228c6719807e945b12047954a1389ce3c9a501c55d1e5127fe1408f2293f73cbc13d40ad877e02b40f149e38e2a0f641da875d0d362dba4efc34d22c6017c0a7497b92f6277c1c1837f1845277e5bf83851739276e2af85550de5273e6188b0102722e324e4c5d1158926ce2b586f29337138403285b702a126569809238932314641e249838bc20f124bfc5b709ad25ee55e8a8507022a7a4bbd29b1fc525564aa8ff1098a3c9a4aac4c709823c924a3c0f71aba247a4a1c17102c524d62b0816d1aed24ce02c8154925701840aa491f89822d4248ec2e71ce1246662482d0922f245c30e861f1cb1245e6ff861b1bd924366068769190124261719286920b1a64a2c48fda3b2184447ac01508ad174653a8b1f15d505ee28b8a310b0905e609381a082df05ec74b81791d1e05bc751458988fe11dc77b4507820e039a1e3c675075f1a6c35e438f84a609d2155c09f027206f20c7c6830ba100be28b81350a6900961c7801d075e025401780250062063c2d89084831f063c6fc82aa871f063c1558df905560ebc1c785890ed224c479f8993131e0f1c6de8943139e09fc4a643c79326263c04c88fd11ea25349f4827f139d0e3e15592fd071e0f1c4c985070ed223f4480c94d1262273c4de89ad0f3e263a47ec095013226523cfc27f0f3d23d615589c30c862722283c2ab0136026449943c7871e4bf40c783af055600b400e8099029a25ec283864327d225fa1c7d2fd031e0ebc016801d1b7a0e3c0a68506871f36f497e83af12860f1c48e8993075e026c04b88f5071e257447e89470932062c80d81fb129923d64c983af0136025447a8905013e2424480899b09323d3c0fd898e92130ebc04a8097031609fc79b891f03f6273a482c99104fe280a47ac9930132025c3cf8991121a062c80b81fb13591e7e04d80950132025c04f8f691e7a12640c5899a878f264c04a8099122e24d44fa8955013e0f1c7a481fb1379141e4bb892b12e2260c24c879e831f0cd41d782ab013600b400e85071222063c0d5814d0f3e23d4482867f0ba234d448c8649121123d6283801d005a0cd40c781ab029a0ebc3cf80df01aa0254018809702664bf42b7857908d6022473f89b311ea120474648f591ea12644ef49b3855624ee3b488bd1c2a273a482c2ab0132245c4868499123e36f4482479f8136025404b879f1366406c0d98f42831f0ebc1558095012e063c0ec92d6831f141c49d867d0ba236f448886f9066a0ebc15580d5013600b400e8099012e053473093c917f21da44a689bd131e273c24c827f0af215bc81f902d011205a40c78ed72206401249dc5070556286c32487690af2269a48ed2d70555141e19a83af05560254016801d012e054c0ec850725ad241648c93e90c862472283c9050556026c04c85071267385c9f48765055629643218a4c8a0f24141d78335003a00b40a98095012e076447c89b312663cfc155803125fa52c449d929b09ca27ec283864310c627fc91682531e063e7249dc095012e3edc7d281af1e4d24ce155871d012e11d4324857f148a4bf478689fb093228b2482c335075e025404b801d005a054c0ec88f905561c740188905127611d432389330afe4bf49378e9913b524ee155893b0c2e0cd41d78095012e0074016815303b24b5c4edcdbd13b61da44e749db866a00740168153012a025c0ec88f913663cfc6de80df01ba194c7d386b90ed24bf47cf89ad093226f24d9c09b012a025c3cf8fa2927717f41d782ab0c9622a48df8721066a025404b801d005a054c0ec88f912663cfc7818f9d1276094c509493b8ed226cc4e44933927624cc4d9ce992626373a47ac9110af2278a2e8c5b30876137a22ac8b725cd0ebe4ed88f50556035404c92fd1366081c5338c491b320ebc1dc8df90ed2270c4d6864313924fa473e43af8556276c04d8a6708aa4bf406a8207136631246cc85b111ea00b404c80970ba21be464186751af20ebc5fc8df91cfb026c04c8769137a270c4a6898f139e088c97748ff920a23fc482838512d524161c08383120935e606a82070b62276c01685d10132037404b8e1314ce1be404d845519061aec73e904f0dca35e273ec0dd0bb2242a6fcc76912d5366604a80991bf1312600e802f0791299e06a82071366276c00e802f14ce08fc1df92de94cf26cc97e89db11ea0aac3b488bd1c2a299a5fcc7691359299e04c80950592026c4de89c3135a273c4a6896b04463d5a50dc769138527be2b792d8936719f46de86f725fa276c47a82ab01be035404d80310132081c2d893c913de53f41df81d10ed21c8448289bd131e26b44e7894d12d6126413f8fcf211e04dc2ec89b3149e4ce42b7825f08e63b6c4e449ef917a0aaa4edc0df01ba035401886fb1326081c1de85b113b650ac33e83df27c2320a4edc2ab0ed21d944e189db0c8627242ec933891eb025c04d85a50bb2167a2c4c911004a) (q (ReplayFast.packedGroup 6 0x3c64011803b1e2a3d84107936718c2185c2b08f031e1e1fa43f0822905423c6c13587271e39091e2ec8f2910863c846bc8f171e560094082861f08f20fdc2798459108e47d48c488631e063c6417b82471e1e382427e8f271e4a37a478d80fd123d091e78b8f2b0c3e210c790847907ee176479484f308b2211c8c48845224a091c0098d889af3210c7968f211e563c5c6bc8d8b09063c9a6bccf2b020a4aa42478f271af23c8a6c5cf151ec251b2414c25d1e2a3cac4148f230c973c9c3258d8a8c9b435c326482980e2041401282f901ce1404833472780e216e41be81591e5600943938f1f05de290479382611bd23c8c28092bb12151c9e1be815907863d220b1c5611e1e176479481f50a9601dc0ba81630f6246244148f17044e1c9c78c8f1b013237f2414c5611e1e176479481f50a9605d40b191250f0e3494691855f1e7e3cb431988291e36202407a8f1f01060d8c23a8fb508d93cfe0fa817502c644943c3807709ee3d5c78d8f2b004a290479f8f1e9eaf05d407a82dd23be000c03d4eb384b23c540208eb31e563d3623a848708da0ff47904f3f90123c6c414c1091e5600946f5480983e60b6c1f088291cf203d40ba8808905307cc082848f0bb2210c95480891e523c8478a801d00463d344148f3e9e9b123c8ed883b1e9a152c4268f251e4e3cac1fc944e9e9b01dc0f9806b26b2058c9a58f1102e605d4006800500263c4c73c85d9108604142478f2925523c547a688290ef61f8c9168e1f1e2e09847958f1b1ec20b6c11482a11e325134271881b1e9f03f47934f4d82ea39e40b98f13020a022401192a9012e0df40f9815907863cfc78d8f4984c20dc279fc07706fa0bfc16d83e107a61d3c796850126ce039c128826e9df31404082807101323be269dc0250c3e18747918d3b1e59118e1c9819686f33cb427580fd0c2e0b54072854b08c60de4787806b03e625f478b82f31e324af444886950e9e3aa24bec1f300d6119c8fc9227245a004c0d44467801a003c4be437988ce0de2754c5591e5129660f38a589287250c787430585ae0c12727c1232745296678781e912870da478f48e9a32201fa166c1071cf201040848f131e4e03a40f38171059a13942738f251e4651bc2a5807b2326250a166c0e9020e39e40848f13059a3c5c0b881e70082024406d8d251a462964791807b11d21e0417091cd1e3e058c1b1836b0a96403a52cc1091e26041c73c81711e4e03a423f8e33292d0b360b882df1c9d05866928d23024e4e24086803502b2025c2a582f900ea349469186e10c560d6479f8f1d1e320b340b087b10f6644948e9925b0f0e29647918f731b824d9407483170cc63c6c7928ea928963c4c6e1929894b3025c280846d01ce11d404380e914b10b36787817302ea3c4c73c85d9020a0b342b64f3f86c60be410c83a7053a199499a938922e13cf68e6836906b23c3c79bcf1d02ea058a797c4e924a53c062758f269def1d643338edf9e72175276dcf1d04b63c5276cc6510539141e038850683fb0d641b48f0f28f22fa2064c08f0192000c78883cf03fa0e440d581a09daf07a416d88949a6f120422c8d3701053b5604882e123f13b4e1138f189d9f13a4762c5d91e513b0667892829d7f01d46928d2324e201ec78a803b0422010c01c8cf11e413ac678e835f1e1d3aa646e8f1f28ee0fac751c3591e393a5e8fc81eb03ce07947948f0f1e223a3e090925e9d1b11f47954e8b88b239fe30f8f2a9cfb041494c8e791b8639860208dfe938f007c894464b87ee370c27380251af237a42ff8f1b01fa192c30f8f1705f6398427e8f25123e271ca274e61820a01c40734dff81ee01fa6fcc2db1e3d192e32584589bd3210c79083f71b86139c1338f1526fa098478b4d7990863c841fb8f2d11563c6c1338d789bc303f42874dc388fe11dc73c8d8b90863c82182c2a1060935e630d8f211ec211e493e864ba1ae192a205c4fb08152fbe03687a317de126c00b84a29abb13e431f4bf98122481a58fc47501112bae00b8280958b03f4173847f141924760128f2a915f165c899468f8182187478187f1105e1a3c329858f1e49201e30e82d900da08240078017000e083c78c82f5052e0a7414f83a7060a3c4440391f5245249f403f8f231cf222bc79484f703e22312457c07709fe4a14793810509d6482c0f28f128d1f187416c868f115e09221a4c3490c9922be3f888af0eca1932348c61d05b22314048808f001e3c647888d8b03520e9c17a829f0fe20a6441786510d21231616c806d17de206c9d991e30412083c4488f15053e3c6434882b924ea2a6432883a316d5219e30e8a751239163e30e80cf05b23c9c4558f2300ee13e42028867118a3c7c2c792851e323c0c3f88869105e515434884bf0ca212da462c1f703de3ca42cb8f1090cf101427c90fb258612fc328850b1b862244433458f9e4e22ac791840500ee0bfc30e80cf004a0b646928d23118a3c440f681f11e1e3ca42b385930b1e51bc0b4801f277209242f887f128ba21a425f9454918b09042cb8f2903ea07ac7878f13020a0d6c13a445f9e4e185c16c8a75004a01e417f8d251a4639c427384eb09d23c8c7968f2900ee1764789810b1b823c7c4628f0f0ace117c4264a758006003c9884a6781261394738445f88be118c01286290c2e01dca4f91bf0f02) (ReplayFast.packedGroup 6 0xf3c78c86319e022fe21e7c29d26e60a5a1b7c5bf0c5a3c8c03781211e220da478f81ef06be3c7409181251a4a348c1b786f3011e030c3188f2d1e4e139c40d877b079e0f841f18f1b1e2609641308dc31e2a39e402092a6879f07bc061803317da0f3c78c83910cca4352318c1ef011e030c79384f50f8e39e423f87270ee518b60908f1106d23c7c0f7835f1e3a048c0928d251a460dbc3798167011e030c01a862d1df251bc2398f2d1e4a138c27f8f271e52168c3b18fa10b061d3c51d8acd10364e943bd8cd9070a0f4a315c62d0c6a1bca2dfcfa11e4d0cc625183911db1058e6c4815d1e521764789817101a351e41318e7881870cbc0688f2d02c63c8c19885bf019a030c0868d251a4618ac78d82d705b63c6478f866506d20dac1ac86f31e1e3c740948f110c6239e41238f1328f22122318c17502ba44943c38a2d010518ae12c82611e2a39e41c48f2681a3058c79185bf01a2030c17482dd1e3e3c6c3158f2507f60da41ac8f0f1e3a098473c8f2b02ea186c69b462b86620b8c78c866905ba3c6c1748f1f0b7e030c6928d23065e0da41b583590de63c3c78e81291e2209641308f151cf201040ba8cba82c70cc42df8d251a46058c792862b1e5a0ba43188f1e8c5700d43198663065e18aa318c1631e4a13e419882e31e3219a42df8d251a460cbc1b5938904a6403a0b1c5bf019a030c086832f0c623c7c1b4835902c63c3c78e88d11e5a0b8c16e8f191e364abc78a82611cf205d467dc041162b33ec0ae48d19e1e00d43198ef90a5205840954631865e0cc42df80351a4a348c17482e11e5a3c6431986650c574e2477c4163872216fc066810d06d20d6478781631cf2091c789947902ba1eac8de862b0a0213fc7968f2905c6350c78c83a71e2118ae2df82d5006a009c01680e71fc6021c796863308d9058e79380cd0b7e0da4787810d06b23c740ba815d224a1e1c03c93f3092a0b5401a8027005a18ac79685010c66039c77c8eb302c6042a315c331003e00cc34482e3128a3c64147905d047e3dca198c5bf05aa0434013802d06623cb417482e305ba3c7c78c8f1b1e0a24dc1d3839105623c4478a831104c23cac0738e7900823c9c2448d8b1bfe3c8c3c084ff09f2125c7948d431e490f4631581648663043419885010a0613f47938f231e523c9474683d11e1e15346c4862ba24e512a1e8c5bf1a4a348c090812506de0da478f942d07a10cc616a8027005a00cc0738331053a3c6416b8b14866300b416a802701ce16fc01a801f1a4a348c19888d10c561ae418b83d91bf23c6a315c62b0c61234601a802d004e007c19883910b7e0b540868033024a14b409485291e1e4b0c7888f251d16185c3198f231f1e23446b88f289f1f4dcc49b83b29d171ae41ec9375165916fe16a8027005a00cc78b82d905be3c6c78c85bf1d16163414b4e8b9e2e0b7c78c82e51e3e3a2c1d38035005a009c00f83310b7e0b9c79680331a4a348c33290671e5241a42948f8f0ad204aa834c7591dee14b42ea50679e2e0b7c78c82e71e5a199c792865105ca3c7c74583a71e220e442df8f2701a2033408685831a861f1424d8893094612842de83fb25363cbe2a591b91e453a2e78b82d91e3600b416a85bf0a0e39e41728f1f004e29047898f2705be3c641738f2d01a2030c01a80331a4a348c14e8665238e0cbc9c487591e5e1aac79481251df23c3ca188f228b7f3c5c1728f1f05aa16fc1ef82e71e5a13f479285011e460fec2818f291e4e0b7c78c82e51e3e03440868391074e3c446a187bf23ea3a3474545bf85ce3cb427e8f250a063ca416f8f1905ca3c7c06880cd05aa043401987450d620a741c883a71e22160c6a187c5112616fa797c7550cca1bca40cc4fd0cc64ae2404c1eb1e5d1fae30e82e703521fc4434880887133cac012838907990f461708f18871314046c58f22870f1e1c40c8781104e07cc0b883e30fd60e241e88386a0bb3e84827cfb700f940b627582e923f1406e28082f1123a141a80bc2d9048e3c4c07c850103ce01b424790170c2e11b492c927b07ea0ff47928f291e424adc94d8837121e3caa80bc2d901f2079c10581a90fd21fb48c48839111e405c79484e926ae2fe40498f191e4a199c42691330a9616042de50178a021564a5e8ecd08d63c9479083f5289e3caa802cf2b1b163c52308c61108ad3f8e16a82dd0a0e3c6a7dbc4891e553ec601180889f5b1e2c7d4c86911c93e9e43485089f4303dc07d8fa09f4b11dc6fb486785ce219a7d1d2c705393e6e2448f9a9f433c4c1238e789093091c78983eb01f2045c4244f9d891203dc7cdc4e9254d3dce0208f149ecf16b42a44f618a9a116a7abc0911e313d2612f8f1c8d1f01dc01280e7250a0be41778f191e2e3c6c048820f1a7603d49bb868f09123c9a404c4e31e4e12244044f3f81ee4a9a77cc50108e53b0e240861f1d8537f60f98ed49bd304247044d8b89ce01042448d799bfe20a63c58869101303dc28747e189ca0fe424f47c784c2291478d47278c363caa325c47d1bc10f460dd87c7244247dc3b283d0848f3cac12387271e4609743258f148e4f091c39382611e351c9e0828f2b004a091c39387e105fe1b0a3f0c2fb29d91c9e787824710523c7c13182611e3a202478d42479e56041478b8d791086176479482471e46123c77c91292552))) (q (ReplayFast.packedGroup 6 0x188c3ef44278ace11cc235861708ea39c21e7cf4f0d223caa1b7c18d01ca03640908f11004e00b406781f103ca07bc7948f131e3e37041238a4105f23cb473c8f1b1e2e0a047918ac51e4d0a063478f2a831b04847888035004e00b41b78f170502039c074818d1e5a109c79285691e4615ac7898de91e360f3c0f88f290ace11ac23a858f1e550f3e01680270502039c2b58f13253206347968de91e3613ac07483cf1e3e0dbc78b81211e22023c2e188c48ad706347968f010ad5170e2b48f23084e3c9430b856128dd15ae0908f1103ca0dbc78b818d1e5a1a5c1b78f1702423c4404780c3005a009c14080e701d21f7a2b4c18d1e5a00b4013828101ce03a41b78f1702423c4404780c30c4613d42b48f1303ca1f7a213c18d1e5a00b4013828101ce03a41b78f1702423c4406184f1084e3c8c31185691e2607942b5456981d2091c94c84a19b86283473c4427884e1d140c68f2d09e200b4013828101ce03a41e78f1f06de3c5c03681211e22049409180c3006a349469184a108e611ac30b871108ea1bcc2f88f2b0f421a540f288bf1e2648b46f481a9100e3c6a250c4270e8a063479684f1005a009c14080e701d20dbc78b806d02423c4404781230186152c2b18f2903e2160c069888f0b85109e0b384271e46063479684f1092a00b4013828101ce03a41b78f1702423c4409280c3006a11cc30b85691dbe3ca2213c18d1e5a0dbc78b86230c69063601680270502039c07483cf1e3e0dbc78b806d02423c4404781250246030c01a8d251a46128432887271e4a1dcc44889b30de6199478c8167041e089c3f4922d241234bc8fc8289031a109a448c3cf06da3c7a3b9cd231a4a048c09283cf1e3e12843938f250c2e43f431a8f228e4f198c1b686f28943128401680270502039c07483cf1e3e0dbc78b81250246030c01a8d251a464f5c30b90fd1e463cac31a8f25096e12fc79384e708fa142c69682488c6b00b4013828101ce03a41b78f1702423c4406184ed0ad6079478982472532370c3bb8e788ad7023c3ef4569811e07c43ef44a1805a009c14080e701d20f3c78f836f1e2e01b40908f11011e049409180c3021a00d40198d251a461d143aa87590de63ca40f883d51e4a13bc2c180d310361e8c3e0888f2312126c6a185c30722152c213829d1da5109e32885f109463be41fd8f2287ab198c51d428186de3c5c2df83d51e32138c0908f1105023c8c27f8f2903e2360a140cf2706de3c5c2df83d51e32138c03681211e22023c06182811e5a140c79481f1245d0a0610784e302423c44061801f0502188c3f88bf924b607c42138f2907f613ec79243d589c60dbc78b81211e22030c1ea81f103ca3ca4789850309fe091c7968f231e4e39e43118dc30eed0f56271836f1e2e01b40908f11011e030c00f80d3103647e43d187c1231247d424d83311e5a0f5427c8f231e4e188c575842789c6036c22c88c3084d0f560908f11011e030c271836f1e2e01b406987c10f46126c1988f2d23f247d406d810d003e00cc79283d5053a0e446a18f2909fe3c8c793862307f647fc22c8427963e39e21eacf251e5a138c04780c300da1e8c24d881b112219444a283d50b063ca427f8e531e450f562718035003e128c25083fb07f212fc7918f210916111a198c4e3021a00cc280850309fa3c8c7948f250b06350c1fd8330879f0dbc78b806d02423c4404781230186043401983c303de18d42df87730f820f3c27185010a0613f43d18f231e523c9424d85831a860fec1c9872709450f3e3b987c10c6a16fc0908f1103de0f0c1b78f17011e049409180c30066349469183d50c2e43f479184631e320f3c21386510cce3ca479284f30b062fba231c1ef0186043401a820f07262fe4781819709da1fa42c08f2524124b0c3288288884f0f3c33286670de63ce42b443d58ee61f0431a85bf02423c440f783c306de3c5c0928123021a00d401989b30ad60f547928a2d079e447478c858108c50f5601a86350ad6212479185bf02423c4404780c303de0dbc78b806d024604944d987a309361dcc41583c300660fec21383cf0d723c643a283d4884f01b46928d230ca2128c2c085690de6199421345698ea615a42ea456b8c6a16fc0908f11011e030c0f7836f1e2e01b401a8123024a26cc3d1849b0ee61f041e1810d006634946918f29159a3c942c18d4307263c641e786650ca21bcc25183fb1e4615ac77c4acd9e2228b451dd2c3096e16a42ce4a2d80da19443338427884e3c624d9cd251a4628b479484f309de3c8c79288199df220644d94a2d909223465098f229093159c77c47738c6a16fc0908f1103de0dbc78b806d011e049409180c31a4a348c06987731e523c9c27384e51e463c942b390fd28dd1dce2748f268c6b16fc31a47278ca20f3c78c46359e5a048478881ef06de3c5c036808f01861c9c3b991f923ea18d42a585611e46188ca33845c8c6b0484788808f018607bc1b78f1700da1dcc40d889110923ca431a86978c3a3caa31ac74f01861a5c328863490931dcc01a8e431e460dbc78b862302423c4404780c303de1f7a3b9c123024213dc27a84f11e523c8c792856328dd1c9e38c87268c6b048478881ef07860dbc78b8123018600cc31a47278c2e3cb40908f1103de0f0c1b78f17024a048c06180331a4a348c37985f10c6b) (q (ReplayFast.packedGroup 6 0x3cb431a8e7902e20f320b1c18d1e1e163c0ad85bf018a3c8c03580c3021a13dc069912502c5163e79385bf031a3c3c061810d0b1e39e41238f1303ce18d479684f723a918d606287c71e45163e0c68f0f1e4e15a479485bf018604342c791d50c5b079c1e645c38ad23b122c7c0c51e4611fc2b48f2906623c4401a809300063c9403e84fb0b2e12d43c584bf1f4d15a62b48f170b1e063478781f5018a3c8c2a683311e2204a409380c3021a349469185bf244e02440498f191e4a0e9c782866906d61bca2c7c5bf1e3e163c0628f23021a06347878d8923b615a478b81f50a9a0cc4788812700d6030c9138ed51e320bcc27b8f2d06ea48e438a874f1455163e0628f23021a06347878d890f66496c2b48f1703ea1534061825f0b1e3c6c22b8f4f0022489a2c7c2631e56120473c45698b7e15a227bc3311e2200d4019809101263c6427b8f248ad7199c86a4569831a3c3c0fa80c51e46153406185299cfe128a27bc4fd0cce0a740cf92c28947475ca34845c866303147918a13011e163c78b818d1e1e07b42518f1b1e9e0cc430b80c30fbd128e2b48f2d031a3c3c0f6808f018a3c8c061810d004e00b417885bf0946039c28381091cf23c4c793817109ce4752251c5691e5a063478781ed011e0314791806b0186138c27e85030f463c947948f2724b60fec2a68e8d08ad0cc60628f2314263c6c1988f1f1e9e15a4796818d1e1e07b404780c51e46030c0868027005a489c2a68f291b821ebc9b243318b863d3c2b48f2d0b1e3c5c0c68f0f03da023c0628f2300d6030c013802d006615ac92a881b11a614a427b91bd1a5e1dec2a5854d1e320e447948331053a039c32886671e4a0fec251858113fa1d142ec83d307ca3c4a2e1cf4f0ad23cb40628f2305fa0bdc78f8f19142614a22b4c5bf018a3c8c27a818d1e1e07b4061808f0b1e15a478b458f8b7e023c0c68f0f03da030c035856b01a644940628f23021a058a2b5c0c511a1158e3ac89fc89ef0314791818d1e1e023c0f6810d0186489c2a68f2900d613da294c0c51e460634787808f03da043406192270a9a3ca4035839309ef45e41e6c5d91e250dbe79384e91e510a260218fa1128e142c79284bf269d05961d38f18818b0634787806b0186043401a80c509c613fc27c8f291e4a3c9c0fa80931f421e8c91388690a96059423784750916247c7904165818a13fc794818d1e1e138c0fa8f271f42030c27c8f25012601ac3d1886901b6007c23080891cf23cac244850e818b3c9c01a80c508d63aa47d08035018a11b430b846b0a52152c0c68f0f018604346928d2303ea13a4913808f08ce3c4478b81270c5503160b291250f0e123c73c80c51e2e0dbc78d848b05123c821b7c02d079903162478e7902ca44943c387b1231211d4061847309ee3c6c062836e89ef11d4061842700fd11cea208427800e090a0b2c475031a3c3c01a8d251a46158c78f81650182033c0fa81e703da3ca47898f11048e049c0948e79084e3c5c2ac847309ee43f494c828185023cb227bc0c3006a11cc30b82491c621fc2213c2f9084d05962b18f1f08ea063478780c3021a00d4013802d02ca05742a5848f08e639e430b81711e263c9c5208fa11d9e13da2b1c475031a3c3c061810d006a07cc9a5815d0a9611cc30b848f1cf205c47898f271d9e3e841b784f788c63c5c31986c288c729d43ef436f831a3c3c03580c3021a00d423182ed05de0bac78b8f1f1e3207cc048836f0b7e47e2231c18d1e1e030c0868027005a039c28380e902123c9c73c8f1302e2079c0ae91d5224a000c3c3904e884f00b401380e7031a3c3c01a8d251a4607d40f381ed1e523c4c78891a5024e18ac2ac8472879f0424789817123290dbe8ed922d02ca35d4781430389fe13e479485831e490a268c08f2a831b030c08680351a4a348c0908123024a3c44047818d06de0c0c79682f105fa0bdc17d8f1b1e3e3c6478b8f4f072601b421382891e46212479488191e4a350c27791b2851306341818f2d05f63c5c14482f71e32083c0618e7f03510a260c683031e5a0bec78b806d02423c4417e8f1f05ee3c641c9820f05e23c6c7a7836f01ca023c061810d006a1fa49169209237a47e4144819709da19441e74427831a0c0c79682fb1e2e0bdc78c820f05e23c6c7a782fd1e3e03940908f11024a048c0618d251a46185c87e8f2308c61b5c0d44303831a0c0c78d82eb05da3c6478b84270fd213dc30b8f0289ef109c3f4818d06063c6c1768f1705d63c6410789ff031a0c0c78d82ed1e2e048478882ef1e3e0bac78c839302460ecc34480e5006a11cc2b191dd1e523cac3a7861d17f9109e0908f11031a0c0c78d82ef1e3e0bac78c839305da3c5c107836f01ca030c0868035241246f414481970ca2194c1e7c58125863c92181c3031e460f3c3168f1686070f3c78b83031cf201a40908f11031a0be478f82f31e323d3c1b780d9011e030c08684f5103639048e981ab084e0f941038f12884f3d3c912430382423c440c683cf1e2e0be478f82f31e320e4c78f82471e260f947a7830304ba3c521e7c36f031a0484788808f01860f3c79484f70d2e3d3c5fc8f1905ea244c78f43cf9e0201b47a7836f02423c4404780c31036474c1e78f1f084e39e412388dd1e25109e1b781211e22023c061818d01ca00d42138f230ad3) (ReplayFast.packedGroup 6 0xb3417d8f2d1e4e03144458f22818b09a416680d11e4e0bcc78c8f4f03fa39e47958489060a094478a9259018909a616682fb1e5a034479384eb05e63c6404882f91e3e0b5406e80751e9e07f473c8475060a3c541088a451e463cac1348f2904ae0c42134c1fd1cf201a406181f71f36225401d885f04d10c16020807f0f12474c18240c5842203440fe8e79059a0bcc78c82fb1e5a0b5407280dd00ea030c7928653018a4604790806300720ff42018f230ce6120430d825119090b36793807501a23d3c17f81fd1cf201a479580250912039c27183871e4622ac796850309fa3ca4792833101260b34787835f06d23c74a148f1e859b15341e8944b000a496c3c5825481a3034478d425588fe37fa068cf2b03fa39e40688617059a0344012861d0c3e3cb479182f120b5034606881fd1cf201dc791848104aa01d478b80730b7e3c3c1078f1504ca3c740ba891a84ab07f473c80d100ee3c8c24080751e2e01cc2df8ebd0e320ddc1328f15041f537c02088e881a30c24796802503fa39e418582551e2e18fc173820f18fa039c78c85bf05de02447818f1f0fda48b4415888f07a6034478781f31e02118a1e9c1fd1cf2121c7908ecd1e0236ac7944255861600946f582551e4609641e98f1484ab138c061846507d600ec12a912087d707f473c8f2709123e84518430b83fa39e418582cd9e2e096478a83d31e460b3479343d383fa39e46c58f2686170c2479681fd1cf20b9c1078c7d1e3216fc78191bf0f020f4c79184f506150f4e0fe8e791e9a07f473c807f00863c841fe848b08d9083e17381fd1cf2138c2df830b1e4613fc27c8f271e523c942448a670fd607c40fb820f1e223c7c78c83a7255e082c78a430b89021dda184c02503fa39e41788f2701ce3e84271850109fa3c8c79291ff108e46248d680411e2a096478b81fd1d8639e2134c03907fa10147908f250906247a131c2dd23f107f62df81fc848f05a478741fd83fa3c6c1338f1504c23c5c10581071e56009403882630a0e138c12382e705ca3c9c7968f1f20360f4c69d8f231e4a11f41fd937b08b1091e795802503fa3c6c131850709c6098478b82471e2609a4796901b0a063c9c7918f2908fa187c0f5946a84d33cac01281fd1e36098c28384e304c23c5c03682671e2a091c789861d26e248b474b8f2b1e2e18743448093062a3574792426383fa3c6c1308f171e56091c78982d505e20bbc1758f2d1e3e3c6430e81e90c6107f60fe8f26849309240d041fd848e3c4c1348f1704c63c741f583091e1e079ca3c8f4f048e3c4c10187d70fb6476c8e9947711ba0c2c78c8f1f053e086493a81fd1e21117e4fb8de08613091c78982691e2e3cac1b48f1f11ba0f344058f2310d2139c32542699e56030c1348f0f0612061c791430985b2139c23e861f1bc2218c8fa922d1ba909a616c8f4f1e56091c78981e704d23c8c273847d293909a61238f1303ce0b640368f2b1e9e117c24784671036474c18488dd07d63c7c78e869104d23cb480b8f1488cf13942748f25297a3ca222fc0931e4a091c78981e705b2123c42692590a96185c23343d389fa0bc428343cd8186061a1e5c4e708ee35321c4c1eb1e250e1e28086c2866307d40fb8942859b0c447948fa104b23c5402082cd09f23c94795848900fe251c3c08f21239a0ff4245846f0a961584787825f03ea3cda166c91d05990c467668fb70ab23c84a378043128e3c92166c0c91bd509261c89186831b05c40be8eb08193042478980c902fa3d22064cf2b1e4e0424789825f1e3a296412c8f1500d203a4061848901061e049148827031a3c3c1b48f1f07c6032481683891e5906360748f270912096478a80830f0247340848f1304be3c7402082cd17d23c64788838704323c7c188927482c70b647a7861714ce3c9422f8f2a82c317ac309412981263c92068c0c302d2152c2b38f290e9e4aac46a84b9072216048b88f10818b01d4a268f190f12474c3c0884b00d200940738deb05f60be478d8f2d1e3e3d3c27891d1244a0f2c48440c3818a3c8c5098f270b7e04a40688f17018a3c8c0c68f0f0186058478981e70a5105860628f2301a23c5c6e1802d004e058479685691e52376478d82471cf239fc75c41619e4e031479180d11e2e188c2df8129031a3c3c06184a303ce3c4c12384a0825316fc0c68f0f0ad23ca431680c51e46152c0688f170252058479684f71cfe030c06887df1e2d058609480d11e2e031479180c30c461f7c0628f2301a23c5c31186890ad23ca41988f11006a009c016809101260c5478c8f2509f6165c96180e713fa19a4320412981a23c5c2b48f2906623c440628f23006a0394094809101263c6479282f70b2e4b0c79685d50cd2188c32083148253034478b818d1e1e01ac06191f9245a04a479682f71da504a60628f230186188c12440d18ad23ca409482f31e320bec796809101860bb478d8f4f031a3c3c03582f91e3e07cc3d1849b02c2206c3bd91f923b6039408685c31e260f940b191d9118e03420b1c1f30a9617543a283d282c30cc478880c51e4616042cb883f1e4904a62b48f2906623c44094818d1e1e030c0868027005a16fc0b183cd1e5a13dc28180e7244e07cc78f875902c227f40cf83de879b3c9c31a8e79018a3c8c44582592009058e79385691e520634787858f02c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c06b81fd1cf2030c06881711e264a640078781060a3c8400387f1245a462492d81630122024c78c94d11e49058e0fe8e790026031478781711e264a641828f2101d201a48fc9357048e3ca47668f2308fe366c12a40078026031478781fd1cf203440b88f132532003c3c083051e42018c12181fd1cf20c14790801301ae03540618209000e00e412a83fd1e45003e01d81fd1cf2031478780d102e23c4c00980e900d2030c6928d23237e003c44a81ed0486089c78882091e324ac493a82b9038a0af43a1400f801e090a068c0d11e3600ec0628f0f002603640fe8e7902c605f40f681f503ce3c447948f13253206343c0878b237e21a40d48f23158a3cb43ac83df044e05920d4c013018a3c3c0f38f13253207d479481ed1e22036c06b80d503fa39e40618d251a46469410181a905123c820d4c06307fa00e410482170352159430b8d7c8407004c0628f0f03ce3c4c94c81f51e5207f473c84851d9a3c820c6c013018a3c3c0f38f13253207d479480e903fa39e4a1280831e42370c7668f2282fb034478d80c51e1e004c07480db03fa39e4034889523f247249278781245a001c2a58083035211d4229861708e23c8a0b1c0c51e1e004c07481fd1cf2031c8ca40d1818a3c3c00980e903fa39e40848f1303ce4652064cf2701d2036c0fe8e7900d222548e48781000a010c04191d91e4211fc797403b818a3c3c78f81f3002603a406b81fd1cf2030c01d8f1701920244049800d1e323c9410c80d11e42515c78a816325323c4c0b88cfa82c7004c0068003018a3c3c06d81fd00ca042c0b18781239a4d2c2a591b91e463624762416383fa39e400980e91f6e01fa068c0c9001a000c0628f0f03e6004c07481fd1cf2034478d81091e4e3c4c2428171259601f2068c0c9011e3c4400680c51e1e07cc00981fd1cf2030c06892991e2605c41f2815d22061ec40d5877b049103460fe8e79090a0344094c78b10d23782068c1fd060a39e2064c0c51e1e07cc00980e903fa39e403488950f023c9c06483051e4103260628f0f03e607f473c801301d2035c06a80c31a4a348c0328f1b23be3c741ab836101923c540208fb7254d03261088ec080cb0324009403b818a3c3c78f81f3002603a40fe8e79277a03147878f1f03e6004c07480db03fa39e40b88f132532042478d803b05e63c848dc8f2308fe0944001800f1c96510201dc1fd1cf2004c0628f0f02e23c4c1208f1f03e603a406c80d701aa030c6928d230a961c6c469897d06f63c4430b86f1065606848b885ab01a2156476e932d080a11d424593010076019411992a7291e3d5a068c1fd1cf2004c94c80c501d23c8c91d847f04a2165c09440c983fa39e412980c8818b03140688f16818b0c0c062816323763c9c181854b03fa39e423f84e71cfe116a068c0d103fa39e412c8f150082004c0fe8e7901a2032430b8f270606152c6d280c482c7004c06881091e26058c78b87d301d207f473c836906be063452c8f1f1e3a0f8c10141638f02004c06881091e263c9c181854b01d207f473c85610aba3c8c794847f09ce07ac041826902fa0b9478e835b1e3d034618180c505021e0478d81631e2e0b64181854b1cfe15740688f2885033c6c0b18f170606152c50182d903fa39e400984f304d207ac78992991b86095423980091cee1fc2134c01301d214a20b1cf1b0606152c00980e901aa07f473c806901861c6c1b483671e3e0b6c1e68f2302c61e0475f925f031a3ca478984f306624a646e18dc9000609520b1c3cd1e4607f473c8f1b01860da478f82db0606152c00980e900d246ec795848124be3ca427983311d91034627991bb002603a40fe8e7900d2116c22e847f00224a641c488948027030c1348f230026058c27f8f2903ea3c3c068816882c709a479181fd1cf2004c1668f0f03e63c7c0b181ed1e22025c03b81f51e5237041404303818605a2068c01304d23c8c0688f0f03ea3aa2068c269018b158479140139e4e058c06880c51e2e0b640fe8e791e9e004c79082f38086121418292a70f02003c8df824280270c2c78c80991e4e058c1348f2300ee03440628f1705b207f473c8f4f00d20ff400991f901263c9427c928501ce3c7c17b8f2d05e6185c1bc8a7508ea2132179c0c51e2e1a5c18a401386163c6404c8f2704d23c8c03b80d10612004c236928501ce11ac78f82f706f1004e184922d04d23c8c27c8f250126004c237861705e5004e0fe8e7900d203447a78163018a3c5c16c82691e4613e4792809324aa46f41858f190a960dbc78f83870e8a471c1c883a704863c440098303032d0e1e06880c51e2e0b647a781fd1cf201a40b182691e4613e479280930f4620bc2808f2d23c60a7c072830b1e32349469186930ca215542af94b886df03440628f1705b23d3c0fe8e7900d2058c1348f2309f23c9404987a3112613fc79485011e5a1d3c2e0430b82c603440628f171e9e360a184c1fd1cf23c9c91483051e4209a42458f22860b010c2428dfe85f3079c78942f382c603440628f1705b23d3c3ef416386de09a47918ecd0ab23c8479381fd1cf2033c1348f2301a2031478b84e5090a3c940b1946e859b09a41e68f22848f030c2a5815b048d09a679380d1018a3c5c16c81fd1cf23d3c23f84e71cfe1dda128c06923f24a9c9168426818b034417f81fd1cf2) (q (ReplayFast.packedGroup 6 0x10640e248278a4a1d0439d85d3063e3abc413859b09fa44bc20693470cc6068491d80331cca18a4a8285fa8c5718ac1bb482f9ffe1522170c2e505c24192415d3470b35209e2928eaf02f240e2410d32d103f15748978a5690371a6c18f481987020e0c55346eb8dca1b7437586f11f45202e0d085a08a9f14642dd854e81db0794076451d8be214721c9c1e5072516262798f6081eb11f42c4408381ea020a403c4eb28a90d4e2fe83528fe313b49d647ed89123982320c6d90c811fae2738fa483531a1c0d447e98b664c9a3f2c67f0fc91f7e2f894b48fb703aca4147c7807a526a38bc71728c51f160d694488f6319d4a2146958e3a1a523d0c5a711e51e760df82f88cef19dc70c47938e26396a3c7c67529491dee046947c8eef44dc82147738b6228423a7c3b919311c9e19793a88e2319d49bc46d78e6a4832369c32516c91aee2d28ad28d6b007c68e46ab8df64f2a34fc72d26691a5e47f935e8d2b1bfc6614693865a2e8a348c84d09b9135608084d48d1f017c8b040ed81da52da33dc1ed2925080e03980990426046402f803905ea2a648f983a3040605a2339c2f70cce47ca334c6e31d69199633e86a308c23d92325d3a7216d190637086ef0dce0b9a31ac1470282282a319c5af0f3915962f086430ac918c634094be8c5b1a0c21d8f4727421bb42f794a70cb240da2b2c5652271188e28c91648c2716bca7e45c38a2e45742c3812d229d16fe426878e8b571a1c49c458fa74a2e2a2b4c6f924cd159e2d785dc8acb4b74438455f8bc21914312453b8836145409a931a836f04e40db43438c064bdc1a14529986604e4581451d8d5645fc339867b0c75144e38a93dc89ef12b48e2852d029e018402c8b728973018499244a380c2151c89b815286870c6c1a144a1877206745b5449ba076400c0b88ec688e7126499b865488cf19e44cb41618cee0582232c4e70a15118e024841f28ea028a213c2231132203c5d6860287d7088c44c880f29ba180a1e8c0d10dda49220c0c06b00d20602062c0c50c710f3e3f38db68333207c13d40cf85fa1d642d883cf0a060f7c1dc819d0332078c2ea80cf003615bca1c8152879b1d64281828127ad033e17e87590b620f3c1ef819d0a060ee40f183a703320f349eb82810cea033c37d86d902a64a34a0594710ce240ac4cd84b4879b0f343ac850305fa16c41e783df033a175438d83b903c60664397832b012e0f4439b842707d61bca213ca0b00a61aec08543eb8eb216c417e83cf07be067428185530ba90f8e273916a87a7079c0ff43d185fa1d642d883cf07be1cbc1dc83cd03c6066464186fb0df251c418b810a879f4ebc0ef43cd8eb20bf42818dc1250a025c709439382ee51421c4c133026e2bda1c3c1a5068a04cc09b8aee86f3178438486d286df0c6c28943698e22173c35a875a86cf10cca5443638c86465a1b0cef309863bc21afcf3120110d5e7da846a80430084019814e866303641034315820202ea188c4ef251d0c2e12a84e727310c268d3944a8607195c410839685f7055c96942f98236068a179c059016d0b9e7da846e85bf21ec8b242d990da1c8a14dc037052a0a6c17b8906859b17e406842bda6ba180a15cc2270e450a8633f90e685271a6c3ae42898a3a148496c42818e56386a134d41116c6255c98e8cb484c71a7c6f9424788361802113c247044e1c0c6008769186909461df81dc844f089c1234249a15a42441c99030848f1c7480942278d42089a118c3bb04623922121c4e109ba0ffc9614233a7820eaa113c70104331da46214211813601d417d8a008027004c7ba8f5b05423dba105c6f72489080e2fb8fba83fb19d44a294870cd5071609c938b0a7506a639685a9031b1bec9fd417d830a47da0b2c67b051e19c20b1c0390bf20a4c068c4ad1c59033e1dc872f0df243b2064c6872145031637786e106e5030e27481f71129019607c82628077014c722400989d203c4261858303261f143e0849b0f26127400480a28027004c84582a520a9004e15382a320a1003e07d8e3c801b01749f7400780763c5c0628f0f03fa39e40078f1302e2001c00980e90186019478d82d705b6003478c8f1f1e463cac10c84810106031c3c08d131e21019601d80651e2d031e1d392b124ea45c42d580ac8077003c003801301b2030c17382e505be3cb478f8f1900763c441d392b122e216ac05682990d360f7a01dc0c51e1e004c79381fd1cf2003c789817101d22fa489287871f6e020a007c0070026042478d82db1e3e0b6478b80cd018a3c3c0fe8e79001a3c8c00787811e7a1534762400f80264a640fe8e7902123c6c0068f2308fe001c16c8f17018a3c3c07480831cfa05d476d400d800e0b6c78f82dd1e5a0b6478b80cd018a3c3c00980e901b603540fe8e7901863494691863306b20d8c1b58f1d201e05d42a58ebf1e7a1e02003c007019e0314787801301d207f473c800d1e2e0f3c0038f27002607f4767810a801b3c9c5098f2303fa39e427484eb1e523cb43198310800f001c78b803b018a3c3c0fe8e79001a05d4751400d818a3c3c00682f9001a031478781f51d89003600680c51e1e0324009400d818a3c3c00980e903fa39e40638003001a2c52003c0071e2a082c72580071e2a07f473c8041018a3c3c00980e900f601fc0b88f131f6e4a62003c0c51e1e) (ReplayFast.packedGroup 6 0x1e944d5867d04f50aa6014819505521aec2b6943d120515b60148929270d0aa603b8075128509ee15782a9013e09e449694452792272c82b898a832b06541e18073005201d41b8419584f6259c0ca9501129109ee014807300ea0dc435d93870eaa1c3a0cac689032a1c3c35d4195922a1a6c4c589cb063609fc2f3830281c3275c4e289d1134600a48cd80e100ea01cc038837706e219a4a1b83190dba0cac1ef81950eb609ec4e587b11f7a521213dc5e70b9a16e44da93810b9214644dc419580ea01cc01489d106ee0cac4c580e106e20f7c9c3896707860c6433486bb13ae271438089a30c8e01dc344869b0eb2272c2b685e7136a114c3128195114a146440e89b904f606147c349d78d764e5438749d18d7624a638a870f8eca275a35dc9d10e1e00a43db89d080530df49a0892913ae4e544e28b25136a00a43848af10af2274448189af0e4623643d38b13261a24b2014c92913ae4e544e28b25136a0df49a080e100ee01c4013802915e2124c4e88643137e1e947ef8b57149e2c544d586ed0bbe1bbc2f593470d120c4c43889cb12920a5c45b86570caa09fc24c898b13721aec2e4859a964b0df42ba9340962b104421a8b14963f10d433b4b15a27226ba589c37d268201dc0388579120626bc28a8b1312ce04dc24984110a6d2c4e2d8919b0df60ef415093051356418c4df492986fa24a4578c57d26812bbe1da82a092531d944e843a98de60ea4a4740f581ea3c2449490d88dd70bd437540f59d3a03d477f48cb8636203c0d288cb0442177c8254aeb87b20a4a574c4c311812b4e39b86bc8f332c643cc9222959b13e4a59884c91fb1d9463c4611898e012423b83f70796535c210401191fa00443084ac5811a024c7a145938b2613ec9ef4a7f93260f7a53ac4f508b529ae1db83aa826312640984a6989ca130c2848dcd0149299e048808d01263da252cd0e10a9129167dd8caa9477210441c8422945b14646144a2b8e5a1bcc509c52d0a5600e21afcf3106be3ccc263901094231d742ea4a0d89d6143a501c8191403313c568837f176927fe4ff81e503da3ff24ffd0151ff127de03f87c7007e001a119c2330765272631d918506e526ce27e922a9337026477d4997811e335a4cac0411dc10e961d2817892fb190c585494780561e824a1d0c7217641e240cc81929e22a3249cc75d1bb21d7a48ed1270cf5246e01f80f302ee01ea489c09105ae47e2484c5af120f1b1426e81030f0923fe1c59276848f106c4f4824691e713ec8b9803525891e1626e878509ad23a628c818b08e5235646885e12319234e06d820691a319142f09082918f1c542e4875e918b0f7435b48c383161db4406881524421f3c13d83e922cd22fe8a3876c91572e14570818b16ed090e3a0873f04852246a00876c8bf34c0401c85f91495223e00e949490f70c4c52748318ece1da453147b987be0bbc820474d8ba227245898133174d18ae53f889106fe2a6a1c3c27927d106de06e9301036d0b2689b892a836f1c6c8e1899483331d343b3874d0ade15d42bb862b07760edc43d888f115604e43b488bf0e2617343ad875f078606dc5658a9b22ba062c0cc41b782721da4315854b076e0dfc0fd81b718f62fc40e2876d0832203440a880f199e48843e788311b5206f41f98279013a0bfc97a41b783f60dfc34481390ed20efc1db829f109245744388875116e20cc3dc87d1102e0fcc0c1817f036e06f41c382ff26b2027411087ab05921a6c908827917fe43ac46048bf95b6300ca0f8cd8915722ac3b48ac291570dfc0fd81330ed22f9c8ad8ca6911f223c592489194fe2dea447c88f0ed22dea447c769175e507c549487b8e9a15dc1df83bb10f61da4574487b877615dc1df88470e9a15bc31583b710f61da4588487b90f6222e3b48b1690f721ec3b48af090f721243b4886c90934e2c8ae474d8ade15dc31583bf07760edc14f874d10922be44238af715da2b849748a6a909315bc2bb8849206a2e145c08b7715021c4c2e6875b0a2e062c0178fe510d607e434d91530ace163c2c5849916fd21262b7857710f621246148f0b15422f1c38985cd0ebe0e0c099818b078627ea424c5750aee04e44248c0b17922a9480982270706173499c876d1886205c32393fe909304e42b785750aee145c8ae886b10ea21cc8a99221102e23844458bd317862a5c2e683832672453439186471091222e18d818b0eda0e642c38505078616e4967487b8ade15dc6238c3110da3174883915d0e2617343af818b10d60f0c768474d877e0eec14f874510f63c2c81a90130eca04e428b910722ba062c43591532442161c3a6827a90f71d14864462b877e0eec1db829f0aee209c43d90c90aea18ac2b78f0d030a17144138f0b206a04e44458bd3182a07143b68415102a30943e7856703f206da445c827206a3c2c89787410eca441c60981c50e36104420c932d1d32313a315c37d1e1a44bc2e285250e821c6c91d85750c5521ee1df83b71e1a44bc2e285250e8215d443d837d0e3648ec315d32d02f218aa43dc769076e15bc7868185077e209c2bb83bb10da40d4864876718062b6c3b681fb228d21b643694c7026a04cc5d2486d958629cc09c8a928c571cec39a862a909705e48a481a090932f34616940f15f9211e534884715d20e14570484794d20e0c1bf8b00907f))) (q (ReplayFast.packedGroup 6 0x4d12505c01b1415098e00d8262801b006c0064bdb80363b025ecc01b28ad2f5600d8d16975b006c9dc49578036255a5d3c01b29952e8e00d8ca09717006ca664b7b8036368a5b9c01b1bb109a600d82688e9f006c3a74b6580364fba592c01b19892c5600d8f949627006c9a1432980360ca2579c01b26012bc600d8ccc95df006c9834ae7803631f2531c01b1a79296e00d92849483006c520458d80361632529c01b239d294600d92368ee7006c3b94a2b80363702512c01b2231039e00d80e68073006c01c4a17803643824eec69b051e277203bc7a5013a06f40fc81fb0f3601dc55a40c9a74a03224f5c6fb15dd0ebe1d78c8893bb1bf43ad49d78cea485a4e8c5b1077223bc14083528193032464b857e93974dfc1bf90ae938b04e409a8a82937f51cc1ba418d8d0e06324dcc5c914a5119e2d5846706a503269d280c8936b0684296884a935f17247c38ae70b3d03264d780c90b92169499c857f10431c4c41049af819217247cf89ab80361c549a149a3966a1da45a6498b8d3625fe38a886692fb445c2cf470d844247a22b2c6cd19b503269d280c888e7205c1bc40c98e1a24f423980c9072a262c486897d12fe15924bec5af12f925fe33f89a30ed22df4608897f1669268e5cb8b4d191225fe111827f203a1044884897f013a12544c091e523cd262e1ca85650e521bec150867f277e24b40c5898b0e2a3974121809d153a2676017813524c5262e3b4941f156d0e5600d92fd0cfe1a6c36083950d36438a064c4730b5e24f439480e1019225f64be8564930b32243b48c1092fb145c4a4892d031604e48ae886b10ea454c3e885872196459a496c92d160d25265cb876916f9032633f80b301920c4c77692d1236124f64a48be0919f017469042d18d0e02cc16848c98036397481247fb85ea1ca410e893d290911ce9d284728dfb385c3fd87b088e711cc602876918c511ce239856598f61da460544738aca24341e3870d0a2e11cc99c85b90dfa304424c8585110a485c45b868125da2cd237ed3390b72145c4c284990ed216144429217116e1a049768b4c88e7145c20d8473182630444be8c0e88e71bf401287691912321c2398c0118ee1c2409843958b9e2de2098c5e30932145c20d813120c6233c4388395205111ce00d85e30a2e1a2435386a9078a11cc2dc818b268a2c1a37ec5170836261424c85e30efe4cc44b385b9112e2274344875b22a622c437e8cc10cb60e5446449858ed232224b3c49924991c366358769180d15965ed8bd517b22f8420d851712ce2f7c24c856517ba4ce42dc91568acb106c2b2864317ae1c4c386496797aa145c34d806710d6454c6008bd70aca2f7499c92970f1d25263b48bc29287126420d851700ce21c443588b722a64a847ee85848e1b126420d877f1ea2493228ec70d0fbe43ec28e493d8dc64f7c2c98e1c925b1da45794163885610f40b14929803649240cf8a53095a19d41d383cf0cde370405588f691770a3c45d816492470ee49c740d18b5212b4068948b0b3d245663589dd1901240e2d285c90dda1b842cd866310cd058e00d84472492067c0b148a586660c940a647e780361f9a433c5c90eb5217600d8a5a9063006c11693070bee28aa3fdc5f728b51ed633a92d08f4b19fc88447558b92305235dc1bf040d1a161d3919c8c33006c0a2936e8adb393c0b4436186c23a0229bc5ad0afd08f611e868527090aa60b8816b19e505be09a824682b71be406bc5ad29f901de3f28567092a01d62dc90de80e7226c3e540718b4a0a02014c5a7247d006e01487690035009e08b80268097139c22b40278b02064a00dc6bb0af21aec039856d004e012c491801b142e04dc1c58984809715f435d40278afa294200dc6bb0afa012c039807700ea01c4013801b1246035c0b8838b02a64e5c74940d7942e1aec0258575144a145438480d703f2056c4358877213e15420adc6bb0aea49a4512404b82de176403986bb0aea15f45128a171246035c2d8837d00ee01d4013801b0716054c4c282a90f6a05fc0c1815b00963f242a68fca80970e2c4c285150e120df4025919b00ee01d403887551fd23fac6ac80f709d2124c7f6841110ce186429b8fef10d621d43bc881706360d144ce8221077243e413847558c3e3fda154c7a726fd05be039807700ea009c00d838b02a63eac3d28fb281af1aec06b82a90afa24f206bc6bb005215f40b787550d7615f4014929f005207ec3aa86bb01ae081c013801b029e15f42b6807700ea04d47d58fb3055229443d2c61f1f711d562bc86ba8e1f1bc42a446bb80e60df40258029274a1da44f546698b8a4cb22b6c07306fa0aa42b693a510b915b615480290ece15f49ca8a62832b030403e4073832a01cc93293d484f707ac0ff416f8ed2248a039c56d24ca00a403b807300e2009c00d827b0cd214c40a9816f0bb215d43b48985144a04dc7cc8fd30a9a3f62334c0290ed215b49328579142d09ee93282a900524e1c38a827a8adb00a49328ced032b00a49328195270e1c5441842a98ed200a213dc76714c506560149265208e00a4932837f0702248a014c02913ae2712070c681031900a60ca80e10d7600a403b807500e250dc1548643122e09cc13a89bf04420bfc189823928764e844b389af082209ec3fd881110de437409b890284f72524070807700e2) (q (ReplayFast.packedGroup 6 0x1da45e64bf58e2a2ecc49b893c979b312c6158c37189a30746208515078b179c1e24b3f8af2021c05e810b0bb2421c3b48c4b18562bec5538c37167e31345e5930d0bce09fc96d8870937f2c6c0428cab0e2a3974567802516f215e4a758a3f078e1ca43218bf5135627442e487691872314c60f8c2d179a26fc6214bf5963602146558acf078e1da45fa4ca1a28a402a606c38507022a3a5fad5010c862aa461c8c5317ea15e46164bf58bc62d0457e930d10e2216445b8abf183e14ec04f841b03f2132c3cd849918852afe1c6867f157e242258dccab010a03243248ca0959f32ac38a8e5d010a009471d8c010ade17341ec8b790ee61b142ba873d019220843248647199630346548b1b159e507c5fa4cbb8e5e274205ed31920a602ec05e849322aa008c77c4cab995632d63b48f0693d71cbc4f54cab8ed2190c042876518ad32863b48c0d9896191c6064a71871a19fc5388908982719fc2d98d3508623d04608d46f1762138255fc689157d303e8a290d098172de41384bf98b4a1d0a5f4c58d0d892f8650784fb16f9087610e866e978700a4a3d8a0e96fb147c2d38b359016046c2d046378d4611a431b4b158cea1a6435e4ad78e320dcc1ba8257267928be37c872d0a3e1bca296c3d701cd14ae295852d096e06842cf498586562612505c32306b605a408c834e937f1c0c09849b58cfe24224a3c14b128d25b6195896d130b26fc7c74905a95a177235ac63f0c7213fca1045298cfe28fc08184a4871f1cf435e4085810a04ec2948769071d14a62ba8085810a1da4505838f8eca26d2042ca0b0e3a1ad481a8769010a0df45059501071e15e43b28c33155e30fc6288b47160614a411190af26190e3e3b48a0b2a02094c38c89050af21d946198aaf187e31444c2835317a502161298a2f15ae4b3438c8025010a2de41c74a9d9e7605a41b84085810a021c57993ba945f1a8c230863e9417094c01286a126722f8c1ee863f09fe455407346b584a61c64191838b0d6a269c1b949b5982a192462849a795ae0f7a4c2c31b1309268e2e380e6930b0e0c7af494999421db24a3c143007124f619583d906f651cc0b483b300664dd2062c71905de0bc4062485d86560ee45db83d928e60dea35ac851046e08c41da86fb06561cbc012871904a60ddc35a885d14163ed4a09492d82320dda486c72727b9242e08d814e917f104409694a690ff145c80f876c905f03243fd91048d5f1d9435747fb8eca0324357c76918291ab635686af01cd1d567c7837a8aa31a6c33a87fb05250326064857b00ed0ebe340869b1c2a23221caca2f03460be441742d98316076e28c894880ef01dc55b80770ed22a720b9c98b0b92251a03bc0c90ade16b449686f9121a0b6465781730b32076c6098b4d17f22e5c63b81fb02660d14409880d102a22748a987cf037a520404f8c6300ee104494e83ae83b71da44d38c09166a2df4381822302660d1440b88e30e46190c0ed417385b232bc49680c902e6304c5cb8be103f604cc48588be82e705cc34082d9195e2434064856f125a1da46048bc316fa1c0c099898511210b66064856f0b5a24b437c872901c205cc1da89eb0ad20a0416c8c13290207ec1ca839b8b92421a1cacc8918c631dc1da8c7b0a3212641ca8185176d0e5643f858a85b316b439480e103561be41da87450ed20b643aa908685b31c541ec9087176e2fa49b041db962a303a0b9c90d02e6032449681ab0df21ca40ed898b0a3e3e1c2e493390e2a26d20edc0c9125a2f844858c1303f615bc63b8b4d03561be43948c7b0a3224f4644894918c61c541508e5d048602740ed85b9267505ce486892d035603242b786f90e521d144d182d9070a1c546048bc3072a1c0c0b9851f0eaa3e1c99c89b482e7304413f87151cba06ac3948c0b031614644a4839b180a21e41508243013a076c2dc855102e64cea0edc1db0acd0b66064856f121a268c3a2876918122f0c3818cab13161d5460893390f42178c13f8c0f092a190c16c865a995703242b7892d121a1da460487031786268c605818b0a3224f4608827f0e2a2524602867f0736236439189858c86485c607439b903a48541e1839a92934cdc976493d81921be438a8394925b32ac49680c90df2243449e872913a124f648680c90df21ca44778715072a32d45f1893d130a32bc4d189490446069440987bd1976304c64483e720ad32ee18d876906c6303a65ac3c3130b24f465789a312920c6c11181a5101a48841cb827f13090e5634d867513160e54149875b0ff71fec37e4cab925a2fbc0644ca183163e5a485c1850316242c63d4c99912e22c48744c8583164392485c51f1f0d20862e988208ec3242c3b0436181ee46b21afc35f06c205d44f8cc8513e2130c2608f7693e342c42638f7a86c30d844f884c1098e3a12642cf7d217e13148594c8185ae419263ed17103c105260a493f2986b088c1b74763850646143b14bf997f22e5a168c3bf05a12ff61398bfd04dd301e139826f00ae2ff6083808885131bb41444bf984462d325f7c14911fd2fb64e292b497d316540d1833318d9296608180ba8037006c52c499b8036266a5efc01b29dd284e00d8a12948b006c52245f9803617e2347c01b0d1d24e600d8938836f006c0db4635803618d2316c01b0c592de600d8b78879f006c1e74bdd8036) (ReplayFast.packedGroup 6 0x222732c2670d89387698580888e1f1c3c2a4822d046e38724fcc9f901111c3e38783509cc308e475d4e5b97ee09fc5b44e579c3a1522729d22309c12f0e5ca826c91472d74a2f8bc28c4b3ed4890900e8957178431288a30c05103e37186e1081d0a6e14d84aa86c301041b04e4f8bee1c42725cc550ece33aa6a0cd41059539167228e4b195938b63b38ce49b934e4c8648767168a027c611466b8cf238b46e4866a9c97105420c8c9a9c8b105c20c8c8e9c7b258413f89a09c6319e48844e1d8dda544450b4e1b8f5e4ff270cc5ad0bb92fe63968bf882eb05d473d4699a9ee2ab210ec46d26ce4964072821c8a7f4fa42f8878f0d3214fa388c6750e2219aa0fecb650e2207f26fcc0350b4e37ce259880a85b32b645398ac915962a6c5688abd05b229ea651c4b316f914ee6648ca319ca32dc29d8b2698d7544452244ab895638b25a6cb4d01e9267604f899c969b151ca114977960e318c6358ab719da2d324aac95512ee3f826f5c2812581378e4ab904a8d3b1a7425a447f88fe3b1a6ecd23d16e9375679f92a701d63df26e6cdcd0c3a187c85e4dcda0e2186c83d447fa0e211fc83a4dc985ee0a52661c0611985112603084489b8700d4011814e85630ac472b48fb81ca284223dd32125e10d7601f803d000d03d647d80f482eb05d41ae848508f64032325c64b1b864a2477449e9826a10644f493329b874e6c23b8ee4869b0d341a7805f221512e603084b9006a053a6e0c5cd135536ae38a85a507361724433897d09fa12dc4d780350341362e28f8d8b07fe168261cc7010e0630e235ac71504a64ce435086b493cf0efc4f343e187c2415a18ac3150f35368e2d986f90b5524663408099012a246260dc18b1f11246648c82ce80cf305c0338c1a9b3336642c694c101cd1dd607b807c84531dd41144d9b96f21b0245dc8bb0de5242633e8908946b13f45bc4a2d946a28b26c9c5291449362e28f925d141d347620d896693cf16dc4f34aa183321d0a4f3c9e71a391b2e19e86cb0e450e267b583891541362633e92fd1213242451f838d24a20c5c27e80e69b0704cc1a2430b87ee0c2a650cca1029d345e60b849918512fb65e3827f16712b8e5bc8a3e81c31ca407049c5938a2fb45714ba384720d9a567c67d21ed2b1637d8ace8e431ca4318418f9e8a063c39093cc8c5b00b45d1443b8c5a10ea062c2ed0189248e397892288cf16dc2334a0d81fa28322a7c7070a9d170627485c087ab1bb41ea420181f608021f1c0f307c522ee3728d168e670edc45d45e581b6179236bc7330dad1fa60478ac48dd70e8c37545218a421fa2101d18b0405277e19189de974f140c77b430b88fe0c2a07cc0f91dad003e0f5800e8b8307ac2e0400983e200221eac40d07a908060f582008c5b063c31645e581be2e9a209c4130bca18026bec765137d35d602c84e09ae31da45bf4d5d8d0215a25f0cb7d096e055c5f04d178de2345c7c34d5999e23536030844a8a4f0c8c38c838b04a60dcc1bb92431a9a282c29389a69a9b1c6412983770d424ce462b863f1d0e13fc8aa933c984f1bc4291852115de0d4253fc6a316f1282e06e8a7e8a4f0ed44288a0b06461c641c5825306ee1bec0b3852715dd28b65168c2685830b049364435806a12da211c1850371006600c883d08450eee21a8ce2847b0eec11e4ba3876e00d400f8ba305170a2c0734d438caa195c24c827f179134f67398b789a774ca48aa4c118cfe15c42d98431182234d25d8d46f176134de1d28157069d18669d88b4686ab0d5411b822d0c310d561de8e6906aa05141944619877a1864194834e87570c941da885123e60eaa696c05f0071349620d8c2499db027c676443b8cfa10ec51f91091686338a415c5a51055348e09c915e90571b844154d21947e1a9c5bc4d1da856072268bc5c9074a1d7a47dc8fb1b26433c7774cfb804a32a2676c135000d336e0a88006999b1d9c63c44698b4a202a216c6a308d218fa042c42d199a0212415c6ed0b9220ac4334cd9877e082a66bc7030e021da461c4ccd8e2a0094665ce5d1951331698580e69987402c0a741e380b6017c0f14c658bd24e0c1fe8c6486b309dc1ac8270983f0c5c527431f983e4d1c18f4cab8f2632a65bc8a4e98af0f743549360987f17342ee4c1f8ba644d25afca130b352d3e11c8e48845f08ec11780388e4317b42f78946885b5404042867d085a494435e86c5004a2d8c134803516be1c8411c8c1f1d763924146874113df140c5a74721810a19f421686c5062e1af40128269006a49445af85751df2315c21992c90af21bdc39089ef27921da43b28c33171e30fc557938d17a527be0a887650ed227bc2e8c5d11865315e8138ce2870b0e141c1838115412d7e18b866501cd2b3e1de8c8293df001c4dfc76916be3e0231bc5ad0a063bf2216c085085a19f47a38637137d1d5608c811b0ea918de2f489ee885b021443d80850e3a07244df87191d3217a41298ca5085a31946e7867d0d8a2d0c58a8e9900c61c6c2f486370dee00945678b252362242260fc61911fd2cfe37b872b0bd643421c2ca87070a2e0212bc7190d4a095c31c4b1b9df21af2567c67d2742378c307453d8a7a1bca4dfc7650ed2315c3238c14810b00940428cab0e2a0f1c72e8acf163654045bc8a3f0d861a245bd8579137e2cfc4d585b90b92)))) (q (q (ReplayFast.packedGroup 6 0x47a40308255064639a442883d7029e0464a3291a306e90f5e0398239071647a403082550286412c45e895684ab01cc567832300e62d3c39a86fb0e2a33c411c838b23d2018412388511cd21cfc12a8445029e00b42488d3d04ed095637d8cf100c2050c2a08be10de63a8c4ab42479cc201ca0e5c04104a901ce293807283770ed438d8b6f07ae0c8c42893f3119a278c4c986fb0da6072c99785cb16f237aa039c57113d60e2c2b889e309720c8c1da885127e623340c2812d0442021412394610e3a432465a8765064226fc978807303750f362d3913f1d260f3474249078cfe241a2b8c5710cfe12e497e86c50d7a0c5c5bd8a71051a4efc27e92808e1b0c5c9ad4619a48606222b8c57109720e2c1239461010a1c7465a87650ed20c844df85790c3248cc6128b47182a420c20b88a112b6200424a8eb1055a2df43864571848e15bc37d838b064612e4289824b0e2a1ca412394610ae208dc12e8a2f0ed2240450b86f30bf6100c20485791d6703d4064457187160c8c25c871518ae091ca3091e91c92050c39f85711cba1da44808cc49d471da4480424789723a8c75988ff025a091a75ec9671549091e04282469d731a7c850911e9d6712e475180850e3a432465a87650ed23c2c9198c2502de2aba123c71d196a1d943b48f0b2466091c61249ef8e7e1d044f74ea39d4608dc11684b906461bec39487151d72303c75988ff1ab215d46e080c9006203540d3936901e93ace39486fb09723ae460787151d460c8c1c58ebd088603244ef873f1cca3acc1bb856101e93af62ba8eb98e2a1ca47518237045a12e4191838b0e3a1bec75c88ff027e144c6ac862504ba124c2bf4eb989723a8c1c587150e5208dc19186fb1942144c75ad1631d6709643d645138e2a1ca4289914512193a8e25c8ea31c921d0439f8323071639a44f7c6bd13de0a32758c71d0eca1da4809832109323092751ce490e6a1cfc1c591e9064639a425c86fb0e2a315c75187932616039c00e8ca09d471bec191838b23d2392439a87151cd212e40108ca11b86007c2fd86f31b5614ba609c5fb1f2112e660989eb182612e41e3838b1d463abe5058ea984b228fa751cc13097208dc11683c7071639e6729802d071a309c51f4e5397b60a6a661c34b0541309e18b8262982719d43958c13198612e4116823718260e2c33a872b1ca61afc6138e77869615a2729c57918270e2c1e384b91826282c38e857f07160f1c25c8c131416394c9f98e578cea1bec72b8d4d2792370a72bc6750e562b1435e90331b863be2505c237045a1cac19186fb0e3631ac1bb83730bee059c5058aee9ca712e4116823708960f1c38e857f1c9f19d46d0ce770d79330e1da8568984f458c3a08e56983719d43958568982712e45e1c2590f5d292e191834d13730f7c91c46bf888e3ffc5b28e4e8d5f3be4a378e4e88970a1c2258bd91c9d17e612c86be897319d4395832307161bec8f48e490e821abc25c871b0cc6052c0a189b925e617e2331c3231cd239248f486fb21de008438d87410e56292c04d8663148a330c02c923489731abc191838b1cd221448f483c70972052c0a18c1317b60a6c335c24b17f912e63578e490e820c8c1c58e6910a247a41e386750cd6306c25c8e53178648d260dca3f04e62e5424892348cd719ac877866314971d0433a84dd172a28fa335c0210cd61254a3784f70e3a15fc74e841121921d943b490131e16306c5e946af871647a4191872b0ca21abc613814b0286292c49d87e6984f1abc7248323071639a442891e9078e1ee687786750f7248e40b3814f003a309a509c3231cd2284a148c24f07be48e48978f0c843f47a40a1814b0fce0c8c73488510a3e37e44a3824b043e0a4465146af871647a46d0814b0d5e092c2bc8bfc99470f7c5f946af871647a46d0814302960f1c5ed87e71c921d041918e6910a200e43888ca307fe101435782730af244a44fc46af9d3a39e45a686ae9b433924191838b1cd247a46e18d4d1b42014c751827295fb0f7c57e4ea38e3a43bc77c8ea29b430e2c8f48851064639a472483c70df6053c08c86751d52370c6a6872b0e3a43bc6d08ea29d531ee41b84ea38afe3a762498e7984c21eba6f9c09b01aa1e1214dc7e7053600e2613d30b04c5287e31d8a9927ee287c1b8481b903654421e7c03909660f3a3b0d45b0ec12f6e505951115fb05a4a0b4a1386460dcc8f4885123522bf2336c71507ba093c1b942fd845a284c6f98aee85eb0bf417a866c95fb0ddc50fca1f04d90eae19183ab049e2fca00dcc27003652848a28e78945f169c28f8a2f15fa428459a4afd922228bc014914517b526e6215913f239515c638a8571145e2df4289824b2141208638a87290fce1bcca5d824b142d206e37693e68ae3169c2b888208aa31a6c389881b0aa1240e34d85518aa21d6a33ccc43185a2aa40178afc81a3172448189b901a24c8a309c6790c253a5e13586c4871f0e3c1404e938b5a17743d088d324253a3692c87a127a64a9493c4e8b85f22daa743c2f922593a163d085c71d032de43614b759912318c24c8c7a964f1d9c62a453b95b62c9c5ba8c5d03f614ea73fc5030ba9276e07a89db0afd39f6322939c843b496410e80371c9d39ee11c904b0dde0d4273cc6fb17b60d4273bd03328de3be4280803708121c441464e7180ae) (q (ReplayFast.packedGroup 6 0x4fcc096822d0036052439783bd0df60084250852a80e34e9401080710462006c1de8e49045a08845a78bef064601cc37d81570aea006c37d8073004201c41c5823106460ef45a78bef11fe3924110822d02ae04fc0a28d3b02ce368439880e102ea09741338bf322da1b0a0bac5b10926530ca3786250dc64f9c4d1859a81c32e841af80e082cf34ec2d88221082235342008bd909220384018859b2986268a0abc3d70afe3ae4070c4b9174101c682287290042006c1de838b0df616c41918715169e23fc5f78e491ab2051409f822d00e217342ba8dc10bba032401894f50bf6276a038c7150e52144c312825d09263aca010c01b077a1bec2d882808037006c1da838b10a20c94a0c8071119a08dc9f9890b00e20e2c00d8851064a506401083b5119a067c1d593f313262bbc37d85790e5e3a340cf8547079a103c1b584af073e24145bc921904e901c637d801b076a01c4010c01b07160c940108851045a50649f983b51d1608dc37d872f18d63a1c3ff838e80434e94070802100360c941da838b27e6214411694191d1608e472b40e18af200862bf80210716006c2a293f280430e2c37d801b064a2144116941927e60ed41408e8a80370e2c00d832300424e94070816702ae1d042d38e49069a370c11b81b71495055e1c5801b00424e9407081670df60c8c292871b0e5a0bec9a9815703fa0a4410e40e18042169410f80210e5a0c8c37d824701c205d41278239046e3282070c247043e008437181571b8615e4070424f848e14ea0abcb351eaa055c2ce4247843e1bec14386fb043e0e2c00d832304623984010872d03fa091c6ac80e11c92284c39f824f0c7646841ba82e70dda19c4a378e9c85cf046439683230df62bf43794247843e1bec123828786960a02123c21f0716006c01081fd1cc21b8c59a84b31a9a51bc0708e490e7e091c74e93c706e1091e37082f507bd087e1c5801b23d208e4070857900e608c412340e1a74a03820fec51f122237e40a18aef043d03861c5801b004203840b381571e19059e37d83230d3e1494396916323d21d04116823902ce303c850880a82cf458c3a092d523d208dc38d83230df6282c418824f02ce26e2071c453095503862bf80210716006c19180e10286052c5be828717c212bc07181fd049e096496041fd994603645f991a923dd038e010838b0036050c0a58287064639240fe8ca301b2022407142879222169c17e821e81c300842d3851f071647a407085490472053e4518fff08d100860108575029d08761918a1306ee0d2c1a6414fa74a01cc00d82e7029e110c1eb8351071608c4010871b06462724143821c86a30e2c00d802106a22f0c505435180360e2c010814f043a0c8c3dc8e48843b4e941c5801b046247a41d0802122c61cfc0a782e7088601cc21a8a0b043a25dc12e80f485cf0e2c010871b029e08e41918351169e1cd437d8777159d053e2b78021a74a0b9c010801b046201cc2258541047208dc9f88ba1029e0a1c1afc9511e150a1e7e1835f1b8612ea0a7c287029d112e2bc8073003600842a08239174208c4110844b097312e444b88b11c960c8480990a7093245049c991e68a83008429dc01b13de39220fec24f03f9112e5d090a7082e44120fec73f0e1a07f48774435a7e20e8422183d715ca0d7a1ebce4512290d7e1909013214e12647c28dc9212d0b9e1c5801b004227bc8b141fd8c6e1ae2010c3d7003608c473081fd004208dc116844b1c9d00861c5801b1c921cfc0fe82311cc20f5c17380211b86287c6a6835f0dc2284c87786af1d390f5e9d281fd0afd0d7e34e871085cf01cc00d838b046247a49d281fd1cc2091e1d082470ece14ea0fec5790e56038433a8e770716006c724874100e608c49d28675043a03840a5814317b61f9c33581fd05ce44143d7826101e90b9e139921913f103861c582311cc2458c8f48741045a08dc35f870e803708c400d87130e520e2c37d87930aa203842e98525104e1d7c69b95092572103435540e1a08a01cc173801b0df615440708cab0f261ca41c58c0f16f21eb44ef42e78ade006a16cce5b19c105d65f0913f16f9006e1eb801a81c3297c4a089a112c228243cf8a388037006c2a083c70e520e2c37d83230e2a144c12580e11b86304a070c6fb06460e2c1e385410a263ad48f4401b8a820f1c394838b00e61bec2d6857b01c20b642bc80c900360c8c38a85130cda397417393c702ea09745a6417584960c8c4e4814b1c921cfc70e88db1f8601cc0ba80e7040e24044a089611412292420b843482eb01cc37d80d5062e251c678835f0c9605d45aa401b8a8215e4064838b078e16b439486fb064647a438a8513045a08dc00d82e704ba223c07a4541871608e42a08e7b0cfa338c98580610d7a053c0168b7a8a8308e41c58e7b0a8e338a123c247155914ae4e88cad193632fc6708cdd199e126493485e710e221ac45b91530cb62cac66044b98c0a4a742f08ce6886b07ec04f85471e950f5e4c5879b0b921694469852b135e166c21a81a084ab1b843d84247968a2c046118ced1861063e14191850eb901ce118852700e6095411c838b031e091c1918e6914e1063e0398acf00e6095438e8239071647a403083230cda063c5a7873f1cd2053c01683d70f2633121ebc239031e2e8c2bf425580e62b3c03982390716) (ReplayFast.packedGroup 6 0x91c17a82fb072b15e4397871506d616b41ec9361065609041ca8b2d1f1e0bdc1d442fb87b21c5414942f583b6091c1ec87150ed2421c9b085b90d122f8c1498085192e0e6c5168c390aca30b461789831851091e0ed808504821d9412386f91dc61da47c085ad0b322d1c23490f102662aba123c08505f5076e3b482f503b6091c21a8085048215bc220831b2112112c23493311142227440b88df0eda04cc3918703154511a620b85790ff5112ea808adc888302145768a9707aa54045994435810a2bfc5e7856f155630ec217c1330e06224217ac76905ea076c1238085085e0c6c21a908908824cc4450881707121db2220c41b0873540459c4435985e2bfc6d5841b027221fc622442f95da0a1c5e342f58ed2091c0ed80850eca2f4c62d831b211254045a341db8ed2091c2c785e312d62b845bb8765171e1ca438a82f51702076c594856f06d639742c6868117062e147a988e883b72ddc3b28b8f0e5215bc1b58b83170a22ac0ed42f58b1e0214a7d889722a636ac17a42478ed2091a1b5c6f90a3e20ac45d4247aa020f0460d80850eca10bc1238bc717022ce418d822306c6275c6164247810a106c1b58435048e2a04042813921e229da21acae1186a2b721b5cb7716660dac576442f971e2d1c61985d1083643c20fec1fd0f6110a633a92fe881f006c77143d7813e12647c943d584460e0c09983eb068a23644098723113a28821e6c13713950ef627e83d48777467c42543b5865e2b5a1d5cc9717e90ea664b893c871f036c31b438b9b2e0ea21c0c0fb10110cce199875486ef1c5442e4373a6624e7467442558eca1d320a7c5e7132100a628f857904aa053c014436b827243c21a5c0970136167a05dca591c3602ea17ec3b9176509066e7806681af163c1c090f50b1d019e033801b0e3a0902033c2fd01ae16c41a5872919b21c5404286f70cfa4f248258ce30aea0d441dd85df08221af4344835f06aa23643d388b30ed224ec0338d4312990d7e38a8cca85fb035c1a5871506a21bdc33e93c900360d7c2b7808506aa236466582fd0ed226dc4de898f12d61464465435f8696035c38e857f0cfa370400e8b3086ab335c39143519f3e1724589434f81e229a21a5cebb01ae021438e867d0392412c67184290872177c2f786bd051a1a242819121033615d434a872311b23ac44598655064108b62e384b10f4105866068b8907062aa206bc0d700361c7434b837d045a0d440b0856f0b5a0d3c1a541618e2a1ca437b81610bd611042178af31042148c37943518036035c1a6c71d27850d2e33e887b07820a6217ec7030e02288a06bc01b045a0d2c1a6867d05fa1bdc06b834f10f60f021a7cc570e2a0f6449e898504be293a1a6c34b0e2a1ca411686f71b7a05842f58441085e2bcc29e424f80b2093a1a5c76505fa006c042834b0d2a1c8c46c880f0ed22f4c5c78aaf283a2c0a1a5c76519c62b7c75d822d0b5a1bdc2cc808505fa1a5439188d910aa10441a58eb11afa132a1a5cebb045a11042d689111bc6067c6c542fd8ade08b217acb7f115633045c242918a3250ca141c71b0b4a207c148422d90f6006c38e822d04831a5c33e87650a0a4c2c5bd86bc845b021400d8ebb0cfa0a0c3b482fb18721c5462b8dab0e4628b446c88df0f4e229c33c904b19c61af42ef84110d12189c116824112790a0e33e801b0e3a0a0c34b930b17164f0a141c67d1d761bdc00d82f527da501c04281510ed20bec62b8c97052e0bf41c48283185e345c5f68fce85fb2a045c08ae116522dfc5c288ab13390bee38e90351e160a1c7c042f597f2171488f82e780560f02160c5b5003e051c63e402984aa00a214cc6f72812183a148c5a50cd10a1e09c8283a29a3fd4391425d8d36511212acba917c1093e6a082f301b20a72123c16f0d8e159211cc5a50b3908de647809f16b508c665f8ccf19c225d464d422d8f4e2204299806718522f1c57b8c85185d087e5f2849917e108761418299230a23ec3b141fd8bee1a6c3b08e1683772b2c24c8abc82eb1ca46f7414b9936333c24c8ce0828b326497841438d021d5c3ac88c8827f0a3c12a89dc81c31acc35880e680b7016c16040738d023662010c09f09323efa00dc527274a00844f5801a80430084039871b003619fc1de8e4906460e2c5628ea90d7a45bc1b940738036008433f88ff027e0ef4724832307162b1475486df27b9008600d86fb01c208c4191867f028601cc0a5802102ea08b411b814506460e2c1a782370e36006c33f86fb19420d3410e923922de17e20a2c67f0e6a1d046078df3028905d638d838b00361bec8f48e490e6a1d040ba8ca0804308c4010414b81c201cc0a1838b0462006c757866280e70384118801b14e2006c37d872b0376330c0a180e11c921d040dd8231003601cc27b867f147e241c5ca849509c210448648f0b20263e240c58f7117a1050e2b780e10286006c1188a7082870384118801b18220e2c0dd81430296394c116866a837703841c591e9045a08dc00d82311cf106dea018c8a82eb01846ba41678cfe1a6c70a8d9a82af2d0c3624149862e1b020a2c7410e7e291401c829b2142100c26b40e1803601c61c692fd1a4100866c4801ba74a006c1c5807110a208dc11683252832264c1aa872f0df6008452285f703750086039838b00e20c94a0c88510472))) (q (ReplayFast.packedGroup 6 0x19049a8860c866f0cac306860f00c62912197c675085d0a46910822d8d123b2c6d441b78ece2a02014c01b005205ee9d2869682c7325c1cd4131865e4f62071cba90a4103460a38437294d00a69d28028815f1bb4378890c8053006c01480af06860344071830d070604c42138517027637042ba84a110da32bc322942e82633004344801b0052447c2ba8495195e1064926864507121282071c0d10052006c05783430a0a038c1c1813109421a2c0b1842729d2145c28287050bc6191420c905929b20ce481a4163a23e15d424a8caf0c8a106492641318052006c0718383015e0d0c06882530e2e10b4098842729d2006c1be8419206a4074110822304de0c4c19d4131a23e2b8c25b40e3805202bc0688b150aea006c2508505068632bc3228419206a1d9c9ce8f3515590346014801b015e0d0c1be837f01c6128438480d10e2a39745bc87b507060e6c2578163084e28fc098897a82c71c541a88159947e36aa068c0290036038c05780d12a020cec1a1837f094214141c187090bc2145481a876704462ab49bf813710d63ab4a19897b095e0d4c53840d18036141401480e3094217841bf80af0686034421385bb2a020cec81a876704462ab49bf813710e205ec44e84950c0a104420d87e512f5034600d850500520dfc07184a10e12178405783430a2a40d43b38aad26fe21c4435889d0ef20cdc302841108360342071c3850052006c58a838304a602bc1a1837f0a2a0df4282870701c6109c2dd8163095e4aec0ac90350ece2ab4987937e82c7006c28285bb0e0e178c28a84d712f628fc1c683130d120cec13f90351d4e43a2071cb1504a61c6439685a5153a038c35186a507be14b419592bb062e4f74a398a3f29d6517439340e38b4a1c641c68639286a51cca2e40d1a27625ea057c56f0df20df4057872f0656034438a83d9073648149b0837528e615b43ff83b281a302bc014801b06fe16b437c85050e0e034425085990676058c1c1868b206a088c148864501c5058e00d85ad0df2166419d84a10a0a0dfc2fe8675279215e44238caf036e058c21390cd10f222648268223206906de00d84a1195e191419d85e112f61b1404f903505fe06da068c01b06561cbc2d686f90bfa0df438c8253257610d4a5d93c70dda15e47b3859916921102057c5ad0df2006c01485fd095e12c4116871518ae39745bc80e70f6a03442bc83ed02ea090c05880af07810fb61bf84270a320e0c4bd88db09320dfc2508709195e11c422988d5214a0c6c1f68b8c845b006c1bf84a10bc212bc282822d0972109c2dd8519206a15e418d9381195d12e600d83830a0a1a2c2f084af0b5a147c25d827f21d240d425c88b4845b006c1bf84a1095e08b42138579195e146400d85050b7617842649380845b08b433a8b790d8912c6258838586d20e12258c37d0961135e24c8e5f09930c6c81a40d18e2a1be428f835101a236aa25dd501067512e618d84c88963094c38c89a715390a0e20c828286772d1419d8b2e895f18ac5e8437f97562b241bf8c3c89432b5462a837f1775109e5d78acb06fe311a1c4c253085a0e163508e808707163c56c837f18b10d0e5618c3106fe2e9215ed4c518790a0e22987092272454443885b9114e12843ad41b784460af20b7c1b719d5058638a8aeb1205035e1918e6d23d100a6014871d00361a5a014c01b2a02021438e87650ed2141425887151cba2de43da80d70bc600a42ba856f1b82325c74483850506211c4f48a8080531c743b285050e2a39745bc87b501ae178c39495010ed212c438f808506fa0584423839b078200a41c28283150205bc51f897a85070e0c1c4822306862a5a014c0d70bc61c742fe86f9054201dc4bd802904420a0c8ac439b8e2a0f644b641618e3a1d9428287151cba315c0738b790f6a035c2f18769010a0d444d584af0b720eec4bd877f09320e142bc8e890d6a4cac0b088970736454c86f8b82877719fc05784a4873754042588383084e2a8c43c862281a31c541cd80d112fe3e1c35083ba884f2264042837d0446109c93586e30de2148c0b0825327b9109e44c8427117e4eaa258cb29070629da257caa507062e12250c6890abd11a637f90d288971ab49234441980e09cc5fe80531ecd10d6019832d04964f72217c2630d790f561618088875f0464800439585fe28fa0b1c51f02c644ea0b2c4ad02ca1ccc376892880ef090403b836b0ed230721b5c01b0ed201dc1208b87103202141d7824100ee30dc3818afb0eca0e5462887290e2a0dac6208aa7085e1c8c5e588d907b2421c44082930b7225d462643af8ed215bc00d824100ee2bec5c3808510320e561438c2a861b1a6c600424f849e0c320edc5bb132101de00d871d00ee25ec0ed407780ee1d940ed871d0036141434b87290e2a15bc1b587690e3e39745bc87b501ae0e542f18283112e4cac148c579195d0a0e8a9828307062a945518291152d0a0e5c18b8511564b8a03bc7690eca076c38e801b0a0a1c541c2841b0d2e02141208e5d16f201dc3da80d71b5628b4585407788361c744238085192e30042ba813b0d121a6c03b828301ae27a475e42f5883614e20edc01b05ea1be40ed80850b5a1da457a8b7f0ade2a7c60c83d502661c0c59b88910b322f1217ac1db010a1da457a8c1700360a1c5bf42478e2a0eba0edc01b03b6) (q (ReplayFast.packedGroup 6 0x379c21e90790912120c763906f020e03fc082805707fa46e4766906b1eba40ec236854b0ac2155483b81eb200601ac23282dd20f618a45d64465a0ea13a404680e91aae45a425f84c30b02110687d9072887b41d4838847d20f110ee0d581af2046046c1cf4437893605dc2ae8376879f029405182a303564ac48324377a78e3f1a198c8f11f8d0bf66b18d610e8507863e181a482fb078413c817c85572efc0e4423596f21eb2095c8d306622f7c704812a845b296c4cd8a10837b16dc1df89e71b1e1b9c11a4173aa020a4c590801b177610ec725801b14aa0bf41168bfb1c96006c1558cb102e62eec5b68029068a20543e78c5505262c841168bfb15aa07ec0de809d013e327c843867f0b9e059c25242ab98aa006c5dd8b6d05262c841bb82ab03f62b52155c293164200a41a288150f9e0aac64f867f0b5e4a521bbce4b0036295417ed36d06be3372149ce4b045a2feca8083d90e2a325c17e8377052624da116d501164e33ac00d8bbb00520f3c66e936d034a20349108b6d087a339c13f822d086d10f659383c719d50f3e5938ceb14aa0d7a0cfc19f079d10ee0998ad4886f2db413f8bbb26da43a458681a4886b03cc6c243c989fa4d1c25a93a1006e008c1e444339d6e2582218c59728b510be0d880450222023c03784f505ba034c92a87c12422064c0518581097e12d2215c54728150f5600d9034866b0244701431f9b3e033a18ad0c109863dfa160d0210ed90a26144801b17250a26604802905122d2c160887b18e10a261608c710cfa0a24639831f18ea179c3b38c790dee0cd43b48c7716ae1a242bd8c67156604dc1ae8bd72792054418a88b5102221bc19f86d113310c56582829f051231cc2f38655157e317c04f8499000e0c54637435d84fe50143b6431f8ece31e41608c710d362d5a160c5fd01920b02144c2c10d420a22160c31f18f10a261608c77051231a463842898bfa0a22160cc090582333218fc76718110b0626d80c88513032447e427186d223140734257821e1eea0a3c35d00f9035e592816881a3026c33e8a4f146a1af2065c6f3042e049c5ec40bf81ae502a009c0850e3202fc58a86f90bfa094c0658257282618e428086a101a20b0414494a7028e0c7c01b92cd20c2503428086a1294e051c775825300361be41ea88ef047e2ff4009873f1d2e302a009c6f911de16d487c827126d6004c8d543d587be062218fc2570df22eb439783df27c10a262bc82888583094c05f80cb0c72094c06594130a02032c12994130ade46e2068c253017e032c31c86a11179032e06588bd0af215bc35a40cb8be6177c3768b150b6a17f431a854908220f5439f868106a652c4068805d01960b0418f86b487ab1bb42da86350a9210442ef9217019700a4300889d11be1c8c3b4856f08d102fe58a85b50cfe02fc37680cb09be18d4a5340cb886217f458a80bf07aa4bf42fa8253003610ac05980cb04e229fc1c6442b84a619fc2da8a3f08561a4453f863e8857094c2168b7887ab10c437686590cfe387205fc2530b6a1be412b83d5282618e4218843d0856140435092d9051202fc97d8bad07be52aa1eac6f904a60f5437486f10a3e0a242178d3487ab094ca09867f0cb210cc3f7848f07a910ce32c8253282619fc2da84df0df22eb420287e4885f417c66944279636124a20cd3670d790fbe109801b047d0fb621981c887c3088c703439784460c6c13f929d23da225c450922110020f841cb43a194f609fc54d438987064d244f9438581de244a1c1c4e50982239a1bfc47708c90dd607e91e3236e0a7c25f9052869b47348dd854d09e623d415f4343808601f4a6980f320790cee2ec81a104710ce60d18b6a866f11c423780db1f610c0e034806f1dcd0b265d4814d15e624b2033c36700cd09de30f91fc84bb532453d40af8dc602ba122c029215a42447ed9257206108be2818244833700cc00f823e831f41c4279907682f70a946ec41319c7a297a014c01b02f6006c01440bb8e3604c2014c0bb10f64e940148a0282c70c6c18140bb817600a40b1835f1031058e1a680bb86fa0e8405d822f07420d7c05d8575074202ec19b93a5039215bc538818e81770e841be867d06be02ec1ba838504d102ee1d0867d02c64e9437b80bb04d21b1460f86bd06fe12841a180351d56145477c825d279212bc13b897b03362894997419b8a0a2dcc131819b0706109c2f385bb09ad09de33e8367086640ca12ec389031d02ee1d08163274a07244849035057a19f419c81c91e1602ec98f825d220a0fbc85390c91c96273c164425da63e441428a90a72192105450a418f92f60cec1be884702a221b413b4163874215e42bd83750cfa0ce41bf8caf0942114c0b190350af210ec65784a108a60cec28283ed29b5058e19d867d16c60df438a8e5d04ba058c0c7838319f612bc13f909c87db25ec657867d0392211c05d8133013e001c7c684a319c63e0c73284871d050e8601493a514010e265df838884ef027c003922314b20e8413b43898c661a0c2198bb122110b26229809f082a001c1648f82870b00d437b87190cca2efc58a82530bd212dc30c8726866f19f45b186f70e5617ac19b867d16c63aec59f93cf17b219da117ce991b9e018c129871715e64f6c11743758e320dd474c425d8e2a0a4c12e83d915310dd61298c648673) (ReplayFast.packedGroup 6 0x64c19843e3870241c4001846501d2041c082906b2076079c00882dd05ae41ec83287590746471a1c0c00307c604141c0903a87c7000c763816d069d0f3e0d5801b02a90be6763803d011a119407492a6850b41b406a80db01b20be481d8a6320d60b6c1428f5d020a3b1c01e808d08ca03a42ae900303e64a9a17cd06d0a96000c23280e903d20be4763810720d60b6c2ac855d20e2400c008838182d60d3e7e383118036047421542f9832641d2142d07501fe0404763903b03271564142907081af10ec7e340d381fe3d74082903b11e23f1c07480a3069e06ac0d78581000b0be48114003800641d407480d720e201bc27383111eba0e04082903b000a41bc263804901a641b483c837f10c621848fa8d2f24221fac1e5834f0a9637342c0856281a7041481d810720d60234232907501d20b6c0f491b6800b0e04082903b020e41ac1888f5d011a41d406b907109ce01bc00180e901b6015c2488005097e130c83983ff291210c422285812046151c0f28fc70f8a10bc3e0907b01a60ddc64040058702041c83583111eba41d406b907109ce11940748005209248746ca40058702124408383111eba035c838800308ca37946f383cf000a032430586c4800b041481d907509ce119407489fd0b02142443091bd1a5e48441a787f111e200148398fc70b2e10ec9e3902313fe064a1e7c49100ae156c2a986f30c12375c2b9882e870b152c3f5438180060c4406b9071017e0cc62ec903a817f3d74763907509ce119407481f9017e047c3eb8863066241bc28480ed097e130c1abd023291a41ca1a7c0e911e2028c3f8846e8663139c263850a8623000c23280ff02023b1c81d811f24e641d406b907109ce11940748e32850b152c2ae83e3200504a61f289a501f1047e81d84371d8d035e06b810b823e3d7206bc0031d9a41bc2ac846520ea03a426380d720d604240838ec70252080c83d810b28de247c839420389d6142a085d06f20ea131c04e800308ca03a46f28de721fa042c0e5cb5120e504a681d886310c248a490882030661042e2c98e310815035e001809d1bce379406d855905fe035c24785d90215035e93c83570c5e1b0a001d077000641c408f8f5d025240ec0828083010e41ca041c1051d8e00f40e5907509d21194770810920d60414763808d00de41d4274846501d2036c06a8de5097e131c1bb934720de41941ff936305ae12dc32882850fea48243fb922924aa4d5c04181f12006018c811812101ad0a1615182d700de0a1493f820920922f64236838503e207d48118121200504a6046806f20ea11941c081cb20ea13a423282171d8e041c83582db05ae41b4832812910c621848fa8d2f24220d3c83983fb0986512c188849d0a9a408c2c09003074e460a1a7d07501d2036433383771b2a412410991f30ad60a7c1d3834f014d0dde25f84c713660ffc8374217a0ea13a423280e9149a02fe03c81f908ca41d406a8de51bce47d491487db093605dc7e38119278e152c38d85570fd6012c83783f500c2151c34780be839741ec0e5906b020e3b1c084903b00de119483a821711ca218c42f9229079e44343ed868d0b82126c0bb854b06ed0f3e23291f5245229d42c487db0a96400c0bb8376842f40ec046907508ca0e020e5c08d00de41d4274846501d2036c6f28de705ba28341c0886310c2217c81d9229242222540618997020a020c0fa906d20463b1c0439003007a41cc09083cf097e131ca39906f06da52cc10b8bd8823f040c07f827481073b1c0e59048800741d483b84e90006020c8398405023e3d7407f81031d8e41ac16e82d7025241ec8328863136648a42678440823f41dc83a84e9023e1e5c4348128823f41dc001808320e6101406a84711d8e041c082906b20760b7416b907b20ca26cc33384bf2266365447885a920923f1c08f82131a5911c683a84e908ca04a4431846da4521f1a1a7c1af2045080e03c846504061f6a041d07509d211941a7886310c248a46979211010641ac0818109020e3d7481d8ec7098623c43ed8fc70407126c2b093c68107119483a8de51bce0b6c16e82d720da41ec83280831eba130c6ca9049042611b483780630f8e3b1c0828203066240ea236c9f3148616042c181ab0d0a408a101c0db01aa0ff4246803908da44ac314900a8107419423290751bca03fc0808ec7207641e404187ed1236126c8248fc70576080a220c30520dd0d3e232907501d214242618f5d020637848354003a0ea41dc274800b1eba03fc08081291d8e01a481d907509d21194074885f0006265c24d89632045000e034886310be48a4007800300f904a6232907501d2143a005d07520ee13a423280e901b60234005900300d607d444a87a310be224c28484bf098e130c837907321f616042de854b2371002e83a907709d2119407480db01b20354005903b020a37a4763906b007a04a403f40879d8e00f483a84e908ca533a005c08d20ea41dc274846501b211042a58471106a003c034800100163b1c083906b010e41cc261834f093e0a7c15382a30ca241248f99064810f01a47638087109911c6232907501d2036c42f8509098e46e48374441a0ee07ac046907509d211940748471112a45a442f85810a1212fc261844088e311940348ec7010e15844f0446f9f8e10ec839446588ea41d406d80d51bca))))) (q (q (q (ReplayFast.packedGroup 6 0x9c8378fc704ce41242ff808316321c941b38a6e8107020c2d882508107414c2db85dc80bf023c1e188051c8241ac83282eb056a53e43a7829480870004013906f24be41dc021848f20ea41c40b484750a96011e3f591f510c62392021cfc70002009c0fc92a926d6006c0ec90792092497c83785ff02d201342a5856120e2063c1fb84791bee271451d40278922015c5fe826723dd003e0028ec7000200360298e0c800b07e403c817709363f1c08c81870009002e00d8150800b01e40fc811f031e41c40bb8fc70936046407981690a96006c215906f262e010c8d38df680071e2c3e3400181aa000c372805f207600047ae80ff1d8e00140d5800b02ee3f1c19180590591002e0008f5d01fe3b1c006907700be40ec83a84651f5a49ca002c0011eba040c835800d20ee41d4274846508be00047ae8027020641ac006907700be40ec83a800304020f941b2906c8003003483b805f207641d4274846501d20234041850910c2217c43292110fb2001410080a30002011c01e800f20923b1c133906b0602029a002c0cd1f8e017c81d800b035606bc0024083a0ea131c041906e819b41d4006907700be40ec274846501d201140d980cf20de020c05fd21d0145020e005907501b612fc261936320e5017e00690770006036c06c8a5302123d74835805f1f8e020c3df80bf053e0a8c0c99065204607c410d8295036204446b540bf81061e4406c80db14a63d740828ec7007a002c83a80e922362ba4052906f20e612fc9b1408380be3f1c06c80db14a63d740828ec7001a41dc001846523ea48a43ed816d2006048c0b480870a9641c4a25808280bf002c00690770f3a408c0f8800300be085406c80db14a63d7404681051d8e00f4084906b20ea003483b84e908ca1f1c6ea878305b60b7416b921120da41ec83286eb07460a54333829f15d241ca02fc0d901b6294c7ae808d020a3b1c01e810920d641d4006907709d2119407490490f8e3754153878305ba0b5c908907b20ca2ba4052837720e5002e2c0800b017e408c0668f5d035e06c481d8fc7020a0424069805f04d9034e0018581001602fc81180cd1eba06c47e3811d001a283c1e740cd801a000c3788581017e16742d487410e7a283c2d19023001606ac06a8101207606b47e3811d00b23f0c4998347064a0ca419384b3049d02fe00581ab0006049c19581a0814305b47e340878246061a005c0bf207604140508f5d001a41dc06980cd0016021c8388083810641ca069c0e920ea1194006907709d202847ae80bf20760414763810920d6041c067906f000616f4069900306ca41b416d82f8820f11b444640bf81423d7483a800d20ee13a4001846501d207ac05f906d06ca400c067906f01a616f444691db284e0d3a069c00d20ee036c2a5854d237241c2067c4c7243a290a05fc00d20ee07ac83a81f901423d7400180e9017e07fc10083e520d6041c763849b024605a42b0821720e102fe006907720ea11947d487dc814341d4006907709d2000c07480ff02060404763906b207601a40f5802706ca41b41f282db04021f4c88689970b7a408c2a59472804f040481d80ff01d2400c24d83d30fae48a41f1400d8006119407485d92076031c006906f004e3b1c18583430f0e1f640ff810b001a41bc23285d9004e0c2c76383430f0220d4050903b000641d40d780bf204641cc09381a30b0227ca013c0a10bb240ec00180ff1eba009c0d781b320463f1c0bc80531149009e006906f20ea03fc7ae84c7020e41ac050800301a6176481d80c708ca290c3c68797092e21a4403907b019e0d941d285632006009c81140cf8006034c3728a9c8143003483785d92076119483a81ab0142408c067810701fe41ac7ae94af0092131c52182c30f2e21a4403907b063e41b41f282db1352301447684e701af123c83840cf8356003483780030bb240ec063846501d23b1c1858d7f068502860d5800d20de41d40508ec70616287408540a18356003483785d92076119483a80e9020e03fc8358f5d098e290c0c987950f2e474c434880720f60c7c83683e5060d003600185d92076031c232907501d20034763810701fe015c8358f5d011a3b34248907100de139c06b828506223f1c0ec8045032602843c68129112a41b416e80cf20f50a162ec903b001a3b1c02b80ff1eba035c248810700061194142836520060e045364285a0d640ec560906c81af000c0d581af0366408c7e391230a8e3bd2063c1e903ce41b41b29002817f06cc06b400d8bb240ec1c5900303ce01e41858069000641d40748ecd20e2139c05f810320d60a14914891320ca086c0638093011e41cc81181270019031e00180790bb240ec7669071017e040c83580690716400c0f3907509ce03a418582852452244c832821b01a61bc41fa906d00ca41ec37583a3174e049c9a680c687eb01e42ec903b1d9a41c405f810320d641d4273830b00d203e43c083e28717000c069812302d10c2e2ec80d300061bbc3728de51bce15b424d419380061bbc37286f101b2379414f82a30715034e18580d30ab241c2069c19320de03fc7ae804920ea131c2a587eb108234bc90880d28617152c0c9906f20ea3b1c2ac907100860c2a0c9d0750326139c766907087170e2c83243e39d8e0a1623292728327152c83a82850ab2157480183e31d8e) (q (ReplayFast.packedGroup 6 0xc3ed80e90f0e41dc3ec827a82534cbc766847e80ab049c763803d020e41bc03081ab000606fc811812920064f1c83a805502d603fc25f926e82d7158423f41299d8e41d40949078829b000c689412983da00f40758003091203fc3ed84bf09861e043c59073092e21a4a48858126c6138c2874127820e41bc08fc001004d041e083810b81e241d2083c1ab0002041c01d941b20ea41c423a84e7019d041e0d580031d8e287483a40ff8fb603ac71a40ed85aa039a040cec700060202074c0fb000600f43ed87830f0e48443ec80a3252603b425f835681af03ec0018d0f10c503568cc867a80cb000403282db20f628ac83640cd9d8e000c68740bb923a1faa052c0fb00060f4c06787dd1eba21a400c85088143000425f84c705e63d72043c4fb0519020e00d892a80a72ae455e86431575005e1fb884123ea20e44318009921e4124133906b01fa0dfa002c00108ee1214838803b1d8d000e83a80cd0006001481d81cf1f8e005c763803f001211fc83880f709ce28c200bc0052076000c9b5847500a2073c7e381c12046044404781d303aa06ac004907109ce01bc0008de51bce009c2ec906f20f241dc1fb808503e2020c00c90f920d603f4023400980060024247936a8013000c002903b00123f1c0e780a480133b1c004906f090a03dc0b690030ac205a4a3980352046005c721946f1df241dc839907b0b0613044f993490405005e002903b1d8e05b48018561001241bc0b48017000602540008461076a01265208274802f51cc811884d1bb641cc27f90770b060e22004c003000a40ec6f28de707fa00247e3816d200615842458ecd28e602bc4268ea120ee408c2d190730b0641e404284890f6e31ea004c3fd039e45ec2458547089208f40a84003800641bc0248009200600046f28de7286a006c00b87150e4e009c21580a11d8d005e1b890030002001481d820723520ee42d88de500360bbc6f380271d8e1d0c0b686751f8e1aec2158e1300660adc6464009800641bc024805301763b1c043800908fe001481d8f5d02d200b4027800120f2021400b907301a6373431f9265190d02ee00288432075021e23a8009000a40ec0298f5d009205a4016804f000241e4042801720e6034c6e6863f0afa05ca00bc4c3002d002602993c71f8e3d74a399023036205a4086800320de122c6d9884d20ee002483940538a960124001906f1eba001481d871b0176014c7e38045019a06ac83c8025010a021c52085770ac241c406a847d049a46bc149907309fa3732043cf5d000641bc0248053019a06ac7e380450176152c5f9832d010e035683c8025000241c423e91af20e62d9402b8ec71b4a3734069c2f109fa3822066c005017f40ec052c001040d0156763803d00c2152c6f3840108060ffc1fe86ab20e641c423f94e52261014e001906f003604642154049800641bc002903b108609d2021c0f1017d005e01e8ee08007000c007c48320f1000e7ae84c70092104400780170006010c04d907309b20fe420f801b0a6200b400e897102a604dc7e340439d8e131c07880052076013c94583048007003c7638f5d107a000a00bc00f1d8e41ac7ae846d098e1e44427886311823654403829f0546412483d9065042619cc17b829720e619443f0400f9eba131c024800f003a007c02a805320923f1c83c85ff008602948358d95058a1e4400b943e814b033406b4043a0f217fc2638049000a40ec00091ef009e02943f1883b121e010c21240cd898e0124002903b089e0fdc30884211b9a20dc5b991bb20ee1fac2a6854b02d2400a007c005207641e401280010112003c0278f5d04ce412426380a51076243c1fb80d6814b131c07880cc809f13ac274907b16e641da021c017026e08aa007c01b1eba131c024841101e241ac137800f2046010c28588612422029414f82a320ca293c1f7404389d6139c27284e920f641c48399077080a10c445785af0cba1382007c4c701e21444263804901e2218c430883b2422290c05281ab03620a7c1518fc720ca05441f785310bfa1092002c001000a3b1c007900302d63f1c01d802700a641c4837907507ee11dc273801b01f6010c811804f1eba06bc067404f801e400c0b58fc7000a3b1c0298001004e41bc83a803b20e20fdc23b801b01f6010c8118117011e139c0f3806b0032034c023804f19f9034e007900302d63f1c0028ec70002009c8379075007641c41fb847701f641e427382672092243c41d80cd90c6142200cd079000212fc05c829f009e099c95980192092419420d841d041a08a2027d06b04de0dd415d8c808033099c959904920ca013c2ff820d0031011e047906b04de0dd428582db05ae21848369065237a084c15d8d6b1531010e08d814d02a606ac0e385311eba131c231400fa0f2003c0028ec720ea51cc2a5800112c6009c747907120de41dc23c8046801f001476380012046003c7e381ad0222009c8378043005a007c0448475091e41d483c907101f60fdc02f80a7a0e201bc2738001010a020c515899b20da39048324083a0e241ec6e6864d24f9017e0008043003e0224247907100de41d427380fb08ea049401a802d0066009c83790231f8e04440d681e5011e07e46f28de7019e3d7402f906d1ba6020c835826f06ea0b5c16e906520f60aec3ff40838002007c04490790036) (ReplayFast.packedGroup 6 0xb54027834920d5013e000804f05de2b9c8368dfd20c9012683a8ec701ee01a4000804920da07cc13a804f15ce3b54832405180aa382200cc003002a41bc0048ec729a61e2c434922901ee01a4041806b1eba0064801816928e6007c811808f00a207c4094405189ce0054837809b000247e416a80e709fa41ec19a82dd20ca0dfc8358047897e4aca00cc083002e000c00a906f00123b1ca698781239a0afc0944017800a049c7e3400980d63d7400a906f01360004028808908ea123c838907900de0fdc2738019002e031422c8dcd09fa2f54004906d239a029c83580fd05b6514c14f93552446408c0d581ef008d029e04d80030002034c5b99003057e41da004c3f7106e217c0044019800201ac7ae80510112123c83884e7002a41bc1fb806f20f211d404d80051f8e12fc05b84d50356408c0478111003203040f880a720ed02ee0008051000a3f1c837804d00061fac00b84bf016e135405c81ab20463f440888ac7083604f2041c01520de000c03c878129a6020c76340798a96005483791bb239a1fac838855900f241da041c54b00d63d7400a906f000a3f1c001805126d611d4247907120f201bc1fb87eb09ce005c25f84d52046023c08880bb0032400c0f8855d20ed01ae00a906f00d6152c041907120ea03c426387eb09ce11dc8804083821601ac2b090030ab241dc27c854b000a3f1c02181b1204641d4274808280d700147e3806b204606c4021408188f241e2035d4732006176483b81f5000a3f1c087806b011a0054837804d0006000483a80f1019613a483884f9109a2f7c23a848f05aa45f404040cb88ee139c15f854d0f66496c6fb4015800a3f1c001811f1eba0054065907120ea010c07881b3036240ec81188431d8e11fc0a3878128e6400c1a681298bb241da093c10f0222400ca399022823f017400084cf016e4b241ff8de70b623364a584107877e401a07fc4ff080a4b0c87d809b0002390c2f880e70baa112c52d86b681ab353c43140c5800a3f1c08781112006408c4b19473070a41c2021d075000a3f1c0228001018a035407f90710086009c837404389ce010a07fc0f1000a3f1c0228003091e15642b09077200601e408787ab2422463c52180a3027a41bc25f853100ae367206ac0c520ea03c40028fc7008a0354838848f109a41cc26184e5014633443cb40d5a0ea00147e3804509ce03548378043898e11dc02140d5823e031683a80f1000a3f1c02280031d8e287483780c50fb603fc3c584c310d241cc00a80cb20e2139c28740cb89162132062d0751d8e122483c4079800a3f1c001854b0ac2057c801401587fe152c04d80030002023403c8475091612448388ec7060641d483c80f70fb6139c066878110c646ec22b845b002a373406a84fd2006157483b81291c1101e62a580051f8e000c00080c500f252f42b09077200607d49f591250f0e1f6c08340c5a0ea03140658ec6818b152c1ff9071018a03c400180051f8e011403e878b10d2139c3c091bb08ae005406a90030aba41dc037808d0136000409384fd01ce04a65ea82d5018641b2093d07109ce152c00180051f8e0114078807d0f0246ec22d811d9b9a41e206ac0031c6e4494273867b057e408c83b92a30861032e0008e70818b0004052c02708fd01e623a94bd08ea000483b80a51ce201e2052c47507fe13e48959259109a37946f380a51dd62b342f880cb1b9e15bc22140a588ea21342a584f9099e41d47ae80f109d2020c050c5612005020e04680051f8e000c000810f03ea476416a8bde80f33b1c03c8475109a152c0028fc7007e000c8118083097e133c83a816b1eba03c480181b101aa028a041d25907fe13e442692b90be243ec5078a5708861cf4925407988ea52f2030c54b0a9a51cc801403b80760ff40308057091a1114630838c80c341d401d83fd0916213483980591d8e03dc0028fc7007e000c8888d0910c5016625f84c3088a01747ae403ba0de41d401d85d920ee13a402c8ec7091e15fc984833680b3000c242882929a500ee83790750006000481d803b1d8e0034839809b09f251bc0738055818a09d201dc005091e213402a90030076258c27f805e80ab41bc83a90730982139407d80051f8e000c0f384cd1eba1e640d58cf707a500ee2478dda801b534c9488382801713fca3788af0b2e1f7c2ea4005800a37946f3805500b2002c006906f00c2151c1fe80831a0e498408e85af0d061a44a8185e91f15003683a800b00aa0004002800d1d8e00ec27484e520ee52f483940598002001417985af10b6015402c85790ade151c2df40598002001417985af10b6379c0c6815080ab0004002800d1d8e41c4005907508fe139c07b803b20de151c02a84bf0a1203344314055807641bc07b8005000600048da92611eba0ffc3ed90730f16130c7d3400b8af20014005403b800a000c05094d32522239a006d41b0af2002a002c003000206ac02a8f5d00b2073c0e3903b2046023c0f2807920de41d407d81ff0fae48a4a698ec7007600140069071200601bc1fb84e7022e029203cc00100f2041e0138ec680f301547ae81cf2076071c81181e5000606ac83a80fb03fe1f5c91481d7000237946f38079292e41241638c8281d312fc26781ca80f301e402a8f5d039e04a202ac1ab020e41bc0938ec700aa40ec83a812901d6))) (q (ReplayFast.packedGroup 6 0x51cc0b480af2046007c044857d1e72002c81d800920e6000c2ec907720f2160c0428aca802341c4005903b200600442a681288023005400880051f8e400c087800920e641c41fd84ed00de002c81d8093006a512c01d87ab1a5e48443f8849f0b02194401390770b06408c02781ab03823d7402280a301de02a43b7906b053e082413e8c8d20c9013e005903b08ea271c0d1404b8a061d649eb4047874e4f8a01dc00920e641c4801803507f613b422e80051f8e043c0018001057e19eca6a9077204641b404b8a2b023900d60028fc70006211489294e0802b400c838800920e600147e380031d8e00fc01a847f002a512a01ad00320e2153483b802780160cc200ac84524b644943c5819527d500468019075097e0024839800b2076130c2608f5d20de017426a9023002203dc4218ec6802300147e3800b2076000c4218ec708fe00fc03e814d0f01002e0018001001607ac83a801101f63d74013906f007612fc8da81ab03fe1f5c01a907500223d74013906f000200ec25f91b500ba02e41df8015001241cc6f383fd00b2111c2da820a807700447ae8015008e01a401d4047801641d407d800920e613bc0f580931aae00447ae802720de0054005907501f6002483984ef03d6000c0239003009e00d4028907b05ba0b8c83590650faa06ac68c4035802a00447ae9071006a4dac23f4035801241cc1fd922923ea41d407d80051f8e000c0258035276e3b1a028c3fd0ac23182027d07501f6002483988632221011e0028fc7021e002c83a80fb001241cc27781eb0006143443191db02b9009e0088f5d001641d4004907309de07ac00184c1001a3b1c007841101f6142443287d903fe06ac3cc4015a0ea00248398003008e41c4013801520dd011e23a8047004e41ba023c00920e60fec005907501f613bc00184c1001a14247638863006a47d4025402788ea00447ae800b20ea03ec0f580030002124406687d710c6009c0ff403ba6d63b1a01ac00b0b720014030854d009d009e0d580e92369006646e80f91005002e00c9077001641c4013808120dd009e83b80010032002c0524019800600147e39077004e3b1c01f80f300fa1e2c4348781245200ec005907120ea00447ae805d0032400c0f38046803341dc01d80111eba017404a9075003200d4144800b20e2002483984ed07f6000c0028fc7004e3b1c01f80f300fa1e048dd84590e121e2c434922900de024c0008de51bce011c0f280c703d2408c836812114560db483d8cf10c4200e4104876b0226045443e851a808f0254004907309da01bc0498001112a0b5403280e720d6140c83d833520ca011c2854011800a00447e340278002009c01dd06f00320024839800b20e213b40028fc7000641d407d84c1001a14247638861242223c49b58f5c806b002c838800920e600147e3854b0aba512c0359002803300147e3801920de013423a800920e6002c83883fb09da000c2be907501f61304284886323ea20ec83c83cb0842185c2fe87e500a5006623a800920e6002c83883fb09da01bc0028fc70006000424890751d8e41e407d803f00fa00940668781237611646e68a2b20da07a476a899b20c9002e004907300063b34837907500160056247800d1d8d002e00285591d9a13fc23584071ece00ea004c0051f8e002481d800b1eba00460d980428017002481d800b20ee07ac01a90750016134c268801520de000c6f28de700a206ac00880790f02534c7638aa12445004601a9075001240ec005907709d2004483880fb097e00644268509091e035c763400b802241c4004903b000a3f1ca5e8559001611d424790231d8e0e4c2c080fe80a3002481d80fb000601440ff400b8ab2002a008c0092076004481181e5011e015401a9075097e0054837809b000203b423b84e700de03ec8db4011806a134c2688de51bce073402a80010136017c07382d50b2e41d400a906f08ee139c004903b01f6000ca23839f233a400c00f81e7002202d42a5862d07b6175202fc03520ea0054837847709ce002481d80fb097e00147e3800320ee01440f581ff0a1206b4431902323ea01843f54055806a41d400a906f08ee139c004903b01f612fc0028fc7000613ec253907700a207ac0ff8509035606b442f9023069a3fec8014035801240ec00a906f000641d407d803509f213ec838907700a211dc0f581ff03562c6402a8ec6806b41d4004903b002a41bc0028fc700be00d42a585590aba41c480184e708ee37dc035d127284d00d602f9075001240ec0028fc7003200d483890fb109a4d3c2c0848f20460e4c763403580be00240028de5006a3b1c58c9053077e175c12890070b2e3f0201ac00320ea139c037805f001240ec04d80051f8e000407382d500d6408c2cb84310baa236c01a8023081a03848b8920f017101ae04781e5035a10d202fc009207641d407d801520de000c83b81eb00a207fc0d58b191d8e121402ac0d711c9014600a906f00061f5c3e9922900f2534c763805120e2123c42640518fa601e400c8003002a41bc3eb922929a63b1c8fa9077001240ec00287eb00c20d34027c05f2005006600a906f08ea11dc42690708013026c0009075003241c427c80e70002000c04d90750106002400c907109f251bc83c80512006185c00a906f1d8e534c3c488ad23a648a424280f700d2) (q (ReplayFast.packedGroup 6 0x2a4c561915d082a015643884551a45014e5918b1709322c22028c1bb15b100fe01f803121020f0c00d9087001a09041108029006e4cbc3b4805d06bd012e29b85dc807f001c0e4801b006200dc01f8e1902a100fe00381c9010a0034120803700621774014867d0b5a1b14132803f1fb500f60038031001a00dc33e8e650c1e338c2f680571c321112003c031006e19f42ba857d00524cbc52785790d7a11d400680450bfa006c5b1950102a21ea452c803f000e012c0468fdf04ca09ac12f85ed0bd24d1c0338ef900b209a41af810d00a203ac01e89f714661e047f68ff31f8a38fc7e640519d3e3a440bd8e94807f006c47c803e80973f647eb8fdb1f5e239404280d4807f006c436876506be1d32018c0450cfa014c35e8a4f0a060bc401886b91b9e17a412c8cdf009500c60298a4f05fe19f435e8503183e00dc2bc801b001a01147e085b9282a17345bd8cfb0afa025c00e802d00620254014815300a2390c0ec82590442099447c803f20f1014e00680450cfa1af428193a500a617342b78ca50519014e33e86c5062e1af42dc80530ea61d64028826504b22a72029c67d009739fc35e400d806e00343cd856725fa011433e8d92801b4e9402581c907da0aac2ba800d06cd012e022804b1b9e21ec33e805327ca10fc05a4053809600dc2b380450cfa373c2d7808709b9012e01b856725fa16bc022867d0dee012c39a805309ba1e941ff840b09f618240318bad0519014e33e8156809700dc2b380450cfa1bdc5fc8157094900de014805f0cfa1b14084804b008a1af42ed85d9274a006c132887b04ce1fcc9828d29006e014c3d2877307d900de33e86bd008a00dc27e9018806f012c11d867d16c6017c2ed85d916be176c33e86c50096099401482670fe64c1402282b110f6006c02f810924a201541e088d317be00da02ac05f06be012c2ed867d0d8a099401482670fe64c146948259008a0ac435e92510bb24e9437b85fd03564f240e881c314a2384c0e485010d4611d402a80850ed2091202aca67000201b402a81730c9e42ac30f88a905c242e47bc90b701e2030a02fc67d0d8a176c2ec93a500964bf41a5801b04ca1a5c012809b012a025c86290c3218240c418a858313e901764c78931137a486c4b54059804a25844a08a5f14120f5c51c40558492430410f8bfe80974e9402540438e5e010a029c2e70f0901466e780450d122dec97e824102e6297c5048a39029e28a2025c67d0096293c00d8b570bb60a640228dcf02120c3c10381c30dee4f246718313119e1a2482586e10bbe1bb41be85d904720ef426e824100a21a9c0e486990af215d402940518d121ae4528875f1312297c4d081310786058a025c01b16ae00a452781091b9e011433e86f70bb6183c67182990dda01440258313040e1ffc46793c9038646a411c835f0d4e090c01282410865014633e8a4f0bb60a64671860f0bbe1a2401481091b9e011437b8051051a081c28184fd279207241f681c30b3e15e403385750d32014e0298cb71782300c9c68cc880a71d9c62c8c47187a076c61140518cfa183c18987ff0dc21bbc1788109008a1a9c49c8cfb17be4bf484883b3048204c2027c0dd01be1ae2024cabd28fe29ca022ca4f01a236f46138944807f001c7ed882d1faa09dc7e940378a5a2cb2015c03f005619fc2d484ad10360f44166866f033e098c0559112805700dc2d4867f007e1cb4021802b0b2e011439d86dd2259011639685a90cfe129c04d82350e85010e37d9390807f00dc253809915c500ee39d86f2806f19fc47b85a9006e19fc01d89230f0a19fc01d85a90e5a1d0c08187ac807719fc47b86db075a00dc2d4867f278a1e1201bc67f076e00dc189803b05a60b2c058899b0d8100ee01d867f0b520edc3968743260a06a401b803f057623da01fc3130dba0edc48c867f059e29ac0588a2b0d8100ee253809b0b1a28fa01bc5a9069600dc2d4872d076e19fc7b1859a806f05940d4802a806b21b466d40278d120512011c3d9065608ca00bd4f31525005638584db151a2a1c4338a8b078e0e342c78943150900462be8a82801f1c2c141400d949e099c33e93a120661024213400b8b6e0efc059817d05a1002601b8023047d00166af87c68007036417894e2800300140078ec7000200248398003091641d4006906e800b41d40049073000a41bc0078ec700060032002c00107fa002c2a5846b09fe41dc83a800f1d8e002483980031bca379c0029473015e408c2d1858320f2122455a4005a0ea000427f9077200600147e3800300221e048e682568023003c76380f7000a3f1c01f800300f5002e83a9079001e3b1c000848905120284001800f1d8e41e424480051f8e00fc07b807d0f02473491480250002002c81d93eb03ea41dc27f8048801f41d4000800b20760024001848f10864dac83789f109b2003c5584001802241c40049073000a3f1c0019075087a512c92d878b00023b1c01f8774800300540d580431eba002c81d843d038207540e991fb001241cc0089071289621048c790750002069c42180bb20f1005600580be802300542a5800b20760044002800102d200b40928123025500562a5800b207600440049073000a3f1c00181ab002a3b1c01f801728e6408c2ec907720ea11fc0f8858301ee3d6200ac54b002200240008de51bce) (ReplayFast.packedGroup 6 0x17402681a5050e2bb2026c04d170d024e63f875e81231da402e408f91b200ba02ec01b274a30c40038c2b170200a4042802f11b20fac21c401f804e007a029ce7300a500be3b480850052001c017808f00361c8c1aa870317c64ce44db8c371706050c02e8b3a811f1da4047402f8ade1da4048808500521d94391871d005e30ca048c0070ed20214014813b0aea0c342b780c90e461b243808c5318962c3c616405d84460172047c4690e4500be00d9035155e04dc8a64027804e00ba00cc027003102360138f3e8117009c7ce4089804e1dc2043c5cf0459020e4618133008d01b66288d251865003e035806d000e03242be8ccf0af2329c2ba801b175e32e4a808b67188e003c039c223079901b6036807300f701ec040c769000e310203dc01b005202143b48b8517920c6ca808b3d2112088c62283630a3a310a039c06d0036001c03d80730ed22f22039c67f00520c6c3b48c41242e310c1b182231e822cf2036c073000e01b403ec769188101b600d806d00f71da45c2406d810a00a43b4806d167901ce75283d90d024d843538be880db0fac46c82b880d74e948094069a0020542033c6f90dea15fa032c4e316f10186042886c80a300546724047955a003ea808027000e2b443b38adb0036003c0148927124229ec023805115b2178c02c80610095016600a8715210e315c72e852901cd01463b383c715b5012690b8172808f1d9c56d8059008e012455e801b000e09745398ad10ece2b6c00a800f15b201442f18a7d1f7e2b0c20b8579156d018e62b83aa808f54043b38adb008e016617d876715b60054565830d1592146400d800704ba2b4400780290096275c18d81a508e605ca023c0270036001ca80825d14f62b44007802912422b641a9804b074200bc0f083e700b100ae0d28b0d25d9002e096800a804f019c3b4806700da009c00d89690052001c4e0808f01220bec123898d00ca252a013c01b12d2001c4e08027125e019c0478093139a01ac8f8894b1172011c318888713621d948f08062804f019c0478091003625a401480731eda263401389cd05f601b2013c0271296006c4b4806b00d1009e013801b12d20244014808f00e63db44c6802b137628f46d189b080e7006c4b48027000e27041118f41129501a600389c0804f009c034406d8eca2762013c0670356001c4e08085005201dc110808f01223db43b2898d13b20f6417d87150eba009c4e64069803625a2033d3a513a601ec4e98067127e023c046807311121f440dc81fb1249019e0478093274a16c403387f922a64884458806d00d228dc4cf91e10772286437c80070502291c8f88a5c80db4e9403e4067a74a01b44af808d0122001c523898100cd01b69d2806d00fb0054532876713a501b69d28083140e0204049808d146e01f44428859116e01b452e8953148e132c20b841b12e627b2036d3a523e201b2041c0810e5e4e9483f808d012202cc0de8a47010628dc03e8885116e47c452e828f1a6223ba041c0b3011606748a187e90ef6129c1454081a74a267c9d289d300d2208c443807d00f728dc00a807a80fb4e94039c08f01264784039407b8ece2992023c093011a0244397872d129e011c699807b1a71011e4a78d910e5a1cbc05991c100fa011c14e818901ca236a03ec94f0126024470584bd11e6383a03dd02f22e501e609a800e80e7162c50c85190ade289a036c007148d01ae046809112dd01a668180678036261a032c2231ed9018e4dd801513b1017e111805e80c300bc00f405f87d6236402ec08500521c8c36586c725f100c6018875c80b735446a9874280b3003c160804a80af001c667405396f6039c3ae82ef0d8101362c7808525e1012e9d28a9b0ed22a5a022c715075100fe1df8072807b04e428b818b12924b844fd4037963e0722018c3d9065631b42ca8bb6805f088c2f1831b04fe06947b691ed1026203402687bd116e48844c090570cae196c6d480ef0362131417484f103de480a00fc27f00521db41ae82911019005600a879a802f03c406740158e2a0d4400d88c712fe172484385a50e5a081c4be8109020a04043d681590cce197468087430db61bdc19d8033003e08fc1ac4011897e0daa007c007151a0044a79800f152500460db8a94801f003c547857b0d420052007c0170022005c2bb857b1512003c543400d8b5e16aa003c007006e0034527879b0062373c2f48e99091600bc37182590c7900be01b80070b4a293c2ee85c727ce2de2006c0070b4a19f4006802f01a2166c2e393e7195100c600385a5006e011433e85dd0b8e0a32017c51f23d5001e9d2803d000e0034022867d007e00bc5ba80311d32183407a85ed083100c6022800d007e00dc018932f005e014c00d85dd0b5a21b43a08007009600a42089137197a016c02b8b9d192a323c4248d2300b2087a02dc86d0b1e335465988491a462ffc02cc31910f60ce202bc499175e329c0e28bf100ab325c809402f808a003400d867d0d7a1b1402d803700624cbc01f85dd0b5a21b40a88689000e012c014803d00ae016463d8b0718c62e5c02a8411005e322202dc67d27da2d741e440599fe63fc42448e9a80ab19f430a83c900b62552017c86d005200340178055067e204c42c84cb10f608da02ac31b17ce325c785402f80aa00ba02bc86d156e2b6455e8acb14e6)))) (q (q (ReplayFast.packedGroup 6 0x9ac0278475003a1ce439b86fb035600cc67c804b28e633d4154811b038e10ac67791091a16124c68a85dd002e4d3c2728d1080970004135825f006633fc026804f0006007439c86d90daa1cec37c86fb2946077c81581030bba012c31c822f05e2039a025c6f51c86022c686403383560134000826b009e000c132825f08ea007439c873b0df21bec0298dad1b5e016c0258d6900ca363480081df006601a407b8dbe80d3045c0f68041221e1e0424b81910722359c6d882b527ed019637c86fb205611d439c87370236071c2158d2b221236e42ff939f1b7610c42ee405b8e721cec6a381dd02da51cc6b44053809a0004027801d0e721cec0b8817700a60774a398d4480a70134000804f02e203cc0d5826504be11d400e86fb009635b4020910f0f021e0c24b921100a6046c0e3842b1a4e35ec5218d8080a735bc07981ab0e721b5436e873b0df21bec80081df1aca00cc08681e503220e441bd8d6705de35cc15a829480971ce439d86f90df651cc1d74003803a1ce439d86f90e6e1bec6e28d1b009605dc6c382fd28e6000a027c26b04ca1bd40148475003a011c02d807b1b8a346c07992730f1621a402781ab00221444733404f808219847138d8703ca51cc6d34003823201a2000c6f5005238a4026801d0006016c0278261000201940b9805316f1019601480851c51016e37a805a8007013437a80291c520074001804f00b70214023400380061b6436a8261257e141a027cdb50e721cec39b8d05009e05dc9e3805a809b00a436c86d5009a38a45bc80650c2e1184710863d1522096413084fd1b96341471283611c45019602686f5005238a40428b7909c611d40b98053000209641308dcb1a0a389441487ec80a7187c30e8e210a0238aa026c6d90e6e381403c825f1c0a1b6436a804d000618f42308a50809b042436a873700a61bd4026817304be09ac132847500da0244046806519fe187c30e809b16f102366e3861f0c3a37440468dde80cb03dc3f6878b10d20192048cdf50c3e18747268e6b011b0bc428086b880cb0194287406d805211d403d8d1b00822de42718d791ccd013612f8e0504d607e4014847505fe1bdc37c8009010a00bc03d8dfb1a3623644718899106602342ec8e671cde013427480f7132a0b9410784bf07e61d9430b806d06e63142046c6d90e6e01e69fc8a5101b60cba027c04f1aed012e0b8826b1a35000e36c86d501ca000a016c6f50df21bec6c380611a89007602587390e761be439b86fb04a610b45bc801d005a0094648897902aa0bf2027cd0502e236d2026ce2900f609ac9e88d1b237e01043c08dfe80971bdc36c86f90df60c4c0258099012a0094a888c49009a37747088d3f00120a94027895d12ca25643458e748097012c5bc85e50142150a025c07900961bd41358561005238a471080010117187c042817280f3012c37a8079009a05cc0238091044209cc0458dfb1a36010468d86db16f2138c2f28e6f014248ec1ad8e3905ca07dc72a808d1ccd022e02586f500f201340b980470122022c67f8041012e2de4050c50115a5025e2a58ded122e12046fa80f7061228d46f8408b80961bd403c804d02e6011c048822104e6187c30e809706b62de42f2809b008215847178e5105ca07dc0458e4c813734342808d1e812f1bd403c81730c3a187c0258317009a1b5436e837b012e39645158542812f1cdc35e804b0dba1b5403c804d06f60c5c39c8a2b0a0229042ee409180520c4c03d809104ca371c30f861d1ba2377c2808b7881231ce437b873b0df21cdc37d82731a0a00040cd861f251a388449a805a80f737741328e2880f3021456985751cce346c01f8e551ab61214723404d86261bdc37a86fb004a3124a4c8ddc8097097c18982610dea00a468282591b960104714831705da152c125808502e6012c2b08e210c36120471582111c4a388c07b830880971bd40148e29010a011c0128b8b0e721b7439d86f90e6e1bec91c8d7702da05c402d8db502a206fc1ef832f16d500fe9d2803e80630f648438715006100fe003882e8013002400a8007005e237c45b803f0ed2012c97e8ea51276263c4e1894d135a4bb44de404b8e2a002401788d9007e1da402e88e110e6235c8a988df116e315c0428e5d000e16c400a8dc1162629440738a2d0b7214d4011804b025a013403d85c30b0e1cfc0c281d902061b0434486a1179a1b345e28b3725ca3082026c3530772170c620403f98ae1c5472e80070b62005400d83bf007e24641238b1314a2039c578814303c602b4199815280970bec3da816102061cec8bb4023802a059c1dd40098122001c01788d9010a00a4a80801b00121da457d8add07d62b82004c0090e2a397462b8023007719fc2d78015061a30fc529933e80471da401788d90f4e02140148015003628b414380790a690026014802300ee540438a80070012005400d8077044200bc46c80071132012c1ee92ad03fa00ea025c01b00ee001c01788d9113208843ae869b00771da40264009802a1c5464b83d900121d72011c0772a02005438a804b192e0f643ae800700130cac38a801b0e52066c0048023034614bc3ff803b176d012e0258e3b061a025a025c07704420054017876911b20174516880f0f4e26640d2804a812f01dc1108007005e23644078899010a00a400d83d90ed2) (q (ReplayFast.packedGroup 6 0x2403d40478012011a01ac009006902660048172812f002411b4095801205ba049c009263d024600482bc811f0024a73408d801229e2045c009214d02260048e44810f00244e7408580122752041c00914c102060048bea80ff00245d5407d80122f4203bc009191d01d60048b9c80cf002464940658012308a030c0091409017e0048b8c80b300245ad405380122d12028c00918b901360048cc8809700245f2403d80122f02018c009160100be0048b608047002458840018012000462c40118c8a00fa000c02900460f6484080010bae012a000c0090052008c1ec87150126004452f82350001008e004801b0b1e2ffc0088b23002a020c0074011800e00240088bff0036163c014803d16e2001411181a5102e00bc0048047002a003c011801117fe006c2c78029007a2dc40028223034a205c2d8831b040a30fc6638519079a0de465981730af21ad2017c009002a003c00d858f17fe0c6c52f8b8b198e14641bc827102e5008e0048c58802316c4025800700120d4c00240098046002403b80110b66540448380110046002403b801b01c64bf41c6838f0cfe4b1411a8568801300bc46c880f000e0884011801b005200243b48b8715f6360c55340238062008c0038009196900de28f800e8063004401b80310b6a00540338064806f002465a801100621c7401b40318012001c65a8015000e0044017800f009a2364440802900121da465a8c1d189a15bc4d5849900ea00c2026c0091435004600380090021008e97e80228013540400440178b36003a009ca0f001d002602680092356006c0478029010a0fac77180098036004c97e80088027008c00d8009810a00a4047876900122cdc1f58b7e8013005c45980510036002400a856f002600a40078031187214640298b7716524bb4032858e80a7005c0298b3316820c6c8a54053810a0faa028c80f002e103c3b291ab00524c0c5e9404d809a16bc00b801b07820144029822300c246aa029c04d0b5e005c00d83c10e3a018481a4051809a005c00d83c1005e23644078899010a00a438e92f10c061b3c19e858f00be40d2026c01700360f0401788d9101e226404280290e3a01dc11092f100a2180c30386cf08360cf42c78c1b00990146042802900ee088401788d9101e226430186cf067a35c200bc017077216c40298352802f005c8d580850e3a00a401788d907d60f52026c0091e1500f63948056800b313c7168745000a013458e8059197e01442b78c97001e00f45fb40598e2a011c00d8bb5009a2c740998c4f03f600143a28a4900a2003c8ad851917ee0bec1ec805919c201ec64d404d80fe2fdc02689e500fe01f45fb407f8e52015c524807f00471c544d58c571cba008c073407f96d2006c5da831b072201fc6278a490e2a26ac6e0806518ae087472e85b91f82338416c814b14a208c481f888907d220949fa403d80362ed46568715007901fe5cd805080fb2e841db872f002a00346ae813f001e326c656871519c2145c1ec807b97c61d7c3ae81730b721a241e2404d8cea013203cc223068901b600a808680d700a4018c06d0062001c61b806b044615f42bd803f00ba0d04551404f801e1cb4027406b80d630f2005c1a50eda0884005406b800e30dc38e806b00db006c5c1406b987a00a4042802f11b20fac018d50116750006000803080d3000464e40678002041a032c00102c10186000817480bf0004309405b80022fe202bc00111dd015600082a080a70004140404f80020ec2026c0012791012e000859880830004349401d8d361d6a008c0091969003e9d2801d000e01f4007801d0096191c008806b00121c8400d802900822cf402f8b8480970044035801d0012012c00982188097020400e40418ed20076000806b0e5200744778010803b404c00d8baf00822fc418d8007199e2d9c111801d192a003c20b802923da0dbc66a864513ae05ca024c001197501060008011000e32ec6674033882e00b62bc803e803b00745f8800100d6006c01480110e520ec45b38baf001e28e40038ccf04460694409889d209a05cc1b49339004609c200ec0010022119c5de8cce8023004400e93a5008d0076008876915490046007800100524e9400e802d0b5a00cc0998011000e333c020804b192a1a042cc8bf10eda204c035889d11a20122025c0410d0e00b4035907f02b501069d28011000e333c00e8c4703f600cc099802d003600a45b38223068a204c40a889d0f9e41340b9804101c60e344da8b15071e4b0a020cb91192900460408227003a00cc09980290c9200bc44888d911c222643e4880f07d642d43be812f063a0884112801100ee01040fd8bc9001a2cf2020c181030605fc0208413011101063c887bf118206d40f6819680674e9400d8032805b4e9400d802d00672e143b48bae805b4e940168057003a4e94016802908ea329c41f8bf100aa15fa016d3a50012404a00ed3a511162be2006c0010019005e00b807718ae0bec64b804504b60e6a00bc2fb1d4a0162002c01b14050006a758001003a019a000c005000200940148e28800b000404c8025012a11d412f826b1bf6346c70880051a7d000e436800904a9000623a86f50df21bec026800104be0994135804f0006005c0a880611a92352c6a38cf3008203cc0b8807f005a1e041ad91bf1c3e355200bc04d0002) (ReplayFast.packedGroup 6 0x24002803d1732016400a400d80ce00fc58a80050052011c004800b0af2000c04c80110bc2018c09990c88013000c1ea800b0af200a400680170012010c0d28813113a004c58a80031732020c0028001004e0052004c7670011005e00e80031ee20022006c0b30f4a002c2bc801f0d0e16cc0598691001a015c3fe88430dad002600e800b001a000c00f806b00a201f40148017001221e42a7804e802f00a400e807d0636000c028800b003e01ac04285790b660034002805304460cf4409880d113a488443b854f004a00dc32c800f08221c940a0801300820a6c01c8001005a012c1ce401380320012007c07d0636014c111833d102622741f0801301310036a80800d003a000c02d800b0af2003c18d800500ce088c0148017000247b401a9314802f000c005801f002e0254006801d0a7d005e3b3801680330264008926a802f019c02a800f000a088c014831b001a0074005801f00d600bc04c8013006a4c540394013863647b429f8000801f006c01f400d8052540400180930006432402e80030116001400580330026003c04f802b00ba01bc00180050016007c048809b00421d1c3a58579002e00ec00684950f1e00042f180192151003e04f802b00ba000c002800b003e024404d80210b5a00dc00b8495001e06140dc87cb0f9a226c3de8605253a0ab42ef800104f236da015c05d0055004e02e80130055010e0018b99008a0012015c0031fce2e645cf809f0016007c0268051000a026c2d68033004200dc01580010bc64a747df90a9113e12541f887cf0846003a015c005001600cc001809b003e00ac2bc80948057027c0214021800a002c01980030136027c010800100560264021c78f27d2125413c921f0b21004e02e8003000a002c00f80670122432404d808b0066004c0108001005602643c78495177248042c8402b8086002a009c09f0e0e002c0198013002e125401580010f1e0264021c579005d00ae94e8897114223ac4008060802f002c01987670b22215c015801b00bd004e0058037013e00cc2d687670b721d240098017030a125432f85911f7e4a8442b88530d9e00040159221073219d402f804300f90116111804480bb01747a0800b0af2000c002801f0126024404d802f01322c5400085e325e2225c4588abe80bb3d040058579006a002c2bc8011000600141c689b5162a1a2424a80012542178c45a80931136026c302402b805600dc89e400d800a0264008800c80ab15e40054017806e005a006c02f0955002e036800d0036000c02e805100be015403e800b012214543838007000a01c443594330bc2178c04c8073962a0002038c00b000644e4048405580ba5404005806b0a2a014c00d805f001a001c002801d0446021c88a80550a71003600d800300da017402f800b012214540038005083602840328071001a014c04d8535005242ba038c00b0006024402f807d063600a47af804680db01b400380052a02006c0018047007e024c0058073012101b60018f0a80d302641c38000808b006c01e400b8016011200fc0070ae6007a033c0030125018e11192f900f101863a886530559016601e81331fcd00862f180930136022c01090c8802f00ac00b404b830a003a024c07925ee0f82008c09900220012022c007000900fe00190348077114401f403588f200fa017c453007d003e2d0800e805b12a4007402b8b4e003a012c72d001d008e20b803e803f002c002400380e2000a00ac22316b201e420888130f4a1ef404e8395055d000ea8093a5000e00141e380010bc6000c00d806100ea2d4c00a804b0052007a00ac0150ade54041e38c57008a0e6c1d5825f0f59005600193a500ca4e9400380050036000c03a950116a6088c00a401d8092001200ad3a5003601dc03a800b00ce0f340234003803a005400793a500021264015802d011a1c54001875b0b721614441889b1cba001c002801b00461dfc978802f0565008e0128e8080074e9400a800f000200ac38a8499005a023403d8e5d097e001c002801b0d121aa435087592542026445a889b10de234401f803b004a2f7400182f50046540405e8097006900ee24c8007000a4a8445a889b097e4cc49788d1d011e00be111950100b100b69d28001000e00142ba813b180200fc05180990d12191423d402b802a003c9d28007000a00ac34486a10d3602640008499254222d444d88d1005900ae2bc86bd0ade1c543ad85b90cea1a0439f93a5005200fc0008015001e001c002801b00c600ac35a851912ea0b7c04c401d8d360c3433a84bf002a1c5400e86fd029201b2015c07f010200bc111802a8017002c2ba803f0bfa01a400a830d180204ec2b7803b001e00043448099011219144b3901d00ed01a60058575007e15bc785804700520d041ea405b9ee201f202ac60510ea1b3c700400b8aea00fc2fe800b0e5619d4186809b012606642b7806900b6015478590c9001e02241ea809b012604e47318313085221c404c889d1cf9002e00082210aea00fc051809b01261a040cc805b001e0c4c16582d304f202740058a3f0115028e000803f0bfa006c00a8c01027615bc007868901321914a80803b0112259c03a822316a500ee60086a90f2600ea050c137008d026e11183d48017178c24c92eb082e1132004c80f103a002a000c00106410016004800480f7))) (q (ReplayFast.packedGroup 2 0x22c04f80230019003e00195010125002ea80800b003a002403280050052006c02f80550046003a005c01b00120014032805300be002c018809f006600361118047005204cc86d804916b201a2004cf410036000c049800d000200a40238009000a004c018805f02660052009c767000600340008029008e) (q (ReplayFast.packedGroup 1 0x40d4006802900160024001800501161d9c01195011732010c1cb836f00022c54008400d801a000c7b8800a801b006c01f8005001e000c00e80092192) (ReplayFast.packedGroup 0 0x274a001c02a801b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41969 : (runProg 6 (evenMask 217) (s41969,get4 s41969 0) p41969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h64 h76 h79 h84 h91 h96 h104 h108 h112 h116 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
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
  have good : Claims4 f s41969 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3534,Z7207,(R u1 Z3 1)⟩,⟨(R Z782 u48 48),Z4539,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u65 Z1694 65),Z5583,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6448,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R Z165 u20 20),Z3735,(R Z7616 u116 116),(R Z165 u20 20)⟩,⟨Z1038,(R (R Z4786 u76 76) u96 96),Z1038,Z1038⟩,⟨Z1828,Z5696,Z1828,Z1828⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6723,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z3996 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1184,(R Z4989 u96 96),Z1184,Z1184⟩,⟨(R u71 Z2022 71),Z5980,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),Z6868,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z571 u44 44),Z4299,(R Z571 u44 44),(R Z571 u44 44)⟩,⟨Z1407,(R Z5342 u96 96),Z1407,Z1407⟩,⟨Z2295,(R Z6214 u104 104),Z2295,Z2295⟩,⟨Z3351,Z7003,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3594,Z7313,(R u65 Z22 65)⟩,⟨Z864,Z4603,Z864,Z864⟩,⟨Z1735,(R Z5604 u96 96),Z1735,Z1735⟩,⟨Z2625,Z6542,Z2625,Z2625⟩⟩,⟨⟨Z268,Z3783,(R Z7676 u116 116),Z268⟩,⟨Z1077,(R (R Z4828 u76 76) u96 96),Z1077,Z1077⟩,⟨Z1895,Z5749,Z1895,Z1895⟩,⟨(R u120 Z2856 120),(R Z6746 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4041 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1254 57),Z5049,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2117 121),Z6028,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3089 64),Z6893,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R Z646 u79 79),Z4416,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1476,Z5376,Z1476,Z1476⟩,⟨Z2346,Z6272,Z2346,Z2346⟩,⟨Z3388,Z7061,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,Z7461,(R u1 Z38 1)⟩,⟨Z917,Z4675,Z917,Z917⟩,⟨Z1758,(R Z5626 u96 96),Z1758,Z1758⟩,⟨Z2665,Z6604,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z304 7),Z3823,(R Z7757 u116 116),(R u7 Z304 7)⟩,⟨Z1114,(R Z4864 u76 76),Z1114,Z1114⟩,⟨Z1925,Z5806,Z1925,Z1925⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6795,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨Z473,Z4116,Z473,Z473⟩,⟨(R Z1312 u58 58),(R Z5242 u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2171,(R Z6096 u116 116),Z2171,Z2171⟩,⟨(R u126 Z3209 126),Z6925,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z680,(R Z4447 u96 96),Z680,Z680⟩,⟨(R Z1547 u96 96),Z5417,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R Z2426 u48 48),(R Z6332 u104 104),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3446,Z7087,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R Z7547 u104 104),(R u65 Z70 65)⟩,⟨(R u84 Z1002 84),Z4729,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1797,Z5659,Z1797,Z1797⟩,⟨Z2755,(R Z6668 u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z328 71),Z3863,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R Z4939 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1976 u104 104),Z5858,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2955 121),Z6832,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4248,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1376 91),Z5283,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u108 Z2224 108),(R Z6162 u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3261 u128 128),Z6972,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z703,Z4477,Z703,Z703⟩,⟨Z1611,Z5530,Z1611,Z1611⟩,⟨(R u57 Z2509 57),Z6400,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3489,Z7146,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3550,Z7266,(R u1 Z7 1)⟩,⟨Z811,Z4548,Z811,Z811⟩,⟨(R u65 Z1701 65),(R Z5589 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2596,Z6468,Z2596,Z2596⟩⟩,⟨⟨(R Z189 u76 76),Z3741,Z7637,(R Z189 u76 76)⟩,⟨Z1049,(R Z4790 u76 76),Z1049,Z1049⟩,⟨Z1837,Z5703,Z1837,Z1837⟩,⟨Z2825,(R Z6729 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z368 71),(R Z4004 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5010,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2052 u48 48),Z5996,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3032 57),(R (R Z6876 u104 104) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z606,Z4308,Z606,Z606⟩,⟨(R (R Z1419 u20 20) u27 27),(R Z5347 u96 96),(R (R Z1419 u20 20) u27 27),(R (R Z1419 u20 20) u27 27)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6228 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3357,Z7016,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3609,Z7335,(R u65 Z26 65)⟩,⟨(R Z887 u20 20),Z4616,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1741,(R Z5609 u96 96),Z1741,Z1741⟩,⟨Z2651,(R Z6562 u116 116),Z2651,Z2651⟩⟩,⟨⟨Z272,Z3793,(R Z7716 u116 116),Z272⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4833 u76 76) u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1902,Z5774,Z1902,Z1902⟩,⟨(R u120 Z2860 120),Z6756,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4046 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R Z5195 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z6040,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6898,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4425 u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1490,Z5386,Z1490,Z1490⟩,⟨(R u126 Z2382 126),(R Z6288 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3422,Z7068,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,Z7491,(R u1 Z42 1)⟩,⟨(R (R Z942 u20 20) u27 27),Z4688,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1762,(R Z5631 u96 96),Z1762,Z1762⟩,⟨Z2680,Z6628,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z309 7),Z3833,Z7797,(R u7 Z309 7)⟩,⟨Z1123,(R Z4874 u76 76),Z1123,Z1123⟩,⟨(R (R Z1945 u46 46) u54 54),Z5816,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z6811,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z485,(R Z4202 u96 96),Z485,Z485⟩,⟨Z1328,Z5247,Z1328,Z1328⟩,⟨Z2187,Z6114,Z2187,Z2187⟩,⟨(R u64 Z3219 64),Z6934,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z684,(R Z4452 u96 96),Z684,Z684⟩,⟨Z1557,(R Z5513 u96 96),Z1557,Z1557⟩,⟨(R u112 Z2430 112),Z6352,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3452,Z7100,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3696,Z7572,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1010 84),(R Z4735 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1808,Z5668,Z1808,Z1808⟩,⟨Z2764,(R (R Z6684 u104 104) u116 116),Z2764,Z2764⟩⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,⟨(R u7 Z1149 7),Z4950,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1986 7),Z5865,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2959 121),(R Z6843 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4263 u96 96),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u91 Z1384 91),Z5301,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2234,Z6174,Z2234,Z2234⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6976,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4499,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u64 Z1616 64),Z5551,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2535 121),Z6416,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3500,(R Z7153 u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3566,(R Z7278 u104 104),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4571,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,(R Z5594 u96 96),Z1712,Z1712⟩,⟨(R Z2610 u116 116),(R Z6486 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3756,(R Z7650 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1062,(R Z4795 u76 76),Z1062,Z1062⟩,⟨(R u108 Z1859 108),Z5716,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2848 u56 56),Z6734,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4012 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1220 84),Z5019,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2056 u48 48) u56 56),Z6006,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u121 Z3055 121),Z6885,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z620,Z4380,Z620,Z620⟩,⟨Z1447,Z5353,Z1447,Z1447⟩,⟨Z2330,Z6240,Z2330,Z2330⟩,⟨Z3375,Z7024,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R Z7360 u116 116),(R u65 Z30 65)⟩,⟨(R u84 Z901 84),Z4631,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1749,(R Z5615 u96 96),Z1749,Z1749⟩,⟨Z2657,Z6576,Z2657,Z2657⟩⟩,⟨⟨Z289,Z3801,Z7742,Z289⟩,⟨Z1103,(R Z4838 u76 76),Z1103,Z1103⟩,⟨Z1911,Z5781,Z1911,Z1911⟩,⟨Z2865,Z6767,Z2865,Z2865⟩⟩,⟨⟨Z450,(R Z4072 u96 96),Z450,Z450⟩,⟨(R u121 Z1279 121),Z5207,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,Z6054,Z2136,Z2136⟩,⟨(R u126 Z3197 126),Z6909,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z657,(R Z4431 u96 96),Z657,Z657⟩,⟨Z1498,Z5396,Z1498,Z1498⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6302,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3428,Z7073,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R Z7510 u116 116),(R u65 Z62 65)⟩,⟨(R u84 Z950 84),Z4702,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1770,(R Z5642 u96 96),Z1770,Z1770⟩,⟨Z2719,Z6642,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z316 7),Z3840,(R Z7809 u104 104),(R u7 Z316 7)⟩,⟨Z1127,(R Z4892 u76 76),Z1127,Z1127⟩,⟨Z1959,Z5828,Z1959,Z1959⟩,⟨(R u57 Z2947 57),Z6818,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z489 u76 76),Z4211,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1338,Z5262,Z1338,Z1338⟩,⟨(R Z2212 u44 44),Z6130,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3237 u61 61),Z6947,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z690,(R Z4462 u96 96),Z690,Z690⟩,⟨(R Z1576 u27 27),(R Z5519 u96 96),(R Z1576 u27 27),(R Z1576 u27 27)⟩,⟨Z2438,Z6374,Z2438,Z2438⟩,⟨Z3458,Z7118,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3712,Z7590,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4747 u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1816,Z5674,Z1816,Z1816⟩,⟨Z2770,(R Z6704 u116 116),Z2770,Z2770⟩⟩,⟨⟨(R u7 Z338 7),Z3939,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),Z4977,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1993 7),Z5956,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z6857,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z551,Z4272,Z551,Z551⟩,⟨(R u91 Z1388 91),Z5308,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2270 108),Z6184,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3321,Z6981,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z720 7),Z4514,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u64 Z1626 64),Z5564,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 Z2544 121),Z6426,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3506,(R Z7158 u104 104),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,Z7300,(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z4583,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,(R Z5599 u96 96),Z1726,Z1726⟩,⟨Z2617,Z6508,Z2617,Z2617⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3776,Z7667,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1073,(R Z4818 u76 76),Z1073,Z1073⟩,⟨Z1879,Z5739,Z1879,Z1879⟩,⟨(R u120 Z2852 120),Z6741,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4028 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,Z5035,Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z6020,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6889,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z631,Z4403,Z631,Z631⟩,⟨(R (R Z1470 u30 30) u61 61),Z5363,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2339,Z6256,Z2339,Z2339⟩,⟨Z3382,Z7043,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R Z7381 u116 116),(R u65 Z34 65)⟩,⟨(R u84 Z905 84),Z4644,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1754,(R Z5620 u96 96),Z1754,Z1754⟩,⟨(R Z2661 u116 116),(R Z6594 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z296,Z3808,Z7751,Z296⟩,⟨Z1107,(R Z4853 u76 76),Z1107,Z1107⟩,⟨Z1921,Z5794,Z1921,Z1921⟩,⟨Z2877,Z6786,Z2877,Z2877⟩⟩,⟨⟨Z459,Z4103,Z459,Z459⟩,⟨Z1291,(R Z5237 u96 96),Z1291,Z1291⟩,⟨(R (R Z2161 u46 46) u58 58),Z6080,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6918,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4438 u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1536 126),Z5408,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2401,Z6318,Z2401,Z2401⟩,⟨Z3439,(R Z7080 u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,Z7539,(R u65 Z66 65)⟩,⟨(R u84 Z997 84),Z4708,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1788,(R Z5648 u96 96),Z1788,Z1788⟩,⟨(R (R Z2743 u54 54) u61 61),Z6650,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z3859,(R (R Z7825 u104 104) u116 116),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R Z4899 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1972 u104 104),Z5837,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2951 121),(R Z6824 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z493,Z4236,Z493,Z493⟩,⟨(R u91 Z1372 91),Z5273,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u108 Z2220 108),Z6142,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3257,Z6956,Z3257,Z3257⟩⟩,⟨⟨Z699,(R Z4467 u96 96),Z699,Z699⟩,⟨(R u91 Z1592 91),Z5524,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6390,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3472,Z7134,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z141,Z3718,(R Z7595 u116 116),Z141⟩,⟨Z1023,(R Z4780 u76 76),Z1023,Z1023⟩,⟨Z1821,Z5679,Z1821,Z1821⟩,⟨(R u126 Z2806 126),Z6713,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z3976 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R Z4983 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),Z5970,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6863,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z558,Z4291,Z558,Z558⟩,⟨(R u91 Z1392 91),Z5332,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u112 (R u108 Z2279 108) 112),Z6200,(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3327,Z6994,Z3327,Z3327⟩⟩,⟨⟨Z758,Z4531,Z758,Z758⟩,⟨(R u1 Z1666 1),Z5577,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z6440,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3527,Z7175,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,Z7217,(R u1 Z4 1)⟩,⟨(R Z783 u48 48),Z4540,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u65 Z1695 65),Z5586,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6452,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R Z166 u20 20),Z3737,Z7622,(R Z166 u20 20)⟩,⟨Z1044,(R Z4787 u76 76),Z1044,Z1044⟩,⟨Z1830,Z5697,Z1830,Z1830⟩,⟨(R u126 Z2815 126),Z6724,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z3998 u76 76) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),(R Z4990 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2023 71),Z5984,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3021 57),(R Z6869 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z572 u44 44),Z4300,(R Z572 u44 44),(R Z572 u44 44)⟩,⟨Z1410,(R Z5343 u96 96),Z1410,Z1410⟩,⟨Z2310,(R Z6216 u104 104),Z2310,Z2310⟩,⟨Z3352,Z7009,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3595,Z7322,(R u65 Z23 65)⟩,⟨Z882,Z4604,Z882,Z882⟩,⟨Z1736,(R Z5606 u96 96),Z1736,Z1736⟩,⟨Z2632,Z6546,Z2632,Z2632⟩⟩,⟨⟨Z269,Z3784,Z7698,Z269⟩,⟨Z1079,(R (R Z4829 u76 76) u96 96),Z1079,Z1079⟩,⟨Z1897,Z5752,Z1897,Z1897⟩,⟨(R u120 Z2857 120),Z6749,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4042 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5052,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2119 121),Z6030,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6894,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R Z647 u79 79),(R Z4422 u96 96),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1484,Z5378,Z1484,Z1484⟩,⟨Z2347,(R Z6276 u104 104),Z2347,Z2347⟩,⟨Z3390,Z7062,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R Z7463 u104 104),(R u1 Z39 1)⟩,⟨(R (R Z938 u20 20) u27 27),Z4679,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1759,(R Z5627 u96 96),Z1759,Z1759⟩,⟨Z2668,(R Z6612 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z305 7),Z3824,(R (R Z7761 u104 104) u116 116),(R u7 Z305 7)⟩,⟨Z1118,(R Z4866 u76 76),Z1118,Z1118⟩,⟨Z1928,Z5809,Z1928,Z1928⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6804 u116 116),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z476,Z4191,Z476,Z476⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5243 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 Z2173 108),Z6100,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6926,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z681,(R Z4448 u96 96),Z681,Z681⟩,⟨Z1553,(R Z5509 u96 96),Z1553,Z1553⟩,⟨Z2427,Z6340,Z2427,Z2427⟩,⟨Z3447,Z7092,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R Z7550 u116 116),(R u65 Z71 65)⟩,⟨(R u84 Z1004 84),Z4730,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1799,Z5661,Z1799,Z1799⟩,⟨Z2757,Z6672,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z329 71),Z3864,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z4940,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1977,Z5859,Z1977,Z1977⟩,⟨(R u121 Z2956 121),(R Z6837 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z518 u27 27),Z4251,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1378 91),Z5284,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2226,(R Z6164 u116 116),Z2226,Z2226⟩,⟨Z3263,Z6973,Z3263,Z3263⟩⟩,⟨⟨Z704,Z4484,Z704,Z704⟩,⟨Z1612,Z5534,Z1612,Z1612⟩,⟨(R u57 Z2512 57),Z6404,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3491,(R Z7147 u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3551,(R Z7267 u104 104),(R u1 Z11 1)⟩,⟨(R u1 Z814 1),Z4566,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z5590 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2605,Z6472,Z2605,Z2605⟩⟩,⟨⟨Z194,Z3750,(R Z7641 u116 116),Z194⟩,⟨Z1051,(R Z4791 u76 76),Z1051,Z1051⟩,⟨(R u108 Z1846 108),Z5707,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2836,Z6731,Z2836,Z2836⟩⟩,⟨⟨(R Z386 u104 104),(R Z4006 u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5011,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R Z2053 u56 56),Z5998,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3045 121),(R Z6881 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z609,(R Z4370 u96 96),Z609,Z609⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z5348 u96 96),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6232,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3359,(R Z7017 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3610,Z7336,(R u65 Z27 65)⟩,⟨(R Z888 u20 20),Z4619,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1743,(R Z5611 u96 96),Z1743,Z1743⟩,⟨Z2652,Z6566,Z2652,Z2652⟩⟩,⟨⟨Z286,Z3795,Z7734,Z286⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4834 u76 76) u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1903,Z5775,Z1903,Z1903⟩,⟨Z2862,Z6757,Z2862,Z2862⟩⟩,⟨⟨Z436,Z4060,Z436,Z436⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5198,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2126 121),Z6042,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6899 u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z652,(R Z4426 u96 96),Z652,Z652⟩,⟨Z1495,Z5388,Z1495,Z1495⟩,⟨(R u126 Z2384 126),Z6292,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3424,Z7069,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,Z7502,(R u1 Z43 1)⟩,⟨(R u91 (R u84 Z945 84) 91),Z4691,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1763,(R Z5638 u96 96),Z1763,Z1763⟩,⟨(R (R Z2689 u20 20) u56 56),Z6632,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z310 7),Z3835,(R Z7798 u104 104),(R u7 Z310 7)⟩,⟨Z1124,(R Z4881 u76 76),Z1124,Z1124⟩,⟨(R (R Z1949 u46 46) u54 54),Z5823,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),(R Z6813 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z486,(R Z4203 u96 96),Z486,Z486⟩,⟨Z1331,Z5249,Z1331,Z1331⟩,⟨Z2189,Z6118,Z2189,Z2189⟩,⟨(R u64 Z3220 64),Z6938,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z685,(R Z4454 u96 96),Z685,Z685⟩,⟨Z1563,(R Z5515 u96 96),Z1563,Z1563⟩,⟨(R u112 Z2432 112),Z6362,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3454,Z7104,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3707,Z7578,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z4738 u76 76) u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1813,Z5670,Z1813,Z1813⟩,⟨Z2766,(R Z6686 u104 104),Z2766,Z2766⟩⟩,⟨⟨(R u7 Z335 7),Z3880,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),Z4951,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1987 7),Z5868,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2960 121),(R Z6846 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z547,(R Z4264 u96 96),Z547,Z547⟩,⟨(R u91 Z1385 91),Z5302,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2235,Z6176,Z2235,Z2235⟩,⟨Z3317,(R Z6977 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z714 7),Z4506,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1623,Z5557,Z1623,Z1623⟩,⟨(R u121 Z2538 121),Z6420,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3501,Z7155,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,(R (R Z7285 u104 104) u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4572,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1715,(R Z5596 u96 96),Z1715,Z1715⟩,⟨Z2611,(R Z6488 u116 116),Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3757,Z7654,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1067,(R Z4797 u76 76),Z1067,Z1067⟩,⟨(R (R Z1867 u104 104) u116 116),Z5723,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z2849 u56 56),Z6735,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4014 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5020,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2083,Z6008,Z2083,Z2083⟩,⟨(R u121 Z3056 121),Z6886,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z621,Z4390,Z621,Z621⟩,⟨Z1461,Z5354,Z1461,Z1461⟩,⟨Z2332,Z6244,Z2332,Z2332⟩,⟨Z3376,(R Z7025 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,Z7370,(R u65 Z31 65)⟩,⟨(R u84 Z902 84),Z4636,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1750,(R Z5616 u96 96),Z1750,Z1750⟩,⟨Z2658,Z6580,Z2658,Z2658⟩⟩,⟨⟨Z293,Z3803,(R Z7743 u104 104),Z293⟩,⟨Z1104,(R Z4840 u76 76),Z1104,Z1104⟩,⟨Z1914,Z5784,Z1914,Z1914⟩,⟨Z2866,Z6772,Z2866,Z2866⟩⟩,⟨⟨Z452,Z4084,Z452,Z452⟩,⟨(R u121 Z1280 121),(R Z5222 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6056,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3198 126),Z6911,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z663,(R Z4432 u96 96),Z663,Z663⟩,⟨Z1499,Z5404,Z1499,Z1499⟩,⟨(R u126 Z2391 126),Z6304,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3430,Z7075,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3671,Z7516,(R u65 Z63 65)⟩,⟨(R u91 (R u84 Z952 84) 91),Z4703,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1773,(R Z5643 u96 96),Z1773,Z1773⟩,⟨Z2735,Z6644,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z317 7),Z3841,(R (R Z7810 u104 104) u116 116),(R u7 Z317 7)⟩,⟨Z1128,(R Z4893 u76 76),Z1128,Z1128⟩,⟨Z1960,Z5831,Z1960,Z1960⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6820,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z490 u76 76),Z4215,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1339,Z5263,Z1339,Z1339⟩,⟨(R u108 Z2216 108),Z6132,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3254,Z6950,Z3254,Z3254⟩⟩,⟨⟨Z692,(R Z4463 u96 96),Z692,Z692⟩,⟨(R Z1578 u27 27),(R Z5520 u96 96),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2439,Z6376,Z2439,Z2439⟩,⟨Z3469,Z7130,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3713,Z7591,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4749 u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1817,Z5675,Z1817,Z1817⟩,⟨Z2771,Z6708,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z339 7),Z3955,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R Z4979 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1995 7),Z5958,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2964 121),(R Z6858 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z552,Z4275,Z552,Z552⟩,⟨(R u91 Z1389 91),Z5309,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2271 108),Z6186,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3322,Z6986,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z722 7),Z4518,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1627 u30 30),Z5565,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u121 Z2547 121),Z6428,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3519,(R Z7161 u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7301,(R u65 Z19 65)⟩,⟨(R u65 Z854 65),Z4584,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,(R Z5600 u96 96),Z1729,Z1729⟩,⟨Z2619,Z6512,Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3778,(R Z7668 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1074,(R Z4824 u76 76),Z1074,Z1074⟩,⟨Z1888,Z5741,Z1888,Z1888⟩,⟨(R u120 Z2853 120),Z6742,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4030 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z5042,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2099 57),(R Z6022 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z6890,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨Z632,Z4408,Z632,Z632⟩,⟨(R (R Z1471 u30 30) u61 61),Z5369,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2342,Z6260,Z2342,Z2342⟩,⟨Z3384,Z7053,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3635,Z7413,Z35⟩,⟨(R u84 Z906 84),Z4645,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1755,(R Z5621 u96 96),Z1755,Z1755⟩,⟨(R Z2662 u116 116),(R Z6596 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z297,Z3809,(R Z7752 u116 116),Z297⟩,⟨Z1108,(R Z4854 u76 76),Z1108,Z1108⟩,⟨Z1922,Z5795,Z1922,Z1922⟩,⟨(R u120 Z2908 120),(R Z6788 u104 104),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z461,Z4104,Z461,Z461⟩,⟨Z1302,(R Z5238 u96 96),Z1302,Z1302⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6084 u104 104),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z6919,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4439 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z5410,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2413,Z6326,Z2413,Z2413⟩,⟨Z3441,Z7081,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R Z7541 u104 104),(R u65 Z67 65)⟩,⟨(R u84 Z998 84),Z4714,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1790,(R Z5649 u96 96),Z1790,Z1790⟩,⟨(R (R Z2744 u54 54) u61 61),Z6652,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z3860,(R Z7830 u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R Z4903 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1973 u104 104),Z5853,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2952 121),Z6826,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z500,Z4239,Z500,Z500⟩,⟨(R u91 Z1373 91),Z5275,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u108 Z2221 108),Z6144,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R Z3258 u128 128),(R Z6957 u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z700,(R Z4468 u96 96),Z700,Z700⟩,⟨Z1594,Z5526,Z1594,Z1594⟩,⟨(R u112 (R u108 Z2493 108) 112),Z6392,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨Z3473,(R Z7135 u116 116),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3719,Z7596,(R Z162 u20 20)⟩,⟨Z1025,(R Z4782 u76 76),Z1025,Z1025⟩,⟨Z1822,Z5685,Z1822,Z1822⟩,⟨(R u126 Z2807 126),Z6717,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z3982 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),(R Z4985 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2018 71),Z5972,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6864 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z560,Z4292,Z560,Z560⟩,⟨(R u91 Z1393 91),Z5338,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6202,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3328,Z6995,Z3328,Z3328⟩⟩,⟨⟨Z770,Z4532,Z770,Z770⟩,⟨(R u1 Z1672 1),Z5579,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2556,(R Z6442 u116 116),Z2556,Z2556⟩,⟨Z3530,Z7181,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,Z7232,(R u1 Z5 1)⟩,⟨(R u112 Z799 112),Z4545,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u65 Z1698 65),(R Z5587 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6460,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u84 Z183 84),Z3738,Z7633,(R u84 Z183 84)⟩,⟨Z1046,(R Z4788 u76 76),Z1046,Z1046⟩,⟨Z1831,Z5698,Z1831,Z1831⟩,⟨(R u126 Z2816 126),Z6725,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4000 u76 76) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z4993,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2024 u104 104),Z5990,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3029 57),(R Z6872 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z599,Z4306,Z599,Z599⟩,⟨Z1413,(R Z5344 u96 96),Z1413,Z1413⟩,⟨(R (R Z2316 u46 46) u61 61),Z6224,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3353,Z7010,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3596,Z7325,(R u65 Z24 65)⟩,⟨Z884,Z4614,Z884,Z884⟩,⟨Z1738,(R Z5607 u96 96),Z1738,Z1738⟩,⟨Z2634,(R Z6550 u104 104),Z2634,Z2634⟩⟩,⟨⟨Z270,Z3786,Z7712,Z270⟩,⟨Z1082,(R (R Z4830 u76 76) u96 96),Z1082,Z1082⟩,⟨Z1898,Z5759,Z1898,Z1898⟩,⟨(R u120 Z2858 120),Z6752,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4043 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),Z5053,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),Z6032,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u108 Z3107 108),Z6895,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z649 u79 79),(R Z4423 u96 96),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1485,Z5380,Z1485,Z1485⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6284,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3412,(R Z7063 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R Z7469 u104 104),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z4680,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1760,(R Z5628 u96 96),Z1760,Z1760⟩,⟨Z2669,Z6620,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z306 7),Z3825,(R Z7766 u116 116),(R u7 Z306 7)⟩,⟨Z1119,(R Z4867 u76 76),Z1119,Z1119⟩,⟨Z1931,Z5810,Z1931,Z1931⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6806,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z483,Z4199,Z483,Z483⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5245 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 Z2175 108),Z6102,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3211,Z6929,Z3211,Z3211⟩⟩,⟨⟨Z682,(R Z4450 u96 96),Z682,Z682⟩,⟨Z1555,(R Z5510 u96 96),Z1555,Z1555⟩,⟨(R u112 Z2428 112),(R Z6342 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3449,(R Z7093 u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z87,Z3692,Z7568,Z87⟩,⟨(R u84 Z1007 84),Z4731,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1803,Z5662,Z1803,Z1803⟩,⟨Z2758,(R Z6680 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z332 71),Z3866,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),Z4942,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1981 7),Z5862,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),Z6840,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z519 u27 27),Z4252,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1379 91),Z5288,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2232,Z6170,Z2232,Z2232⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6974,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4490,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,Z5540,Z1614,Z1614⟩,⟨(R u57 Z2515 57),Z6410,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3495,Z7149,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3563,(R Z7273 u104 104),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z4567,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R Z5592 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2607 u116 116),(R Z6476 u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3753,Z7645,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,(R Z4793 u76 76),Z1054,Z1054⟩,⟨Z1848,Z5713,Z1848,Z1848⟩,⟨Z2843,Z6732,Z2843,Z2843⟩⟩,⟨⟨Z387,(R Z4008 u76 76),Z387,Z387⟩,⟨(R u120 Z1212 120),Z5015,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6002,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u121 Z3046 121),(R Z6883 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z615,(R Z4371 u96 96),Z615,Z615⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5350 u96 96),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R Z2321 u61 61),Z6234,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3372,(R Z7020 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3611,Z7337,(R u65 Z28 65)⟩,⟨(R u84 Z892 84),Z4628,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1744,(R Z5612 u96 96),Z1744,Z1744⟩,⟨Z2655,Z6572,Z2655,Z2655⟩⟩,⟨⟨Z287,Z3799,(R Z7739 u116 116),Z287⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4836 u76 76) u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1905,Z5777,Z1905,Z1905⟩,⟨Z2863,(R Z6759 u104 104),Z2863,Z2863⟩⟩,⟨⟨Z440,(R Z4070 u96 96),Z440,Z440⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5204,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2128 121),Z6048,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6900,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z653,(R Z4428 u96 96),Z653,Z653⟩,⟨Z1496,Z5393,Z1496,Z1496⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6294,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3425,Z7070,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,Z7504,(R u1 Z44 1)⟩,⟨(R u84 Z947 84),Z4692,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1764,(R Z5639 u96 96),Z1764,Z1764⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6634 u104 104),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z314 7),Z3837,Z7800,(R u7 Z314 7)⟩,⟨Z1125,(R Z4882 u76 76),Z1125,Z1125⟩,⟨Z1956,Z5824,Z1956,Z1956⟩,⟨(R u57 Z2945 57),(R Z6816 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4204 u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1336,Z5256,Z1336,Z1336⟩,⟨Z2207,Z6120,Z2207,Z2207⟩,⟨(R u64 Z3221 64),Z6939,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z686,(R Z4455 u96 96),Z686,Z686⟩,⟨Z1568,(R Z5516 u96 96),Z1568,Z1568⟩,⟨(R u112 Z2433 112),Z6368,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3455,(R Z7105 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3708,Z7588,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1017 84),(R Z4739 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1814,Z5671,Z1814,Z1814⟩,⟨Z2767,(R Z6688 u104 104),Z2767,Z2767⟩⟩,⟨⟨(R u7 Z336 7),Z3881,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R Z4966 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1990 7),Z5871,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z6849,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z548,Z4267,Z548,Z548⟩,⟨(R u91 Z1386 91),Z5305,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2241,Z6178,Z2241,Z2241⟩,⟨Z3318,Z6979,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z716 7),Z4507,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u64 Z1624 64),Z5561,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u121 Z2541 121),Z6422,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3503,(R Z7156 u116 116),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3569,Z7294,(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z4575,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,(R Z5597 u96 96),Z1723,Z1723⟩,⟨(R Z2612 u116 116),Z6492,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3763,Z7660,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R Z4798 u76 76),Z1070,Z1070⟩,⟨Z1871,Z5730,Z1871,Z1871⟩,⟨(R Z2850 u56 56),Z6736,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4018 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1224 120),Z5028,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2086 57),(R Z6010 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6887,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z623,Z4392,Z623,Z623⟩,⟨Z1464,Z5359,Z1464,Z1464⟩,⟨Z2334,Z6248,Z2334,Z2334⟩,⟨Z3378,Z7026,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z7377,(R u65 Z32 65)⟩,⟨(R u84 Z903 84),Z4642,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1752,(R Z5617 u96 96),Z1752,Z1752⟩,⟨Z2659,(R Z6584 u104 104),Z2659,Z2659⟩⟩,⟨⟨Z294,Z3805,(R Z7746 u116 116),Z294⟩,⟨Z1105,(R Z4841 u76 76),Z1105,Z1105⟩,⟨Z1919,Z5785,Z1919,Z1919⟩,⟨Z2868,Z6776,Z2868,Z2868⟩⟩,⟨⟨Z453,Z4092,Z453,Z453⟩,⟨Z1288,(R Z5235 u96 96),Z1288,Z1288⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6068,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3199 126),(R Z6912 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4434 u96 96),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1533 126),Z5406,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2393 126),Z6310,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3433,Z7076,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,(R Z7520 u116 116),(R u65 Z64 65)⟩,⟨(R u91 Z958 91),Z4704,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1779,(R Z5645 u96 96),Z1779,Z1779⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6646 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z3854,Z7822,(R u71 Z318 71)⟩,⟨Z1129,(R Z4896 u76 76),Z1129,Z1129⟩,⟨Z1969,Z5833,Z1969,Z1969⟩,⟨(R u121 Z2949 121),Z6822,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z491,Z4224,Z491,Z491⟩,⟨Z1340,Z5266,Z1340,Z1340⟩,⟨(R u108 Z2217 108),Z6134,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3255,Z6951,Z3255,Z3255⟩⟩,⟨⟨Z693,(R Z4464 u96 96),Z693,Z693⟩,⟨(R Z1579 u27 27),Z5522,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2453 u79 79),Z6380,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3470,Z7131,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3715,(R Z7592 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4750 u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1818,Z5676,Z1818,Z1818⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6710 u116 116),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z3966,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R Z4980 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1996 7),Z5962,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6860,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z554,Z4276,Z554,Z554⟩,⟨(R u91 Z1390 91),Z5312,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 (R u108 Z2273 108) 112),Z6188,(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3325,(R Z6990 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z723 7),Z4524,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z5572,Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z6430 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3521,(R (R Z7165 u104 104) u116 116),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7308,(R u65 Z20 65)⟩,⟨(R u65 Z856 65),Z4598,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1730,(R Z5602 u96 96),Z1730,Z1730⟩,⟨Z2620,(R Z6516 u104 104),Z2620,Z2620⟩⟩,⟨⟨Z247,Z3780,(R Z7671 u116 116),Z247⟩,⟨Z1075,(R (R Z4826 u76 76) u96 96),Z1075,Z1075⟩,⟨Z1893,Z5742,Z1893,Z1893⟩,⟨(R u120 Z2854 120),(R Z6743 u104 104),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4032 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1244 57),Z5045,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2112 121),(R Z6024 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3071,Z6891,Z3071,Z3071⟩⟩,⟨⟨Z635,Z4414,Z635,Z635⟩,⟨(R (R Z1472 u30 30) u61 61),Z5371,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2344,Z6264,Z2344,Z2344⟩,⟨Z3385,Z7055,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R Z7418 u104 104),(R u1 Z36 1)⟩,⟨Z908,Z4646,Z908,Z908⟩,⟨Z1756,(R Z5623 u96 96),Z1756,Z1756⟩,⟨(R Z2663 u116 116),Z6600,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z298,Z3818,Z7753,Z298⟩,⟨Z1109,(R Z4857 u76 76),Z1109,Z1109⟩,⟨Z1923,Z5803,Z1923,Z1923⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z6791 u116 116),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z462,Z4114,Z462,Z462⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5239 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2164 108),Z6092,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3207 126),Z6920,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4440 u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),Z5413,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2423 u48 48),Z6328,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3443,Z7085,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3679,Z7543,(R u65 Z68 65)⟩,⟨(R u84 Z999 84),Z4715,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1791,(R Z5652 u96 96),Z1791,Z1791⟩,⟨Z2748,(R Z6656 u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z325 71),Z3861,Z7831,(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R Z4924 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1974 u104 104),Z5855,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2953 121),(R Z6827 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z514 u27 27),Z4240,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1374 91),Z5276,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u108 Z2222 108),Z6148,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3259 u128 128),Z6961,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z701,Z4470,Z701,Z701⟩,⟨(R u91 Z1597 91),Z5527,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),(R Z6394 u116 116),(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,⟨Z3475,Z7137,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z163,Z3722,Z7612,Z163⟩,⟨Z1030,(R Z4783 u76 76),Z1030,Z1030⟩,⟨Z1824,Z5686,Z1824,Z1824⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6719,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z3984 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R Z4986 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),Z5976,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,Z6866,Z3018,Z3018⟩⟩,⟨⟨Z563,Z4294,Z563,Z563⟩,⟨Z1394,(R Z5340 u96 96),Z1394,Z1394⟩,⟨(R u112 (R u108 Z2285 108) 112),Z6208,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3337,(R Z6996 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z779,Z4534,Z779,Z779⟩,⟨(R u65 Z1689 65),Z5580,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z6444 u116 116),Z2560,Z2560⟩,⟨Z3531,Z7189,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,Z7265,(R u1 Z6 1)⟩,⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z4547,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨(R u65 Z1700 65),(R Z5588 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6464,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u84 Z186 84),Z3739,Z7636,(R u84 Z186 84)⟩,⟨Z1047,(R Z4789 u76 76),Z1047,Z1047⟩,⟨Z1834,Z5700,Z1834,Z1834⟩,⟨(R u126 Z2818 126),(R Z6726 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4002 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1206 u56 56),Z5000,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2051 u48 48) u56 56),Z5992,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u57 Z3030 57),(R Z6875 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z602,Z4307,Z602,Z602⟩,⟨(R (R Z1415 u20 20) u27 27),(R Z5346 u96 96),(R (R Z1415 u20 20) u27 27),(R (R Z1415 u20 20) u27 27)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6226 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3355,Z7013,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3606,Z7332,(R u65 Z25 65)⟩,⟨(R Z885 u20 20),Z4615,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1739,(R Z5608 u96 96),Z1739,Z1739⟩,⟨Z2635,(R Z6552 u104 104),Z2635,Z2635⟩⟩,⟨⟨Z271,Z3789,(R Z7713 u104 104),Z271⟩,⟨Z1088,(R (R Z4832 u76 76) u96 96),Z1088,Z1088⟩,⟨Z1899,Z5766,Z1899,Z1899⟩,⟨(R u120 Z2859 120),Z6754,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4044 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z5056,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z6034,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6896 u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z650,(R Z4424 u96 96),Z650,Z650⟩,⟨Z1487,Z5381,Z1487,Z1487⟩,⟨(R u126 Z2380 126),(R Z6286 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3413,Z7067,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R Z7472 u116 116),(R u1 Z41 1)⟩,⟨(R (R Z941 u20 20) u27 27),Z4687,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1761,(R Z5630 u96 96),Z1761,Z1761⟩,⟨Z2674,(R Z6622 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z308 7),Z3830,(R Z7768 u116 116),(R u7 Z308 7)⟩,⟨Z1121,(R Z4870 u76 76),Z1121,Z1121⟩,⟨Z1937,Z5812,Z1937,Z1937⟩,⟨(R u57 Z2939 57),Z6808,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z484,Z4200,Z484,Z484⟩,⟨Z1322,(R Z5246 u96 96),Z1322,Z1322⟩,⟨(R u108 Z2177 108),Z6110,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u64 Z3218 64),Z6931,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z683,(R Z4451 u96 96),Z683,Z683⟩,⟨Z1556,(R Z5511 u96 96),Z1556,Z1556⟩,⟨(R u112 Z2429 112),Z6350,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3451,Z7097,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3694,Z7570,Z88⟩,⟨(R u84 Z1008 84),Z4732,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1805,Z5663,Z1805,Z1805⟩,⟨Z2761,(R (R Z6682 u104 104) u116 116),Z2761,Z2761⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3868,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1148 7),Z4946,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1984 7),Z5864,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2958 121),Z6841,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4262 u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1381 91),Z5290,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2233,Z6172,Z2233,Z2233⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6975,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4491,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u64 Z1615 64),Z5549,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u57 Z2518 57),Z6412,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3498,(R Z7150 u116 116),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3564,(R Z7276 u116 116),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z4570,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,(R Z5593 u96 96),Z1706,Z1706⟩,⟨(R Z2608 u116 116),Z6484,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3754,Z7646,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1058,(R Z4794 u76 76),Z1058,Z1058⟩,⟨(R u108 Z1853 108),Z5715,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2847 u56 56),Z6733,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4010 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5017,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6004,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6884,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z618,(R Z4372 u96 96),Z618,Z618⟩,⟨(R u84 Z1435 84),(R Z5351 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2323,Z6236,Z2323,Z2323⟩,⟨Z3373,(R Z7022 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R Z7338 u104 104),(R u65 Z29 65)⟩,⟨(R u84 Z894 84),Z4630,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1746,(R Z5613 u96 96),Z1746,Z1746⟩,⟨Z2656,Z6574,Z2656,Z2656⟩⟩,⟨⟨Z288,Z3800,Z7741,Z288⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4837 u76 76) u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1908,Z5778,Z1908,Z1908⟩,⟨Z2864,(R Z6762 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z446,(R Z4071 u96 96),Z446,Z446⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5206,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2131,Z6052,Z2131,Z2131⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6901,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z654,(R Z4430 u96 96),Z654,Z654⟩,⟨Z1497,Z5395,Z1497,Z1497⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6298,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3427,Z7072,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,Z7506,(R u1 Z45 1)⟩,⟨(R u91 (R u84 Z948 84) 91),Z4695,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1765,(R Z5641 u96 96),Z1765,Z1765⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6636 u104 104),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z315 7),Z3839,(R Z7801 u116 116),(R u7 Z315 7)⟩,⟨Z1126,(R Z4889 u76 76),Z1126,Z1126⟩,⟨Z1957,Z5826,Z1957,Z1957⟩,⟨(R u57 Z2946 57),Z6817,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4207,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1337,Z5257,Z1337,Z1337⟩,⟨(R Z2210 u44 44),Z6124,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3231,Z6940,Z3231,Z3231⟩⟩,⟨⟨Z689,(R Z4456 u96 96),Z689,Z689⟩,⟨(R Z1574 u27 27),(R Z5517 u96 96),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u112 Z2435 112),Z6370,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3456,Z7112,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3710,Z7589,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4745 u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1815,Z5672,Z1815,Z1815⟩,⟨Z2769,(R Z6702 u116 116),Z2769,Z2769⟩⟩,⟨⟨(R u7 Z337 7),(R Z3895 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),Z4969,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1992 7),Z5954,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z6856,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z549,Z4271,Z549,Z549⟩,⟨(R u91 Z1387 91),Z5306,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6182,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3319,(R Z6980 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z719 7),Z4508,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u64 Z1625 64),Z5562,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u121 Z2542 121),Z6424,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3505,Z7157,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,Z7295,(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z4582,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,(R Z5598 u96 96),Z1724,Z1724⟩,⟨Z2613,Z6500,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3775,Z7661,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,(R (R Z4813 u76 76) u96 96),Z1072,Z1072⟩,⟨Z1876,Z5731,Z1876,Z1876⟩,⟨Z2851,Z6738,Z2851,Z2851⟩⟩,⟨⟨(R u1 Z398 1),(R Z4020 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5034,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u57 Z2089 57),(R Z6012 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3058 121),Z6888,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z625,Z4399,Z625,Z625⟩,⟨(R (R Z1469 u30 30) u61 61),Z5361,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2336,Z6252,Z2336,Z2336⟩,⟨Z3380,Z7038,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,(R Z7378 u104 104),(R u65 Z33 65)⟩,⟨(R u84 Z904 84),Z4643,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1753,(R Z5619 u96 96),Z1753,Z1753⟩,⟨(R Z2660 u116 116),Z6592,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z295,Z3806,(R Z7749 u104 104),Z295⟩,⟨Z1106,(R Z4847 u76 76),Z1106,Z1106⟩,⟨Z1920,Z5788,Z1920,Z1920⟩,⟨Z2869,Z6783,Z2869,Z2869⟩⟩,⟨⟨Z456,Z4102,Z456,Z456⟩,⟨Z1290,(R Z5236 u96 96),Z1290,Z1290⟩,⟨(R (R Z2160 u44 44) u58 58),Z6076,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3204 126),Z6917,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4436 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1535 126),Z5407,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2394 126),Z6316,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3437,(R Z7077 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3674,(R Z7529 u116 116),(R u65 Z65 65)⟩,⟨(R u91 Z961 91),Z4707,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1787,(R Z5646 u96 96),Z1787,Z1787⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6648 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z3858,(R Z7824 u104 104),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R Z4897 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1971 u104 104),Z5834,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2950 121),Z6823,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z492 u76 76),Z4235,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u91 Z1369 91),Z5267,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u108 Z2219 108),Z6136,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3256,Z6953,Z3256,Z3256⟩⟩,⟨⟨Z695,(R Z4466 u96 96),Z695,Z695⟩,⟨(R u91 Z1590 91),Z5523,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 (R u108 Z2481 108) 112),(R Z6384 u104 104),(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,⟨Z3471,(R Z7132 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3716,Z7594,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4771 u76 76) u96 96),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1819,Z5678,Z1819,Z1819⟩,⟨(R u126 Z2803 126),(R Z6712 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z3974 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R Z4981 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1997 7),Z5968,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6861 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z557,Z4284,Z557,Z557⟩,⟨(R u91 Z1391 91),(R Z5327 u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6194,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3326,Z6993,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z725 7),Z4530,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z5575,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),(R Z6432 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3524,(R Z7170 u116 116),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,Z7309,(R u65 Z21 65)⟩,⟨Z859,Z4602,Z859,Z859⟩,⟨Z1734,(R Z5603 u96 96),Z1734,Z1734⟩,⟨Z2623,Z6524,Z2623,Z2623⟩⟩,⟨⟨Z267,Z3782,(R Z7673 u104 104),Z267⟩,⟨Z1076,(R (R Z4827 u76 76) u96 96),Z1076,Z1076⟩,⟨Z1894,Z5745,Z1894,Z1894⟩,⟨(R u120 Z2855 120),Z6745,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4036 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1245 57),Z5046,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2115 121),Z6026,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z3078 64),Z6892,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z644,Z4415,Z644,Z644⟩,⟨Z1475,Z5372,Z1475,Z1475⟩,⟨Z2345,Z6268,Z2345,Z2345⟩,⟨Z3386,Z7056,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,Z7428,(R u1 Z37 1)⟩,⟨Z915,Z4648,Z915,Z915⟩,⟨Z1757,(R Z5624 u96 96),Z1757,Z1757⟩,⟨(R Z2664 u116 116),Z6602,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3821,(R Z7754 u104 104),(R u7 Z302 7)⟩,⟨Z1110,(R Z4862 u76 76),Z1110,Z1110⟩,⟨Z1924,Z5805,Z1924,Z1924⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6794,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨Z472,Z4115,Z472,Z472⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5241 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2166 108),(R Z6094 u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3208 126),Z6921,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z679,(R Z4446 u96 96),Z679,Z679⟩,⟨(R u126 Z1546 126),Z5414,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2425 u48 48),(R Z6330 u104 104),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3445,Z7086,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,Z7545,(R u65 Z69 65)⟩,⟨(R u84 Z1001 84),Z4716,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1794,Z5654,Z1794,Z1794⟩,⟨Z2749,Z6664,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z326 71),Z3862,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),Z4936,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1975,Z5856,Z1975,Z1975⟩,⟨(R u121 Z2954 121),Z6828,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z515,Z4247,Z515,Z515⟩,⟨(R u91 Z1375 91),Z5281,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u108 Z2223 108),(R Z6152 u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3260 u128 128),Z6965,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z702,Z4472,Z702,Z702⟩,⟨(R (R Z1603 u79 79) u96 96),Z5528,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2507,Z6398,Z2507,Z2507⟩,⟨Z3488,Z7145,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3733,(R Z7613 u104 104),(R Z164 u20 20)⟩,⟨Z1032,(R Z4785 u76 76),Z1032,Z1032⟩,⟨Z1825,Z5694,Z1825,Z1825⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6720,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z3988 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R Z4987 u96 96),Z1182,Z1182⟩,⟨(R u71 Z2021 71),Z5978,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3019 57),(R Z6867 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z569 u44 44),Z4296,(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1406,(R Z5341 u96 96),Z1406,Z1406⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6212,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3341,(R Z6999 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R Z780 u48 48),Z4536,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u65 Z1692 65),Z5582,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z6446,Z2576,Z2576⟩,⟨Z3533,Z7192,Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41969 ok41969)
