import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s32986 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506539) (lf 90117) (lf 90117)) (node (lf 1351106279510458404) (lf 125356540198966) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886871749) (lf 8634031101774372962380) (lf 130305886871749) (lf 130305886871749)) (node (lf 129758144315562) (lf 6789149493632830849036) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 221195) (lf 15436177510) (lf 221195) (lf 221195)) (node (lf 12282388643) (lf 94562832351276) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522515988) (lf 1103464382010146836) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121147479) (lf 8191327228716233981974) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295670933) (lf 116553870278667) (lf 14295670933) (lf 14295670933)) (node (lf 105016045559979) (lf 8634112153373526245428) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610379350171) (lf 1103496270263746616) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178773) (lf 8560262121186212380714) (lf 3178773) (lf 3178773))) (node (node (lf 12013838499) (lf 1116991671687872540) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 954875276826345536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474425509) (lf 7969741112153366380552) (lf 128108474425509) (lf 128108474425509)) (lf 3195205))) (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 14362001472) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 9150639019429028773972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856897071) (lf 7453376395475658784780) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 918828891447050372) (lf 963864887317676076) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759956) (lf 8412634126500250615852) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775720983) (lf 1103483073842315286) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121032761) (lf 6789149506826970382372) (lf 8121032761) (lf 8121032761))) (node (node (lf 10134659209) (lf 963886877550231636) (lf 10134659209) (lf 10134659209)) (node (lf 35738356244511) (lf 1053942375476953142) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826911) (lf 1103503967784779846) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 7674728341350577111096) (lf 3490077) (lf 3490077))) (node (node (lf 99517413499013) (lf 112155286896668) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 1035945568885194816) (lf 44535120453641) (lf 44535120453641)) (node (lf 108203214782563847118798918) (lf 7305793433487435923464) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391821))) (node (node (node (lf 1409392645) (lf 102258473926667) (lf 1409392645) (lf 1409392645)) (node (lf 4228243495) (lf 116561923440716) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 9150666050922397696102) (lf 14966972619) (lf 14966972619)) (node (lf 132507057856689) (lf 7305793440084505690132) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1695919) (lf 1035926877187244043) (lf 1695919) (lf 1695919)) (node (lf 105015642841255) (lf 8633913994989921583156) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804116066455) (lf 1103490771363348516) (lf 135804116066455) (lf 135804116066455)) (node (lf 2015422) (lf 8560181053094384680996) (lf 2015422) (lf 2015422))) (node (node (lf 1777849) (lf 1035947767908483083) (lf 1777849) (lf 1777849)) (node (lf 14161584323) (lf 954865381221597242) (lf 14161584323) (lf 14161584323)) (node (lf 14967054545) (lf 6272523563778688778248) (lf 14967054545) (lf 14967054545)) (node (lf 3440941) (lf 7969885257028256448574) (lf 3440941) (lf 3440941))) (node (node (lf 127005338427555) (lf 1053968763756265500) (lf 127005338427555) (lf 127005338427555)) (node (lf 50033081294923) (lf 1117021358502264896) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500755045) (lf 5682263784414951669772) (lf 66527500755045) (lf 66527500755045)) (lf 3359063))) (node (node (node (lf 188423) (lf 12214255627) (lf 188423) (lf 188423)) (node (lf 132503030849709) (lf 136354072559706) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107603027) (lf 1103509461182251016) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 7305658333195195957270) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 112155286831115) (lf 10403111059) (lf 10403111059)) (node (lf 66524816023605) (lf 1026919677798449204) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564384981) (lf 1103483075184492586) (lf 14564384981) (lf 14564384981)) (node (lf 3178761) (lf 8560172046994641551398) (lf 3178761) (lf 3178761))) (node (node (lf 156132597514260) (lf 1117021359777448042) (lf 156132597514260) (lf 156132597514260)) (node (lf 117111747289283) (lf 7896161328929044070458) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 7969669054559328321544) (lf 15369789603) (lf 15369789603)) (node (lf 3178809) (lf 8560199086184591867974) (lf 3178809) (lf 3178809))) (node (node (lf 129204227498147) (lf 100067638165556) (lf 129204227498147) (lf 129204227498147)) (node (lf 8043708269824413548682) (lf 1080981565829988424) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905372803301) (lf 6051225687487578062860) (lf 136905372803301) (lf 136905372803301)) (lf 3514795)))) (node (node (node (node (lf 155655) (lf 3260783) (lf 155655) (lf 155655)) (node (lf 97318390292645) (lf 12482773050) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 9150611993433217990732) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726117) (lf 7969759128750899150860) (lf 15906726117) (lf 15906726117))) (node (node (lf 1269899) (lf 16107266160) (lf 1269899) (lf 1269899)) (node (lf 6863008549520194945170) (lf 1026915279751872556) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510330785989) (lf 1103475377126588436) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986667575) (lf 6494019610548032061466) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447049751) (lf 128649974579211) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911211163) (lf 837769591081353270) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 134702523334712) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 8560118009296671146032) (lf 3211543) (lf 3211543))) (node (node (lf 15235080355) (lf 1116992771199516700) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044291) (lf 1053954470104891456) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229124) (lf 7305703361494888349704) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211591))) (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486564) (lf 15704342592) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6376005711) (lf 9150566962934502342742) (lf 6376005711) (lf 6376005711)) (node (lf 13503521126143398363182) (lf 909804097925365772) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 385041) (lf 1026915282369413164) (lf 385041) (lf 385041)) (node (lf 31339772796967) (lf 8634031084182186917932) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 1103500666028621846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121531563521933528) (lf 8560054952304818077732) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1777815) (lf 1080980467862077524) (lf 1777815) (lf 1777815)) (node (lf 11732412989545260630046) (lf 9150503894947532996662) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913148743045081579550) (lf 1103503968053215306) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162407) (lf 8191246182614638837816) (lf 3162407) (lf 3162407))) (node (node (lf 810742502000967812) (lf 131948912115740) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933703852101) (lf 1035947767908483136) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805324288199) (lf 7453376393276635529224) (lf 135805324288199) (lf 135805324288199)) (lf 3539277))) (node (node (node (lf 9463472261) (lf 117656804573212) (lf 9463472261) (lf 9463472261)) (node (lf 11879702695) (lf 136353133035596) (lf 11879702695) (lf 11879702695)) (node (lf 62127843385361) (lf 1103466580228128776) (lf 62127843385361) (lf 62127843385361)) (node (lf 132506990739632) (lf 7969885233938512265236) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 5435957261) (lf 102258876825611) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322663) (lf 954862082686713908) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076770979996205891734) (lf 1103503965503078436) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 991345) (lf 6789194543922755797030) (lf 991345) (lf 991345))) (node (node (lf 50031738724379) (lf 1117012562409111563) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 1116994970222854202) (lf 15235342531) (lf 15235342531)) (node (lf 1810649) (lf 7969624018563054534664) (lf 1810649) (lf 1810649)) (node (lf 3178801) (lf 8560181070686570725444) (lf 3178801) (lf 3178801))) (node (node (lf 1035923583015338118) (lf 98967589650476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 1026932871938015304) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500755017) (lf 6493920523659648335884) (lf 66527500755017) (lf 66527500755017)) (lf 3277145))) (node (node (node (lf 1237127) (lf 1138752) (lf 1237127) (lf 1237127)) (node (lf 16107577518) (lf 131956831289446) (lf 16107577518) (lf 16107577518)) (node (lf 14295916739) (lf 1103466580496564236) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 7231952421693516349462) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 117657073008704) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297269) (lf 1116991671688036404) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711885013) (lf 1103500667370799146) (lf 16711885013) (lf 16711885013)) (node (lf 3293449) (lf 7969930279830390702118) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 589852) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 9150620990736868098106) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442819) (lf 7674539163777948139528) (lf 15772442819) (lf 15772442819)) (node (lf 3440955) (lf 8560262136579375169606) (lf 3440955) (lf 3440955))) (node (node (lf 129205167055019) (lf 116560312827956) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 1080983764853276744) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355080093924) (lf 7453178237092054122508) (lf 136355080093924) (lf 136355080093924)) (lf 3457381)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 103915460059301) (lf 125356808634426) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323533) (lf 9150666036628746534988) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177933) (lf 7969786150348663422988) (lf 16175177933) (lf 16175177933))) (node (node (lf 42334217805837) (lf 94562295316491) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387139475112869908) (lf 1116987273641459756) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 121510330671253) (lf 1103490770289606676) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130743) (lf 8191183115727181119514) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777044239291965446) (lf 136348770959432) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 846779546229620890) (lf 954863182198341686) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 990912328639266970) (lf 1103492972534120516) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326231) (lf 7674737344151785357360) (lf 3326231) (lf 3326231))) (node (node (lf 1351717) (lf 112155286831132) (lf 1351717) (lf 1351717)) (node (lf 1035945575865442438) (lf 981901273039798336) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9003074085041038983332) (lf 7453313342881852227592) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342663))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488437388) (lf 14227767368) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731147) (lf 9150666042126304673878) (lf 7449731147) (lf 7449731147)) (node (lf 62129856913457) (lf 7305586274501646270484) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 385055) (lf 1080958476085461003) (lf 385055) (lf 385055)) (node (lf 30239992635415) (lf 9150620983040286703660) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881991) (lf 1103483074110750746) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007261) (lf 7305739405685070168100) (lf 2007261) (lf 2007261))) (node (node (lf 1220745) (lf 1035945571099918422) (lf 1220745) (lf 1220745)) (node (lf 105015844192430) (lf 8486466144289054965814) (lf 105015844192430) (lf 105015844192430)) (node (lf 1827031) (lf 1103503968455868496) (lf 1827031) (lf 1827031)) (node (lf 3309863) (lf 7969930289725995352120) (lf 3309863) (lf 3309863))) (node (node (lf 8412526040113556504708) (lf 1026937269984591900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 1035953265466703936) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805189808295) (lf 8560181037701221892104) (lf 135805189808295) (lf 135805189808295)) (lf 3293521))) (node (node (node (lf 10000375941) (lf 136348502523932) (lf 10000375941) (lf 10000375941)) (node (lf 12819226791) (lf 119861129461846) (lf 12819226791) (lf 12819226791)) (node (lf 12396716465226540187664) (lf 1103483072902791176) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974947) (lf 7969930269934786052116) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 963872583899070522) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1035926877187342388) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 1103483074916057126) (lf 48934106603593) (lf 48934106603593)) (node (lf 3187075) (lf 7305739406784581795878) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 1080989262411497483) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412161093) (lf 981886979388538938) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 7305577260705321746440) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 7969930296323065118788) (lf 3375413) (lf 3375413))) (node (node (lf 1400875) (lf 11543314476) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 1117004865827602504) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 7305577262904345001996) (lf 66528037642313) (lf 66528037642313)) (lf 3440987))) (node (node (node (lf 1188959098322862084) (lf 13690830859) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3959857203) (lf 136355548954736) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 1103483073171226636) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 8191183113528157863958) (lf 1728691) (lf 1728691))) (node (node (lf 10182836931262867980292) (lf 125353654517824) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1531963) (lf 9150539922645040398388) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1103489672657010736) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 7969786166841337839658) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 16643981340) (lf 6375596055) (lf 6375596055)) (node (lf 954875284410613892) (lf 116553870278720) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731139264581) (lf 6789140484234552836104) (lf 57731139264581) (lf 57731139264581)) (node (lf 3162431) (lf 8560262142076933308496) (lf 3162431) (lf 3162431))) (node (node (lf 8633913991695816810634) (lf 128654940913716) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 42336231399437) (lf 1080989262411497544) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076604459) (lf 6272631652368769122316) (lf 61030076604459) (lf 61030076604459)) (lf 3457383)))) (node (node (node (node (lf 1106053) (lf 3473779) (lf 1106053) (lf 1106053)) (node (lf 103915728511141) (lf 136351925076026) (lf 103915728511141) (lf 103915728511141)) (node (lf 8117504253868195217548) (lf 8634103163766457532500) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 7674674273965792755724) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017453136196747268) (lf 918828887084204043) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915996995749) (lf 1026915279751938092) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002017000365523092) (lf 1103509461987557396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 7674737332057157451802) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 1053954470104891403) (lf 14429905047) (lf 14429905047)) (node (lf 12685058221) (lf 1080963973643763766) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 1103509465208782916) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 7969930285327948841008) (lf 3277083) (lf 3277083))) (node (node (lf 10773132750418740527108) (lf 126450682822684) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259987013) (lf 1080980466318344256) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273252903) (lf 8560117987306438590472) (lf 57731273252903) (lf 57731273252903)) (lf 3244363))) (node (node (node (lf 872488965) (lf 117656804573195) (lf 872488965) (lf 872488965)) (node (lf 7449485359) (lf 15435874376) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 9150621013826612281444) (lf 14027448523) (lf 14027448523)) (node (lf 7584161873) (lf 7305739396888977145876) (lf 7584161873) (lf 7584161873))) (node (node (lf 1433739) (lf 98960341893131) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 8855256909476329340980) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631495) (lf 1103478676735262756) (lf 122609976631495) (lf 122609976631495)) (node (lf 1810621) (lf 7453367401470543560740) (lf 1810621) (lf 1810621))) (node (node (lf 14563844233) (lf 1117010364392734806) (lf 14563844233) (lf 14563844233)) (node (lf 5033730115) (lf 9150639002936354357302) (lf 5033730115) (lf 5033730115)) (node (lf 14967038159) (lf 1103509466953613406) (lf 14967038159) (lf 14967038159)) (node (lf 3244331) (lf 8560262128882793775160) (lf 3244331) (lf 3244331))) (node (node (lf 10847144907794593103878) (lf 1117010363385823260) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 1053968763756265536) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108013067185733798) (lf 8191327221019652587528) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3424597))) (node (node (node (lf 13221666949) (lf 11543863340) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446929) (lf 125358956118106) (lf 62126769446929) (lf 62126769446929)) (node (lf 16174948557) (lf 1103492968507588616) (lf 16174948557) (lf 16174948557)) (node (lf 811059) (lf 6789095455934860443670) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 1116994971229945914) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 918833285130944564) (lf 1515577) (lf 1515577)) (node (lf 1549287205854937160) (lf 1103500667102363686) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3285391) (lf 8191183122324250886182) (lf 3285391) (lf 3285391))) (node (node (lf 119857170497674) (lf 1080990361923141643) (lf 119857170497674) (lf 119857170497674)) (node (lf 97926090784102505085681668) (lf 1080966172667084858) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181492323) (lf 8559955857719852957704) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 8560289157077627813956) (lf 3506485) (lf 3506485))) (node (node (lf 90068884532267569981440010) (lf 119858310889516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314784459) (lf 1080980466318344264) (lf 129207314784459) (lf 129207314784459)) (node (lf 13282196226605860028488) (lf 8191020978444014092300) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3277151))) (node (node (node (lf 1188989885118226438) (lf 14362435670) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12550840499) (lf 819749694476828716) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 1103496267310956556) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 7674737329858134196246) (lf 2007253) (lf 2007253))) (node (node (lf 14295408787) (lf 128652189450304) (lf 14295408787) (lf 14295408787)) (node (lf 1414164371814629418) (lf 8412697181293080428596) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224209946) (lf 1103486374658949176) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244303) (lf 7453376411968333201450) (lf 3244303) (lf 3244303))) (node (node (lf 2885984291) (lf 1116987273641295900) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276964839556) (lf 126450682888256) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13134550210374361710628) (lf 7969732104954111623176) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3309887)) (node (node (lf 26941055131685) (lf 12214337590) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495237412451287052) (lf 1117019159478976584) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1630361895557480490) (lf 7674584201973245181964) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3342697))))) (node (node (node (node (node (lf 155653) (lf 3539307) (lf 155653) (lf 155653)) (node (lf 1351106279510458380) (lf 128655075131446) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 112713566560397) (lf 8855392030659290234956) (lf 112713566560397) (lf 112713566560397)) (node (lf 1062978719843958954) (lf 7305658327697637818380) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 352267) (lf 15704580202) (lf 352267) (lf 352267)) (node (lf 12282388627) (lf 918828887084367916) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 1103466581033435156) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147447) (lf 8560262110191096102934) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283269) (lf 119856096297032) (lf 117110136283269) (lf 117110136283269)) (node (lf 105016045559963) (lf 9150620987438333214772) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733373595) (lf 1103500668310323256) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195157) (lf 7231952435987167510576) (lf 3195157) (lf 3195157))) (node (node (lf 15235063971) (lf 100059853537308) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 963882476215304256) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 125909316706469) (lf 6494019600652427411464) (lf 125909316706469) (lf 125909316706469)) (lf 3227973))) (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 14630469696) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 9150666041026793046100) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666995246) (lf 7674737324360576057356) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112161729912970) (lf 963864887586111532) (lf 112161729912970) (lf 112161729912970)) (node (lf 9002839869819446395028) (lf 8633995055385167888428) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1103489670912180246) (lf 48934106488855) (lf 48934106488855)) (node (lf 66527500640313) (lf 7305658340891777351716) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563860629) (lf 981901276059746388) (lf 14563860629) (lf 14563860629)) (node (lf 34638576148511) (lf 1080963973643829302) (lf 34638576148511) (lf 34638576148511)) (node (lf 52232909938767) (lf 1103509465343000646) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522845) (lf 7969876246530466807864) (lf 3522845) (lf 3522845))) (node (node (lf 125906229502117) (lf 119852807815196) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745223) (lf 1080981565829988416) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214755541699262988326) (lf 7674728314962298044424) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3440973))) (node (node (node (lf 4630618117) (lf 9328656412) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 117661435084876) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 9150666053121420951658) (lf 14966972615) (lf 14966972615)) (node (lf 132507057660081) (lf 7969876226739257507860) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 113261375733894) (lf 1116991672695062580) (lf 113261375733894) (lf 113261375733894)) (node (lf 105015642841239) (lf 9150422829054728552500) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571270) (lf 1103492970386636836) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16510599358) (lf 7969930278730879074340) (lf 16510599358) (lf 16510599358))) (node (node (lf 14564139145) (lf 1053962166686400523) (lf 14564139145) (lf 14564139145)) (node (lf 15235326147) (lf 963872580610555962) (lf 15235326147) (lf 15235326147)) (node (lf 1827033) (lf 6493884492663606050824) (lf 1827033) (lf 1827033)) (node (lf 3457325) (lf 7674737355146901635140) (lf 3457325) (lf 3457325))) (node (node (lf 127005875298467) (lf 1117019159478976540) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 1117024657037197376) (lf 58829979623499) (lf 58829979623499)) (node (lf 57731273498697) (lf 6051198665889813790732) (lf 57731273498697) (lf 57731273498697)) (lf 3424599))) (node (node (node (lf 319495) (lf 12482723851) (lf 319495) (lf 319495)) (node (lf 11879694508) (lf 126459138850916) (lf 11879694508) (lf 11879694508)) (node (lf 6107619411) (lf 134699302109192) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 7969741119849947774998) (lf 2007251) (lf 2007251))) (node (node (lf 12013723795) (lf 112159514787904) (lf 12013723795) (lf 12013723795)) (node (lf 1405189058262908980) (lf 1035926877187407924) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 16711885015) (lf 1103489672254357546) (lf 16711885015) (lf 16711885015)) (node (lf 3211529) (lf 7674737338654227218470) (lf 3211529) (lf 3211529))) (node (node (lf 156132597514252) (lf 11543085084) (lf 156132597514252) (lf 156132597514252)) (node (lf 125907840311491) (lf 9150539925943575281722) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772475619) (lf 8191029983444245594120) (lf 15772475619) (lf 15772475619)) (node (lf 3277113) (lf 7969930297422576746566) (lf 3277113) (lf 3277113))) (node (node (lf 129205167038635) (lf 12080119860) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634004080183119200394) (lf 1117010363385823304) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117024664621465828) (lf 6125012663782550487052) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375461)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 103915728511147) (lf 12482838586) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323589) (lf 8634112166567665778764) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726093) (lf 8560054939110678544396) (lf 15906726093) (lf 15906726093))) (node (node (lf 1400971) (lf 16644104312) (lf 1400971) (lf 1400971)) (node (lf 1482805) (lf 1035922479140831276) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 1103483073708097556) (lf 117112149942421) (lf 117112149942421)) (node (lf 2040055) (lf 7305703371390492999706) (lf 2040055) (lf 2040055))) (node (node (lf 10256632915856606773254) (lf 128652189450312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 102816351084699) (lf 9150422830154240180278) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253867210) (lf 1103500668712976446) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227927) (lf 7305766433879904206896) (lf 3227927) (lf 3227927))) (node (node (lf 12013887651) (lf 102258876825628) (lf 12013887651) (lf 12013887651)) (node (lf 963883583311200390) (lf 1080976068271767616) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9003074085041039229092) (lf 7969786148149640167432) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227975))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 8707655931444491223180) (lf 16107044928) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449747535) (lf 9150611998930776129622) (lf 7449747535) (lf 7449747535)) (node (lf 13503516619794991923246) (lf 7969930265536739541004) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647185) (lf 1035922479140667403) (lf 647185) (lf 647185)) (node (lf 34638441930791) (lf 9150539918246993887276) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511405016791359471638) (lf 1103509462121775126) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1121531563521933496) (lf 7305703376888051138596) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416376969) (lf 1117009264881107028) (lf 12416376969) (lf 12416376969)) (node (lf 12819325111) (lf 8043735279319965663286) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 1103509465611436106) (lf 14967070935) (lf 14967070935)) (node (lf 3211559) (lf 8560181064089500958776) (lf 3211559) (lf 3211559))) (node (node (lf 1026919682631049378) (lf 136347495497756) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729796874309) (lf 1053962166686400576) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805324288167) (lf 7674737322161552801800) (lf 135805324288167) (lf 135805324288167)) (lf 3178833))) (node (node (node (lf 10000343173) (lf 119852807454731) (lf 10000343173) (lf 10000343173)) (node (lf 12819243183) (lf 125358553464916) (lf 12819243183) (lf 12819243183)) (node (lf 12396576851988690042896) (lf 1103472077786349576) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132506990543024) (lf 8191246162823429537812) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 3288473609) (lf 102263910039610) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322647) (lf 963869282075672628) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061472918) (lf 1103509463061299236) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 991297) (lf 7305703377987562766374) (lf 991297) (lf 991297))) (node (node (lf 50029859659795) (lf 1117012563684425818) (lf 50029859659795) (lf 50029859659795)) (node (lf 14161633475) (lf 918836583665827898) (lf 14161633475) (lf 14161633475)) (node (lf 1810641) (lf 5534689829625983565832) (lf 1810641) (lf 1810641)) (node (lf 3211569) (lf 891820485741428804) (lf 3211569) (lf 3211569))) (node (node (lf 1035927981061849222) (lf 100067101294636) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385855918090) (lf 1035940071326974024) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66528037642341) (lf 6789068428839538032652) (lf 66528037642341) (lf 66528037642341)) (lf 3342681))) (node (node (node (lf 1368199) (lf 1105992) (lf 1368199) (lf 1368199)) (node (lf 16107577516) (lf 136354877866086) (lf 16107577516) (lf 16107577516)) (node (lf 14295916691) (lf 1103472078054785036) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 7305739397988488773654) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 119852807749643) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 8633995059783214399540) (lf 16711622839) (lf 16711622839)) (node (lf 1777877) (lf 1103509463463952426) (lf 1777877) (lf 1777877)) (node (lf 3326217) (lf 8191327237512327004198) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 14362001436) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 9150639005135377612858) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442787) (lf 7969687068957837836296) (lf 15772442787) (lf 15772442787)) (node (lf 3473723) (lf 8560289158177139441734) (lf 3473723) (lf 3473723))) (node (node (lf 129205167022243) (lf 117659824472116) (lf 129205167022243) (lf 129205167022243)) (node (lf 1679437) (lf 1117012562409111624) (lf 1679437) (lf 1679437)) (node (lf 136355549880550) (lf 8559982881516640485388) (lf 136355549880550) (lf 136355549880550)) (lf 3506533)))) (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 126456320278586) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 8412679184486756958292) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177901) (lf 8560081960708442816524) (lf 16175177901) (lf 16175177901))) (node (node (lf 80999653353768227677749252) (lf 94567328645164) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387137825643986964) (lf 954857684640268332) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002018649834406084) (lf 1103492969312894996) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023655) (lf 8560117997202043240474) (lf 2023655) (lf 2023655))) (node (node (lf 84023517546408279781031942) (lf 954875276826345483) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855786745484361882) (lf 963870381587300406) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999919527894007962) (lf 1103496271069052996) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162395) (lf 7969885249331675054128) (lf 3162395) (lf 3162395))) (node (node (lf 55528894275619) (lf 116553870213148) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466157489704943750) (lf 1026937269984591936) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 7674674271766769500168) (lf 1892455) (lf 1892455)) (lf 3408201))) (node (node (node (lf 1597603) (lf 1105931) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 14362001480) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 9150612001129799385178) (lf 6375989319) (lf 6375989319)) (node (lf 7584211025) (lf 7969669061156398088212) (lf 7584211025) (lf 7584211025))) (node (node (lf 647199) (lf 1116987273641295883) (lf 647199) (lf 647199)) (node (lf 34638307581975) (lf 9150638997438796218412) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881943) (lf 1103489671180615706) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007229) (lf 8560118002699601379364) (lf 2007229) (lf 2007229))) (node (node (lf 1515669) (lf 1035945568885194763) (lf 1515669) (lf 1515669)) (node (lf 35738356228145) (lf 9150548930943806783542) (lf 35738356228145) (lf 35738356228145)) (node (lf 1827023) (lf 1103509466014089296) (lf 1827023) (lf 1827023)) (node (lf 3326247) (lf 8191291218610912624696) (lf 3326247) (lf 3326247))) (node (node (lf 1026919682631049348) (lf 1035944469373550620) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259970569) (lf 1053967664244621376) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108013067185963206) (lf 7969903241739952013320) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3342673))) (node (node (node (lf 11074117765) (lf 136347495137291) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 128657222615126) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 1103486371437723656) (lf 14027448525) (lf 14027448525)) (node (lf 974931) (lf 8191291198819703324692) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 981886979388424203) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 1053941275965259828) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882133) (lf 1103489671985922086) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195139) (lf 7453313359374526644262) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 1117018059967332363) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 1026922976333332538) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 7674512142180183867400) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 8560226106682844512324) (lf 3391797) (lf 3391797))) (node (node (lf 58827831877675) (lf 112161729380396) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206509478091) (lf 963886874261880904) (lf 129206509478091) (lf 129206509478091)) (node (lf 108807751488355205487820872) (lf 7453151215494289850380) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3473755))) (node (node (node (lf 9740205138888510980100) (lf 14228185172) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3557187619) (lf 810742495222071340) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 1103489670241091596) (lf 14698569923) (lf 14698569923)) (node (lf 1108019663920054450) (lf 7305793441184017317910) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10182981046450943836164) (lf 126450682822667) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638576115739) (lf 8412679166894570913844) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 1103490772168654896) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 8560081977201117233194) (lf 3326221) (lf 3326221))) (node (node (lf 6375858207) (lf 94562295316508) (lf 6375858207) (lf 6375858207)) (node (lf 1026932878448541828) (lf 117653516124224) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731139018789) (lf 7305649318299359805448) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211583) (lf 972891876104011856) (lf 3211583) (lf 3211583))) (node (node (lf 8633913990596238000266) (lf 131953475846196) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388872717) (lf 1117018059967332424) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545429098570) (lf 6789140486433576091660) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3178857)))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 589888) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 9150611997831264501844) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855504637150434525356) (lf 7969822179145682452492) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552835717) (lf 918828891312324652) (lf 112711552835717) (lf 112711552835717)) (node (lf 103916265447589) (lf 1116987273641525292) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834291348) (lf 1103472078725873686) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781943) (lf 7969885237237047148570) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782145171) (lf 1080976068271767563) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916332548268) (lf 1116992771199598646) (lf 103916332548268) (lf 103916332548268)) (node (lf 1810645) (lf 134703328641092) (lf 1810645) (lf 1810645)) (node (lf 3375389) (lf 8191327243009885143088) (lf 3375389) (lf 3375389))) (node (node (lf 10773348923200854310916) (lf 128649974513692) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 1117009263874179136) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808365607) (lf 828737105609293832) (lf 61029808365607) (lf 61029808365607)) (lf 3293515))) (node (node (node (lf 1409359877) (lf 126452897726475) (lf 1409359877) (lf 1409359877)) (node (lf 3154468903) (lf 15704342600) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 9150639028225121796196) (lf 14027448519) (lf 14027448519)) (node (lf 62129454063665) (lf 7674674278363839266836) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695883) (lf 98965375156276) (lf 1695883) (lf 1695883)) (node (lf 135802505339063) (lf 9150404814656219037748) (lf 135802505339063) (lf 135802505339063)) (node (lf 118211661586583) (lf 1103483074781839396) (lf 118211661586583) (lf 118211661586583)) (node (lf 134156258083004) (lf 7453376408669798318116) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 14564139157) (lf 1117010363385823243) (lf 14564139157) (lf 14564139157)) (node (lf 5033746499) (lf 9150666024534118629430) (lf 5033746499) (lf 5033746499)) (node (lf 14967087321) (lf 134705744560232) (lf 14967087321) (lf 14967087321)) (node (lf 3309867) (lf 1044936276002537528) (lf 3309867) (lf 3309867))) (node (node (lf 10847144912192639614982) (lf 1117012562409111580) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745161) (lf 1080990361923141696) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108012517094375590) (lf 8560262102494514708488) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3473749))) (node (node (node (lf 13221798021) (lf 12080701492) (lf 13221798021) (lf 13221798021)) (node (lf 11215908654132681342992) (lf 126458467762266) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 131955422773452) (lf 1103496267042521096) (lf 131955422773452) (lf 131955422773452)) (node (lf 679987) (lf 7305649325995941199894) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 1116994971498381370) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558581) (lf 954862082686779444) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691900403601495457864) (lf 1103509463195516966) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3318163) (lf 8560118003799113007142) (lf 3318163) (lf 3318163))) (node (node (lf 119859250946186) (lf 1117019159478976523) (lf 119859250946186) (lf 119859250946186)) (node (lf 97926681079912863791333380) (lf 1116994970222919738) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 6789077433839769534472) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 1044942873072304196) (lf 3522869) (lf 3522869))) (node (node (lf 102816082665643) (lf 128654404042796) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416439491) (lf 1117009263874179144) (lf 120410416439491) (lf 120410416439491)) (node (lf 132506789404901) (lf 8559955859918876213260) (lf 132506789404901) (lf 132506789404901)) (lf 3293535))) (node (node (node (lf 9195012228) (lf 14630838362) (lf 9195012228) (lf 9195012228)) (node (lf 12148170915) (lf 7896026213243641315372) (lf 12148170915) (lf 12148170915)) (node (lf 46734814781461) (lf 1103503963892465676) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007221) (lf 7969885235038023893014) (lf 2007221) (lf 2007221))) (node (node (lf 117110136283283) (lf 131950724382784) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414164371814629402) (lf 9150566944242804670516) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558295504352788506) (lf 1103489673193881656) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260687) (lf 7969885246033140170794) (lf 3260687) (lf 3260687))) (node (node (lf 2886000675) (lf 98960341893148) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 128649974579264) (lf 1630279) (lf 1630279)) (node (lf 1603336999258325028) (lf 6789149491433807593480) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3350935)) (node (node (lf 26941055131661) (lf 12214403126) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 1080992560946430024) (lf 114912724082885) (lf 114912724082885)) (node (lf 129207851638955) (lf 7969732107153134878732) (lf 129207851638955) (lf 129207851638955)) (lf 3359083))))) (node (node (node (node (node (lf 286725) (lf 3162479) (lf 286725) (lf 286725)) (node (lf 1351104630041640972) (lf 131953610063926) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121509793849485) (lf 9150539935839179931724) (lf 121509793849485) (lf 121509793849485)) (node (lf 129207784521898) (lf 7305676342096147333132) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 614411) (lf 15704612970) (lf 614411) (lf 614411)) (node (lf 12550824099) (lf 954857684640202796) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522401300) (lf 1103472078591655956) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986798679) (lf 7305649328194964455450) (lf 7986798679) (lf 7986798679))) (node (node (lf 954862087049461892) (lf 125351037042699) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911276715) (lf 9150639001836842729524) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066955) (lf 1103503966845255736) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227925) (lf 7305739412282139934768) (lf 3227925) (lf 3227925))) (node (node (lf 11476983971) (lf 954863182198259740) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 1026932871938015296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307766132933) (lf 7305676339897124077576) (lf 130307766132933) (lf 130307766132933)) (lf 3342661))) (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 15301640256) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 8486484176279750525014) (lf 5436465227) (lf 5436465227)) (node (lf 110620845065368920025317422) (lf 7969885229540465754124) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 139275) (lf 981879286095626284) (lf 139275) (lf 139275)) (node (lf 9002857884217955877012) (lf 9150503889449974857772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641372183) (lf 1103490770423824406) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543862660726840) (lf 7305676355290286866468) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1237129) (lf 981901273039798283) (lf 1237129) (lf 1237129)) (node (lf 11732417495893935505438) (lf 1116992771199664182) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12913148743045081579550) (lf 134703462858822) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178789) (lf 7674737348549831868472) (lf 3178789) (lf 3178789))) (node (node (lf 125905692565637) (lf 125351037042716) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 1117010363385823296) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608643271) (lf 7969876220142187741192) (lf 128108608643271) (lf 128108608643271)) (lf 3457357))) (node (node (node (lf 2483200005) (lf 9328721948) (lf 2483200005) (lf 2483200005)) (node (lf 7449600047) (lf 125358016593996) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 1103463281693196296) (lf 1712209) (lf 1712209)) (node (lf 132506789224625) (lf 8560172037099036901396) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1140957193) (lf 1116991672963498036) (lf 1140957193) (lf 1140957193)) (node (lf 100617327796375) (lf 98960878862388) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 1103496268921569316) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1818814) (lf 8191327236412815376420) (lf 1818814) (lf 1818814))) (node (node (lf 972878684649324680) (lf 1080983766665396314) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 13624729795) (lf 1026922976333267002) (lf 13624729795) (lf 13624729795)) (node (lf 1827025) (lf 6789032397843495747592) (lf 1827025) (lf 1827025)) (node (lf 3506477) (lf 7969885260326791331908) (lf 3506477) (lf 3506477))) (node (node (lf 127005875364007) (lf 1117021358502264860) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 954875276826345544) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642343) (lf 6124985642184786214924) (lf 66528037642343) (lf 66528037642343)) (lf 3178841))) (node (node (node (lf 581639) (lf 1105984) (lf 581639) (lf 581639)) (node (lf 131953275027628) (lf 131956697071716) (lf 131953275027628) (lf 131953275027628)) (node (lf 14430150867) (lf 1103463281961631756) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 7305703369191469744150) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 116557292929088) (lf 14161207443) (lf 14161207443)) (node (lf 1405189058732695606) (lf 1053941275965325364) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1777879) (lf 1103490771766001706) (lf 1777879) (lf 1777879)) (node (lf 3227913) (lf 7969885243834116915238) (lf 3227913) (lf 3227913))) (node (node (lf 1279038238836817932) (lf 12080021532) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182403) (lf 9150548933142830039098) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 6789095448238279049224) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 8560226107782356140102) (lf 3359035) (lf 3359035))) (node (node (lf 102816082649251) (lf 12080185396) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634058124478226456714) (lf 1026940568519524424) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1117024664621465828) (lf 6272586616372495335436) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3391845)))) (node (node (node (node (lf 286731) (lf 3309935) (lf 286731) (lf 286731)) (node (lf 97318390292621) (lf 117660227125306) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 9150621000632472748108) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726061) (lf 6789194529629104635916) (lf 15906726061) (lf 15906726061))) (node (node (lf 1663115) (lf 16644137080) (lf 1663115) (lf 1663115)) (node (lf 31339638464533) (lf 1053936877918748716) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237829) (lf 1103486372243030036) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130791) (lf 7305739400187512029210) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256777031044682629126) (lf 131948912115723) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855787295844221098) (lf 100060390490166) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253867162) (lf 134702925987902) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277079) (lf 7305793455477668479024) (lf 3277079) (lf 3277079))) (node (node (lf 15235113123) (lf 1116994970222805020) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 1117004865827602496) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9003056068993060733092) (lf 7231952413996934955016) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260743))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486540) (lf 16643981376) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214727) (lf 9150621006130030886998) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 8191327223218675843084) (lf 1974385) (lf 1974385))) (node (node (lf 385035) (lf 1053936877918584843) (lf 385035) (lf 385035)) (node (lf 34638441930775) (lf 9150548925446248644652) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110882003) (lf 134700241633302) (lf 122610110882003) (lf 122610110882003)) (node (lf 1121531563521802424) (lf 7969786163542802956324) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563860617) (lf 1117009263874179083) (lf 14563860617) (lf 14563860617)) (node (lf 12819325103) (lf 8634031089679745056822) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 134703731294282) (lf 14967070927) (lf 14967070927)) (node (lf 3227943) (lf 891813888671662136) (lf 3227943) (lf 3227943))) (node (node (lf 1026915284114751620) (lf 1053954470104891420) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 1080983764853276736) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608413863) (lf 7969885227341442498568) (lf 128108608413863) (lf 128108608413863)) (lf 3211601))) (node (node (node (lf 11074084997) (lf 126450682527755) (lf 11074084997) (lf 11074084997)) (node (lf 11745452199) (lf 131955623329876) (lf 11745452199) (lf 11745452199)) (node (lf 101553901283135817486237712) (lf 1103475376321282056) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132506722107568) (lf 8560181044298291658772) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 5435957257) (lf 102263910105146) (lf 5435957257) (lf 5435957257)) (node (lf 7010591510958326464662) (lf 981883680853590068) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 134701181157412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 925761) (lf 7010591501604692099110) (lf 925761) (lf 925761))) (node (node (lf 50031738740763) (lf 1035953265466703883) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 954865381221662778) (lf 15235375299) (lf 15235375299)) (node (lf 1777873) (lf 6789068426640514777096) (lf 1777873) (lf 1777873)) (node (lf 3244337) (lf 7674755369545411149892) (lf 3244337) (lf 3244337))) (node (node (lf 1035927981531652230) (lf 102266124582956) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385788735498) (lf 1053954470104891464) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454227529) (lf 7010429357724455305228) (lf 62129454227529) (lf 62129454227529)) (lf 3359067))) (node (node (node (lf 1630343) (lf 1138760) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 131957099724906) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 1103473177566429196) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 7674674279463350894614) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 119856096297024) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 9150503893848021368884) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 134701583810602) (lf 16711885013) (lf 16711885013)) (node (lf 3178765) (lf 8560262118987189125158) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 15301640220) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 9150666026733141884986) (lf 125908377182341) (lf 125908377182341)) (node (lf 8634112179769926238370) (lf 6272631650169745866760) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506491) (lf 8191327257303536304202) (lf 3506491) (lf 3506491))) (node (node (lf 6862972516324592599178) (lf 119858847760436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 1035953265466703944) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355549880548) (lf 693631315811188748) (lf 136355549880548) (lf 136355549880548)) (lf 3539301)))) (node (node (node (node (lf 548899) (lf 3391859) (lf 548899) (lf 548899)) (node (lf 130303739125925) (lf 128655343566906) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 9150548947436481200212) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 7305739392490930634764) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000833945388945089052676) (lf 94562832187403) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1387139475112755220) (lf 963864884029227052) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9003002018649834406036) (lf 1103496267847827476) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023639) (lf 7305793443383040573466) (lf 2023639) (lf 2023639))) (node (node (lf 12282159251) (lf 981896874993221643) (lf 12282159251) (lf 12282159251)) (node (lf 12685107381) (lf 1026920777310011446) (lf 12685107381) (lf 12685107381)) (node (lf 1810651) (lf 1103500669115629636) (lf 1810651) (lf 1810651)) (node (lf 3195163) (lf 8191246178216592326704) (lf 3195163) (lf 3195163))) (node (node (lf 55528894341157) (lf 117653516058652) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 1035944469373550656) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616135) (lf 7969822176946659196936) (lf 61029942616135) (lf 61029942616135)) (lf 3162443))) (node (node (node (lf 7158066364012550996100) (lf 100064618266635) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719403) (lf 14630469704) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 9150621008329054142554) (lf 7449731143) (lf 7449731143)) (node (lf 7584210993) (lf 6789149498030877360148) (lf 7584210993) (lf 7584210993))) (node (node (lf 647215) (lf 1116987274916986924) (lf 647215) (lf 647215)) (node (lf 93696104730989123407855654) (lf 9150666019036560490540) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 1103473179177041956) (lf 135804250415303) (lf 135804250415303)) (node (lf 1941725) (lf 828752498772082724) (lf 1941725) (lf 1941725))) (node (node (lf 1777813) (lf 1053959967663112203) (lf 1777813) (lf 1777813)) (node (lf 1597507) (lf 9150611981338590085174) (lf 1597507) (lf 1597507)) (node (lf 14967070935) (lf 134704133947472) (lf 14967070935) (lf 14967070935)) (node (lf 3162411) (lf 8560226100085774745656) (lf 3162411) (lf 3162411))) (node (node (lf 1368103) (lf 1053958868151468060) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 1080989262411497536) (lf 57730333810761) (lf 57730333810761)) (node (lf 1108013067185963174) (lf 7969930263337716285448) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3375445))) (node (node (node (lf 13221601413) (lf 136348770959388) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446957) (lf 131955757547606) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178595533) (lf 1103489669972656136) (lf 132505178595533) (lf 132505178595533)) (node (lf 974899) (lf 8191327227616722354196) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 1035930175722176523) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 1080962874132135988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882121) (lf 1103490771497566246) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227907) (lf 7674674288259443916838) (lf 3227907) (lf 3227907))) (node (node (lf 120409073868947) (lf 1117018061242564708) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042054213) (lf 1035930175722291258) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181475939) (lf 7969660047360073564168) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 8191327254005001420868) (lf 3424565) (lf 3424565))) (node (node (lf 90067113590792198824411146) (lf 116559775957036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410282221763) (lf 981901273039798344) (lf 120410282221763) (lf 120410282221763)) (node (lf 13282196222757368004680) (lf 7674512144379207122956) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3490139))) (node (node (node (lf 9740205138888510980100) (lf 14227767307) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959873587) (lf 8633886968994110799916) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 1103490769752735756) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 7969876227838769135638) (lf 2040053) (lf 2040053))) (node (node (lf 10182981059645083369476) (lf 126453166161984) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638576050203) (lf 8486466143189543338036) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275530) (lf 1103496269726875696) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162383) (lf 7453367404769078444074) (lf 3162383) (lf 3162383))) (node (node (lf 1335331) (lf 954857684640038940) (lf 1335331) (lf 1335331)) (node (lf 1026937276495052932) (lf 119852807815232) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1603338648727339076) (lf 7453223270889304653832) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244351) (lf 8560289168072744091736) (lf 3244351) (lf 3244351))) (node (node (lf 8633913991695749628042) (lf 136351522422836) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495239061920104516) (lf 1053968763756265544) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1630363545429098538) (lf 7305649320498383061004) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3228009)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 13690830912) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 8634112170965712289876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856929895) (lf 8560117989505461846028) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 94567463469188) (lf 954857688062918700) (lf 94567463469188) (lf 94567463469188)) (node (lf 103915996881045) (lf 7822338316140471222316) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 1103473178237517846) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 8560199061995336056858) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870385950048390) (lf 1117004865827602443) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 918834384642572342) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 1103496271203270726) (lf 1810637) (lf 1810637)) (node (lf 3440925) (lf 7305766438277950718008) (lf 3440925) (lf 3440925))) (node (node (lf 99517413499043) (lf 131948912050204) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933703852103) (lf 981902372551442496) (lf 48933703852103) (lf 48933703852103)) (node (lf 65428391780423) (lf 7305766411889671651336) (lf 65428391780423) (lf 65428391780423)) (lf 3342667))) (node (node (node (lf 2483101701) (lf 1105948) (lf 2483101701) (lf 2483101701)) (node (lf 4228243499) (lf 16107044936) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 9150666049822886068324) (lf 14966989007) (lf 14966989007)) (node (lf 7583965233) (lf 7969822183543728963604) (lf 7583965233) (lf 7583965233))) (node (node (lf 1433735) (lf 98965375221812) (lf 1433735) (lf 1433735)) (node (lf 101717107859607) (lf 837768491032854580) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 1103486373316771876) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577716415) (lf 7674737337554715590692) (lf 16577716415) (lf 16577716415))) (node (node (lf 1515657) (lf 1117010364661170262) (lf 1515657) (lf 1515657)) (node (lf 13356277955) (lf 102259413745722) (lf 13356277955) (lf 13356277955)) (node (lf 14967087313) (lf 5460866824533992112136) (lf 14967087313) (lf 14967087313)) (node (lf 3326251) (lf 7305793463174249873470) (lf 3326251) (lf 3326251))) (node (node (lf 10847144912193109417990) (lf 1053967664244621340) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99135754527527676485877828) (lf 1117019159478976576) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 972852293685411848) (lf 1908841) (lf 1908841)) (lf 3490133))) (node (node (node (lf 1105927) (lf 12080021515) (lf 1105927) (lf 1105927)) (node (lf 11216124826914795126800) (lf 128657491050586) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 1103500665089097736) (lf 1728595) (lf 1728595)) (node (lf 1666396739890462770) (lf 7969732112650693017622) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013707411) (lf 4832362507) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136309) (lf 963869282075738164) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549304248486510664) (lf 134701315375142) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3547567) (lf 828753598283710502) (lf 3547567) (lf 3547567))) (node (node (lf 981886983751221386) (lf 1080992560946429963) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 97926681115943859833552900) (lf 7822338323837052616762) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15772459235) (lf 7305586267904576503816) (lf 15772459235) (lf 15772459235)) (node (lf 3359031) (lf 7674755370644922777670) (lf 3359031) (lf 3359031))) (node (node (lf 129204361732267) (lf 131952938975276) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314800843) (lf 981902372551442504) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835916005) (lf 666609718046916620) (lf 136904835916005) (lf 136904835916005)) (lf 3318163))) (node (node (node (lf 1138699) (lf 15301640203) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 9150404810258172526636) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 1103509461450686476) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 8560181045397803286550) (lf 2023543) (lf 2023543))) (node (node (lf 12147925125) (lf 112155286896651) (lf 12147925125) (lf 12147925125)) (node (lf 1414162721943142426) (lf 8634103146174271488052) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12765570287405265141786) (lf 1103490772705525816) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293455) (lf 7674755355251759988778) (lf 3293455) (lf 3293455))) (node (node (lf 11208532131) (lf 954862082686615580) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 131948912115776) (lf 56630687899719) (lf 56630687899719)) (node (lf 1603338648727093284) (lf 7305658325498614562824) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3547567)) (node (node (lf 24741897609229) (lf 117659958689846) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 1117021358502264904) (lf 114912724082829) (lf 114912724082829)) (node (lf 129758144512202) (lf 8560027917512914272268) (lf 129758144512202) (lf 129758144512202)) (lf 3441003))))) (node (node (node (node (node (lf 548869) (lf 3244399) (lf 548869) (lf 548869)) (node (lf 1351106279510409228) (lf 136351656640566) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886871693) (lf 9150548943038434689100) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177963) (lf 7453250294686092181516) (lf 16175177963) (lf 16175177963))) (node (node (lf 1155211) (lf 16107044875) (lf 1155211) (lf 1155211)) (node (lf 12550824083) (lf 963864884029161516) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530437) (lf 1103473178103300116) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798647) (lf 6789149501329412243482) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 125353654517832) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 9150666023434607001652) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 1103509464403476536) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 7674674293757002055728) (lf 3162391) (lf 3162391))) (node (node (lf 12013854883) (lf 1053942375476805660) (lf 12013854883) (lf 12013854883)) (node (lf 127007486173379) (lf 1035940071326974016) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108474179749) (lf 6789194527430081380360) (lf 128108474179749) (lf 128108474179749)) (lf 3162439))) (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 6936768500368374268044) (lf 15435874368) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465223) (lf 8855419057754612645974) (lf 5436465223) (lf 5436465223)) (node (lf 13503521126143666798638) (lf 8191246158425383026700) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 253969) (lf 1026915282100977708) (lf 253969) (lf 253969)) (node (lf 1499191) (lf 7896161321232462676012) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 1103496267982045206) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136904835801273) (lf 7969759141945038684196) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1515671) (lf 1053958868151468043) (lf 1515671) (lf 1515671)) (node (lf 11732417495893667069982) (lf 8633995060882726027318) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1576312102153994270) (lf 1103496271471706186) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3195173) (lf 7969885253729721565240) (lf 3195173) (lf 3195173))) (node (node (lf 125906229436549) (lf 126450682888220) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 1026940568519524416) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608643239) (lf 8560172030501967134728) (lf 128108608643239) (lf 128108608643239)) (lf 3490125))) (node (node (node (lf 4630683653) (lf 116557292929052) (lf 4630683653) (lf 4630683653)) (node (lf 11879702699) (lf 131955086458956) (lf 11879702699) (lf 11879702699)) (node (lf 62127843418185) (lf 1103464381204840456) (lf 62127843418185) (lf 62127843418185)) (node (lf 132506990739664) (lf 7674737328758622568468) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 3288473613) (lf 981884780365135883) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 918833285130879028) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 1103500666968145956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16510599358) (lf 6789167522324991524902) (lf 16510599358) (lf 16510599358))) (node (node (lf 1269787) (lf 1117012563415990362) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 1080966172667019322) (lf 14161600707) (lf 14161600707)) (node (lf 14832836817) (lf 7305541231908302716936) (lf 14832836817) (lf 14832836817)) (node (lf 3522861) (lf 8191246189211708604484) (lf 3522861) (lf 3522861))) (node (node (lf 819750800901554310) (lf 1117024657037197340) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 981896874993221704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454243913) (lf 6272559594774731063308) (lf 62129454243913) (lf 62129454243913)) (lf 3227993))) (node (node (node (lf 1122439) (lf 524299) (lf 1122439) (lf 1122439)) (node (lf 131953275027628) (lf 136354743648356) (lf 131953275027628) (lf 131953275027628)) (node (lf 14698586323) (lf 1103464381473275916) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 7969786155846221561878) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 117656804573248) (lf 12013756563) (lf 12013756563)) (node (lf 12416639157) (lf 1080962874132201524) (lf 12416639157) (lf 12416639157)) (node (lf 16711885015) (lf 1103496269324222506) (lf 16711885015) (lf 16711885015)) (node (lf 3260681) (lf 8560181054193896308774) (lf 3260681) (lf 3260681))) (node (node (lf 156132597465100) (lf 524316) (lf 156132597465100) (lf 156132597465100)) (node (lf 125908377247941) (lf 9150611983537613340730) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 7305604282303086018568) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 8191327255104513048646) (lf 3391803) (lf 3391803))) (node (node (lf 129204361715875) (lf 112162266251316) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634058123378647646346) (lf 1035947767908483144) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131957033582820) (lf 7305604284502109274124) (lf 131957033582820) (lf 131957033582820)) (lf 3424613)))) (node (node (node (node (lf 548875) (lf 3342703) (lf 548875) (lf 548875)) (node (lf 130304007577771) (lf 119859250413626) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301325) (lf 9150639015030982262860) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177957) (lf 7305703363693911605260) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155085) (lf 837764098019508268) (lf 1155085) (lf 1155085)) (node (lf 1387139475112869924) (lf 1080958476085624876) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311307415701) (lf 1103489670777962516) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130775) (lf 7969822186842263846938) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256777044238822162438) (lf 136347495497739) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 855787295844221082) (lf 918834384642506806) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253801626) (lf 1103490773510832196) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293463) (lf 7969876242132420296752) (lf 3293463) (lf 3293463))) (node (node (lf 8338730055520019054755) (lf 4832362524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035945575395639430) (lf 963886874261880896) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003074083391570215076) (lf 7305739390291907379208) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293511))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 8707709974640019669132) (lf 13690830920) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989323) (lf 9150639020528540401750) (lf 6375989323) (lf 6375989323)) (node (lf 62129856913489) (lf 7231799298206673846292) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 647179) (lf 1053936880133685292) (lf 647179) (lf 647179)) (node (lf 31339772698647) (lf 9150611975841031946284) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 1103472078994309146) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007277) (lf 8560081973902582349860) (lf 2007277) (lf 2007277))) (node (node (lf 14564139159) (lf 981902375571374166) (lf 14564139159) (lf 14564139159)) (node (lf 12819292335) (lf 9150539923744552026166) (lf 12819292335) (lf 12819292335)) (node (lf 1827035) (lf 1103500669920936016) (lf 1827035) (lf 1827035)) (node (lf 3260711) (lf 909828287181176888) (lf 3260711) (lf 3260711))) (node (node (lf 1026919682161262724) (lf 1117004865827602460) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333745221) (lf 1117012562409111616) (lf 57730333745221) (lf 57730333745221)) (node (lf 127008828350631) (lf 8191246156226359771144) (lf 127008828350631) (lf 127008828350631)) (lf 3244369))) (node (node (node (lf 13221568645) (lf 128649974218763) (lf 13221568645) (lf 13221568645)) (node (lf 12819226795) (lf 136353669906516) (lf 12819226795) (lf 12819226795)) (node (lf 12396716465226540220432) (lf 1103478674856214536) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1085497268139327664) (lf 7674755343157132083220) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5436219409) (lf 954865384644313146) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 1026919677798383668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 1103478676869480486) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 7231952430489609371686) (lf 3162371) (lf 3162371))) (node (node (lf 85231410240267290920763402) (lf 1053967664244621323) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 963872580610621498) (lf 1613893) (lf 1613893)) (node (lf 122060556402896) (lf 7231790284410349322248) (lf 122060556402896) (lf 122060556402896)) (node (lf 3309873) (lf 8560199085085080240196) (lf 3309873) (lf 3309873))) (node (node (lf 8486322024707295297670) (lf 11543248940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455107) (lf 1080976068271767624) (lf 113813212455107) (lf 113813212455107)) (node (lf 66527500738633) (lf 7231790286609372577804) (lf 66527500738633) (lf 66527500738633)) (lf 3391835))) (node (node (node (lf 1122313) (lf 13691314252) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 136355146301546) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 1103478675124649996) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 7969822184643240591382) (lf 1859763) (lf 1859763))) (node (node (lf 46732801187861) (lf 125351036977163) (lf 46732801187861) (lf 46732801187861)) (node (lf 136351858475188) (lf 7896161325630509187124) (lf 136351858475188) (lf 136351858475188)) (node (lf 2040025) (lf 1103483075587145776) (lf 2040025) (lf 2040025)) (node (lf 3195149) (lf 7305703380186586021930) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 16107044892) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276964839618) (lf 112155286896704) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1876069) (lf 6493992579054663139336) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 8191327260602071187536) (lf 3522875) (lf 3522875))) (node (node (lf 8633859947400709554314) (lf 125356405981236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921869) (lf 1053967664244621384) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 6125057699778824273932) (lf 1925227) (lf 1925227)) (lf 3408231)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460059277) (lf 131953878499386) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898132676) (lf 9150566961834990714964) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676909) (lf 7453313345080875483148) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 94567328710700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973740197) (lf 981879282807144492) (lf 101716973740197) (lf 101716973740197)) (node (lf 9002984002601856041108) (lf 1103500665894404116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023607) (lf 8560172040397571784730) (lf 2023607) (lf 2023607))) (node (node (lf 14429642899) (lf 1035940071326973963) (lf 14429642899) (lf 14429642899)) (node (lf 12685107373) (lf 1053942375476887606) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 1103503967650562116) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 8560181059691454447664) (lf 3244315) (lf 3244315))) (node (node (lf 55528894275589) (lf 125351036977180) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166964805) (lf 1053958868151468096) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029942616103) (lf 8191183105831576469512) (lf 61029942616103) (lf 61029942616103)) (lf 3195211))) (node (node (node (lf 1089541) (lf 112159246352395) (lf 1089541) (lf 1089541)) (node (lf 3288719399) (lf 15301640264) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 9150666044325327929434) (lf 7449862223) (lf 7449862223)) (node (lf 62129856716849) (lf 7231952420594004721684) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81605370723245044590002182) (lf 819754091852234763) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 93696104730989123407855638) (lf 8412535051706494795828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 1103475378200330276) (lf 119311441649815) (lf 119311441649815)) (node (lf 1941693) (lf 7305766427282834440228) (lf 1941693) (lf 1941693))) (node (node (lf 12416360585) (lf 1080981567373705302) (lf 12416360585) (lf 12416360585)) (node (lf 4765294659) (lf 9150620988537844842550) (lf 4765294659) (lf 4765294659)) (node (lf 14967070927) (lf 1103509466550960216) (lf 14967070927) (lf 14967070927)) (node (lf 3195179) (lf 8191327247407931654200) (lf 3195179) (lf 3195179))) (node (node (lf 10846928735012479320070) (lf 1117009263874179100) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852041) (lf 1117018059967332416) (lf 48933703852041) (lf 48933703852041)) (node (lf 1044962122311188646) (lf 8560226073697495678984) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3391829))) (node (node (node (lf 11074183301) (lf 11543085067) (lf 11074183301) (lf 11074183301)) (node (lf 62125695672337) (lf 136353804124246) (lf 62125695672337) (lf 62125695672337)) (node (lf 16174948559) (lf 1103490769484300296) (lf 16174948559) (lf 16174948559)) (node (lf 811091) (lf 8560262109091584475156) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 1053944576715079738) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 1116991671687970868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 1103496269055787046) (lf 66526426865737) (lf 66526426865737)) (node (lf 3252619) (lf 7969822193439333613606) (lf 3252619) (lf 3252619))) (node (node (lf 102264984453258) (lf 1053968763756265483) (lf 102264984453258) (lf 102264984453258)) (node (lf 55531042086981) (lf 1053944574500208698) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778806339) (lf 8191020976244990836744) (lf 6778806339) (lf 6778806339)) (node (lf 3473717) (lf 8560262135479863541828) (lf 3473717) (lf 3473717))) (node (node (lf 90068884478223274941366282) (lf 117659287601196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206375243971) (lf 1026937269984591944) (lf 129206375243971) (lf 129206375243971)) (node (lf 13282196226605860044872) (lf 7969660049559096819724) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3539291))) (node (node (node (lf 1188989884648439812) (lf 14362402902) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12282405043) (lf 9150395803058917769260) (lf 12282405043) (lf 12282405043)) (node (lf 8043744303020015894674) (lf 1103492968776024076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007269) (lf 8560172038198548529174) (lf 2007269) (lf 2007269))) (node (node (lf 12147925139) (lf 128649974513675) (lf 12147925139) (lf 12147925139)) (node (lf 32439015923739) (lf 9150548929844295155764) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224275482) (lf 1103509463866605616) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211535) (lf 8560172049193664806954) (lf 3211535) (lf 3211535))) (node (node (lf 2617548835) (lf 1053936877918584860) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 125351037042752) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603338648727339044) (lf 7674584199774221926408) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3277119)) (node (node (lf 1417261) (lf 102266795671606) (lf 1417261) (lf 1417261)) (node (lf 1495239061920104460) (lf 1080990361923141704) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1630363545428901930) (lf 7453223273088327909388) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3309929)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 103915728511117) (lf 14227767360) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854107422429315212) (lf 9150621005030519259220) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929871) (lf 7305793435686459179020) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112159649513604) (lf 954857688331354156) (lf 112159649513604) (lf 112159649513604)) (node (lf 9002857885867424759972) (lf 7896125292435443646508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775721031) (lf 1103478675795738646) (lf 52232775721031) (lf 52232775721031)) (node (lf 2039929) (lf 7969930273233320935450) (lf 2039929) (lf 2039929))) (node (node (lf 1237141) (lf 1117004867103031372) (lf 1237141) (lf 1237141)) (node (lf 35738356244535) (lf 1026920777310076982) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 1103500669249847366) (lf 14832804045) (lf 14832804045)) (node (lf 3473693) (lf 7305793459875714990136) (lf 3473693) (lf 3473693))) (node (node (lf 125906229436579) (lf 136347495432220) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874311) (lf 1026938369496236096) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808136231) (lf 7969849198544423469064) (lf 61029808136231) (lf 61029808136231)) (lf 3375437))) (node (node (node (lf 4630585349) (lf 229387) (lf 4630585349) (lf 4630585349)) (node (lf 7449468971) (lf 16643981384) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 9150639029324633423974) (lf 13893198023) (lf 13893198023)) (node (lf 132507057856721) (lf 8560117993903508357140) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1695879) (lf 981883680853491723) (lf 1695879) (lf 1695879)) (node (lf 135802102669479) (lf 8412553066105004310580) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 1103489671851704356) (lf 122609976533143) (lf 122609976533143)) (node (lf 2015454) (lf 7969885242734605287460) (lf 2015454) (lf 2015454))) (node (node (lf 1777801) (lf 1026940568519524363) (lf 1777801) (lf 1777801)) (node (lf 13624713411) (lf 918836583665762362) (lf 13624713411) (lf 13624713411)) (node (lf 1827037) (lf 6051162634893771505672) (lf 1827037) (lf 1827037)) (node (lf 3375405) (lf 8560172060188781084734) (lf 3375405) (lf 3375405))) (node (node (lf 88859811120685952352403462) (lf 1117018059967332380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1080992560946430016) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 5534689831825006821388) (lf 62129454243941) (lf 62129454243941)) (lf 3539285))) (node (node (node (lf 73735) (lf 12080734260) (lf 73735) (lf 73735)) (node (lf 11216124835161333678096) (lf 131956025983066) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839167571) (lf 1103503963624030216) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 6789149499130388987926) (lf 2023669) (lf 2023669))) (node (node (lf 14161191059) (lf 9328721984) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 981883680853655604) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564384981) (lf 1103478677137915946) (lf 14564384981) (lf 14564384981)) (node (lf 3383707) (lf 7305793449980110340134) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 1117021358502264843) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115943860034904068) (lf 9150503897146556252218) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369789635) (lf 7674521149379438624776) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 7969903275824812474438) (lf 3522871) (lf 3522871))) (node (node (lf 102815948431523) (lf 136350985551916) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314768067) (lf 1026938369496236104) (lf 129207314768067) (lf 129207314768067)) (node (lf 136905372803303) (lf 7305586270103599759372) (lf 136905372803303) (lf 136905372803303)) (lf 3342687))) (node (node (node (lf 106507) (lf 15436144742) (lf 106507) (lf 106507)) (node (lf 12550856883) (lf 837764092986343468) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522516036) (lf 134699570544652) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121147495) (lf 7969930271034297679894) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295408773) (lf 112159514787912) (lf 14295408773) (lf 14295408773)) (node (lf 105016045559987) (lf 9150611980239078457396) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610379350219) (lf 1103492971728814136) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326223) (lf 8560199070791429079082) (lf 3326223) (lf 3326223))) (node (node (lf 11476967587) (lf 1053941275965161500) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 136347495497792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474425541) (lf 7674593206973476683784) (lf 128108474425541) (lf 128108474425541)) (lf 3178821)) (node (node (lf 26941055082509) (lf 119858981978166) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 1117024657037197384) (lf 121509793849541) (lf 121509793849541)) (node (lf 129758144512170) (lf 738667312084975628) (lf 129758144512170) (lf 129758144512170)) (lf 3457387))))))
set_option maxRecDepth 524288 in
private def p32986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c04e40a3810e028a2c4c6770b11164633b85908b1b19dc2c6458f8cee163a24dc6790935125e33c8496892719e424944998cf21262150c67b05410a7e33d829e8d5719d435546ad8cea1ab27c0c0891f010566044815882af02240ab438f80da0e3a1c8c06d07210e2e036838a9fdb1a347f64fb58cf63ed27d8c3451f613dee0358f7aa16b088c35d50b38ad200d2858c60b0d751d0e4088742a05b032c81650af88223e72856c619082d42ae0248f94a1531c3c3bc8328872701b41c950a7a06a1dd23bcc7dd0ef11e763bd879c8e2720ac38950a580620dda851c0892135428606d80348e6f05f40d646fb8e6e076205bc6fb016d427e012801f00f5427621d80c2a13710f406147298e52025a84cc6370899425e3c386e0a0ff1c543c4478b80d616b41c846f9867641f237ac0b70df2207c3c586f510561b841d0907f2109425602f909480f3017c03c50958dc201e2818d031016d405611d9014a1271e243cbc82d0f2d4246045824701850f9604683e480eb017c05b86f510561b8403a8005202d423e02f908ea06702dc819810ca11f01cc003837e87d302341f44fa39f461142846c06b0492030a845c3ad0895422602f907e82170acc08550878072025a841c42500be0cec841508580be420e1d08380a10302dc37c86e500e941fe00380728dff1bfc05b507d8be20f3283dc6e50f5d1b5e02f86d6a0f31bd405b5017a02e06e240ac82f102a1972812c64504d11cc602f803d00e1042e02f810b0fba1cc40db8011000a4092085c05f0dd21c3c0855031a06206f23bbc80b0eed41de3228264a0eb07dc1315073a06a1c5a814c017016e40a4369473b8fba1cea3c1c81f0f0541c60bf822c8f231dec3c847298e5202da837c053042641b60bf81a88def1bdc05b506b8d962d12834c05f018a024c03990678dca1bc20eac2f503a9402e035900aa0cb020c0ea4767905e1d9a831c7b30ef61bca830c99b0d962712826c0870436413282fc249038d402e124900a8f9f20bc3e7505da06a1ce237ec6fd016d1ede41787b6a0b709c4148505984e20bea82bc271051d1c0e381882d0dc541460a4827120a11cde05b90290e6d1cd64158734a0ab05ec2cf81be8e5b207c39646e5903e1b92816c0632059414e03080b72066044a828c28f03120bea3b2c8310ec91d2e39b874b04b91bbe41686eea023404412e504f8aee407632e901d0fc54136029809ca087020c031817b2086075c395904b905a1cda818d0310e59403e03190428e531bd441586ec818f031c0ff825c8db7021c024809c8da31ca439886d10db61b843c7900ea0931be405b46d7816e1bd437c86d10dae1b843c5900fa01e01d2823c81f0f15411639887dd0f1d410e0bd81b8a0830cec2528384a07f018436c470b80c2032c05b86f50df21b4436b86e10e16042e0388003021540f60268f948e9720b43a5503b80c2042a81cc08d206f10e406146d98db202da81ac81f0e1540ce3859031903e1be236cc6d90df51d3e36d874ea01f001c1c0500d810e4032383c82b0e0d1c6603880b7201e1b82386c80b0e311b6636c870d021540868108728a05f05a4085502d807601c2815c82b0e511c5641687148f0f20ac3c35029905a1bda0adc08902b5409e386880b0e5d4096085807120471c1c810c82b0dc1407e4168702a03b20c440941b3811606ca7d7c08d1f5d1c96392901b82f20a340228198a0331b6c39850178e6202dc36d86fc8367093c0f841ab8356007c0d9415d8112057280ac17b036d0576070815ca027096c808c0b70e92403e41586f4a01b014404e500b82fa071a804c021006606a2803c04f1f293ffe044815c8ebf110c2a746dd8dba1d7a0c4cfff0ec9061e0c381890ce5401608c82d282c305240b04753905e1d4a801c67b04ee0a82800c18300691d76418875c9fff20c43a84ffd8cf209e408082a09ff711842404817902e19723dcc8250f711f363e688310e353fe634586c08dbf1b7c3e684f49fef13dc17d8ff58faa1f843b64ff388fe13d47f8c7b51fdf20c43e64fed8cea177c3544feb89ee3fa632e87d1104a205a7f3c4a70f6a1f0641887c09fc33f843394fe58e3a1d5641287549fc7118c27b4fe1805e00c42b64fdf849e07b27eec24d03dd3f6e2688fd988be11fa7ebc01d00620dc27eac30f06223f4e045817f049e07ba7e8c17f042207b27e7c4bf097203aa7cfc3451f3d3f36046843f068a0fa27e5cfcb1b6a0e7c6d64fcb9f8636dc1d18daa9f9309747e3c72910561d227e2c31706211dc641587709f870ed41ce8db09f8301b41c6869907153efe3c68fbd90161c327ddc06d087e3ee61c68fb78b4a16a43394fb5862a09e414f4fb3817602fc01a41838302060c33944c58d321314036843f07193ec6036843f07153ebe22083e89f5b037c23b4fab8a3a10727d4c6670cda131a7d3c51d08413e9633a868b0d593e8e3c3882b0f553e8634586930bc53e7e046843f07c1132e265866909893e762a586ba9f3714f435d4f91811a0cfc7c84f9988763e5e036833d07193e56033807a9f27019c21d838c9f230fec21c83e09f1f10ec1c54f8d834e067c01a4f8b830a07b27c4c8230fcb20bc3f24f878cc618647c2c51d0d753e0e1e184fa9f0303a40ac4f7f88d211ac01a4f7d84ea0c7c17c4f7b830a09340e74f7988c613d27bbc2df1409) (ReplayFast.packedGroup 6 0x157c01a484d88ce142a41dc6690a1501f603e895889fb0984061407d915613f403e884d0fa501f629984fd0fa61ffc48b883b00fa14f432588f312b61b048c0c24b0185256e345895aa2ff0c5c35d495b8d96256a27ec4fd11571afc34588aaa2fb13ac2a74941810201fc0b149338e46058a27ec081010a14842978531128224cc23184fc92b3256436688f282cb03bc0b2517b8e8e08128bcc3030d750c1e18380e702ad45de0f185fe92af078c186494d84e20bf2460c08501062352426c84d0cea22ae4ad86cb11e521363ff8917118221344554917810a020c3078607129a255c46ac5550bf12306041807f0e86080c12987a5010a192c22283f708b2245a426c08100fe020c30986bb062e0c6442688d5118209c417e91758eda1c840b1517388c213ea8b8c7a50e3d45be34a86c6a2db018c3c790472032412400681b8a2d7021421887e0a2d3021c0615167803a06a28b2c5190a21458e19e838aa2c3015404f515f87ca0fa419f8fa6a2bb0cec1d38f0ea2b70184252881f1f7e044a8acc7070dd9455e33d8677035d455601f80cb076601ca8a9c5630bf9454601f839b1e1f0e0484b80729e1b3c3c78983b11e193c3e1cd83a51e1d38a6714859f1c41453e024809ea29b0224299852f0186452e0118158a29303840ab51478c32107a8a2c5071f01450e0b782b32075450606d8156a27f06ac0d6827b054144f6064804307e6025a89dc3b50d46175a879c60921e544e60ab815b01d2142a89bc1f902f21d2a89ac6e100e542ce2b590b28adb15b43395133843e1aea898c24b04cd44be34b86bea25b1844133512b86920d1c33946fb810608f417a86faa253147420b5127a04206e2892d0cb05f1448e3ec8526a24310ec1c6511f8942043288ec8050fa213d282ed05d03b1446e1258262a233118427a511782ee1cc481081b6a22b09dc14f511388860e4a797c42b1e5d444634a85310d85443e01c83ad07e601cc886d0670129442e37587b308a144263058602a20f15742c451058c0e1802025c04b1f29440e03480c2a20308fc824464388b6190c7ce50ff8496426a87ec33706fd43ee30886baa1f3016c1b850f78b260e32165d04306e90b0e16582c30ce543d611b85970c6218927aec4431eb943ce2ae8602a1e318dc3134f5d897e0e427a6cf4d1f2e3d72877c33d096243b6221838aa1d709c417c50e98c5a179a873c3f30129439601c8070a1c7117c85b50e1897e0e2a14bc297035d437e0869027037d437631f86baa1b70cf41b850d980660dca86bc3b700f143560c181aca1a719d435d4fc9846e165c3188fc90371434608690cf8e0e1c02866c4a50225432e3b7865ca19311f407950c787d61132862c33d0725430e1788330a18312742c98392a17f147c35d50bd830606c285dc6e500e542e611186baa16f1b543a850af866e0e02115d0af013d089e11586b7044d1d2e11a874b03ad088e0298223013942d615782d4a13b161c1ba508b8126421e7e586f0a10b1b9403c507d867a0dca83cc40d014141a62c39055867a0dd2822c60d0459410e1a183410ce5089611290b4a0830cbc061502380e2408c81750318d2a14c435f501788c20d4423f4fcb8dca01c216ad0150e5e3ef481742cd859a19ac16a4fc3a08a0e02172c6a305c91ca603f87289f77018c80b4fb980c640c2418c06d1f711b4603286d0898b1314263482f868a3eea0eac08303a920b6066908a9057021483e46f9810a1be2294c4370a5120960329054903f10bc820481d80fe41a240dc5bd1f9501ee036807a902f01b484e4811884e4212407c07f210d203611d904290170edc7e1407180be01c203bc05f00ed01ce02f8072829f02040a741b780c606da04bc07f012d026603f809883af020c0eb4151810205420a9c08102a50e060328380812701fc04943c9810a0f221bfc06506fd0e160328384870701941c141bb80c606ea0dfc063037d06e603181b8837b018c0de411380c2044a086c0610219043e030810e8223018408843c7810a0f1a1e5c0850795025603f809483b3020c0ec43cd810a0f32402c825102d1f0e41287c28fcf20943f347a1905e1e8200bc81f002d1fd640f87f48f8f207c3e34705903e1c123f0c82b20f11b3e41586ce8f2b20ac402477d90561e523b7c77d0edd1d6e3be875a8e8f1df43a347238efa1c8a3eac7e10fa91ef63f087bc8f4f1f843d347218fc21c823ffc8110ffd1fc640887f08f4b20443d247e990221fa236ac8310da91fee41887fa8ef71dec40747f98ef61fe23efc77b0fbd1f2e3bd87ca8f671dec3d947858ef61e123eec7dd10191fde3ee87f68fb3202c3ec47c990161f223b1c80b0ec51b4e41686d28f0320b43c04727905a1c9a32ec81d0cb9206640d865c9027206432e46d59026197200bc6d5002d1b4e36980168d9f1b3c00b501580c64052817c0d700c240ba3c5c43b0f15417e035905e9ffb0c547fe4fdd81163f727efc08b1fbd3f460458fd09f1f01b47c743e1811a0f82050c0870141162e33b858a854719ec15142a58cf60a920e3c06b038d0f8e04683e287cf02341f341cf80d6073a0e5c06b0395072603581c8839b01ac0e641f5811607d20f6c08b03d907be04581ee83e3022c0f84f8b81163e2a0f9c08b03e51aa633a86a8892b19e424a438d80da0e3208ec0690239027e043809e813b)) (q (ReplayFast.packedGroup 6 0x392a729c06d1aae15147254d579aae0e941d08e530a8a150c7284e539caa1534729531d804e00642758370a6371b5441051e39aaa0e746a94d5780ce355c6a681411aaa0e748f153198d2616ea98bc78d208e3ef4824800b02194c561cc8da2a6271f7431453118ab6162a987c66d0cce1322986c5ed0bd6156c2c745b98ea60a522dbc5b90cce16da985c51f231d4c2698483bb074a3caa984cf27074e3ce2790cf2507363c8284ec02700324272983c0230032450418a8104a60b161c10d81ac906720cc3f0530387b217f2980c027003218443078372a5b31a4c96c52ff82d2484296ec06b00ce360402e8dbd25ba090c92752fd8c22181c1f1483780ce01fc04288371a8a100c6c852fba066138441c52f98486366a97bc06d00ce363c1cf8d989e1f00540028f0ea5eb1a2c35552f387d60dda978c60f0b114bbe01f807306b61e0437152ed8aa615d2975c3a1075a3c7a974c06d25d20e841d68e40a5d301b40338d51072a353a973c7b308954b9603680671b720e847b352e38d220bac3565151866e4542970c06d00d6019c1ce83b71af94b7e8d091b6a5bb01b40338dbd0b3e36b27b9c06d1ec6167c7b952db8d0e407278dcf75204a3c6a96cc06d00d616e296bc3150d754b561048262a5a701ac034832b04fe0b5a968c6170346467c14f52cf803200940d7831903594b3626a886aa46b1acc91a52cb803e071a847c6e70f1a0e8484752c9846e3eea368c6d103714b1e3368671031d4b1618b830ea5870cdc1cb837ea58305dc95fc24303714af622590bba1761eba95dc7830f314ae67d9838ca56f100c95ac33f07c14ace2a18144a56303540af8150a55f1a5c36045078a0e3ffa956c187038d1e6e1e486250fba1e6a955c4f302a54aa60b9824506514a9e0b480d702254a9603081710df94a8e1a68672a54308ec0df529f81ca12ec08e529d82de044a12bc0850be205ec7dd81b9101a1ccc12b877b0c49498e26f9251023e498a94dc6810d921b2c8188ba28ae31d443ad86d5105215c4352529980d6072401580c29fd709d40a48feaa52f13dc3e6c7cd02c54a5634986bea527125424d846906e54a4634885e70d514a3e1aa928d8aaa15d2329c6530caa48fa945c46d0a1646a4266528986a6173c2ba528788ce15142a6850d2282466a942c5c30aa615d41fa92838f4e1faa8d2c58b0b12016c8d252818aba07742ff49598aaa25642f9527f84fa03ec152527d8c3a15642f950a5803a429293dc4eb233549e66bd8ecf07363b4293bcec71da617c476e52758aaa15dc8d0d1a10fd949ce043808b0c2e068c117527189da1ab224bc34f092d449e8938072a4df158c302526d8d261b02935c76905f549a62748fa4a4cf1a2c932c4ef0d59492e28e924aa4c711942988695098d4966046808b21e6021c016801b0c164962918c6072461498640c925f8f7a11fa92ec7bd1031496e30786baa4971844925525986ea107a92bc57724ab1fa43ab525384de0a42922c5152489494628d84df231d493e31487dd0df949363a99056a49702340438459083949262aa8576a48f0f0c27a5239811a022428b9238a48b0234044852f0a1d490e2aa81d324830f0c2fc523f890248f6148923b8eb61efa91cc4670a2148de29086c2a46b455c117476b8ffe1daa919c7e90ae94576216915ca46302340458600a45f0874132522d88da1442915c03900e6419c407522991b61b2c46552278d1e139c3565225849a06140e45223876648862b98a36a43f092490b4a4b80aa0282520ca4b14820d4c518521d8ca2195c253521b831606343395219810608d437e521782fa0722849c42d06760e1484983cca42b018c0bb86cea42710c419d859f0709484606b9032a41f021421787e0a41b09040b99048a4170c240ab44018a3a100435d52098c8a09aa903c6450876116a902c2470412480e0bf81eca4033c148f28f1ca3df01a48f751ff8aaa15ea8fec05b059547ee8ef80c301120c428fcc3ef07da373a8fbc6cd188547d63668c36a3e71b245d651f18c0a182c1f051ef80da132a8f6c4b10d7d475634791d4a3d700e41f78094a3d313cc1e351e78ef61cf26f4c3c31bd1475627191d4829f05a406b814ea3cb092c19851e38a8a354a864c047219147862f88626a3bf022c12780c2a3bb3f347cf91db8c1617fa381c3b108fa1c0c03951d981a6035c6e047038e0603ca8ebc0e71ffd475629884c6a0670184819507381a6057c0b4814f20e604328e9c05b006947462b291cf8d3619ca8e6c23502f207e40eb51cb886a16541c051c98182427c0e451c78c6e097a8e2c0e10239470e25891c188860e428d4c43f235146fe18491bd849e0cc28ddc3091fbd46e634882e90d5946de2a98576a09f154c82751b58a361aea8d9c51b092546c6236850ca35f119c24951ad89d2466a8d5c6070d7546a61a2838c92b315d43f387fc86f325641fc436f86de00841bc51a780aa100c8d2c33f06e1468e35486670b1546863ad828ea33f19bc2c7519d8f4a0fe28cdc51708ce12528ccc2790621465e3db87e50aea195c23f519588ce12628c9c1a3054946462328496a31f119424a518d84ee0a8a8c5c7fb0e7d46261b3858e8313062482d518783c63f128c2c7b90ed1460e2ae85fc92b714641ec850a92b31fec3cf49178d3a046427084c691e7158401a48ab8ac2) (ReplayFast.packedGroup 6 0x3574069810d0e12407c377802700320dc41f5806b1afa020404c8d47234e103404e8da91b56085c10f84251b12356406792108133034c020907302be026407882f103ee0a2c18d484780ce01b4076802310a2211c0ac8d66908f019c03680ed10a224846a384cf18ae006404f809d0c32211c4a388cf125e05248bf88d0919f18649858923029245fc467494780da019c20784131b560ea46d0484790924c2c423492180ce01b40348d5d01a6452c6b3816921a22362428c4cf00da01a48cd89210a56132a200c25900ce01b40348d5d1b1e03b401380230032354c6d58d571b5a202c25084d509a20ea46d78da108021adc4288d9d128e359c8a581572336142418b809d1f560dc24a3c06700da01a46ae80d300d635f48a18709203e412c120801911b2351c111809d042e35cc0fb8d8502ee075246cc04102be03ca428c06700da02f47198d671c7a0cc429782eb128e21440a488d89c7b019c03680691aba034c00c82f1062e02746a3804102be053c07987178e0a1c5a719c0231c6538ee033806d00d23574011816f02d236746b38e338606055a200c41500d601b40338d7d00d2357462b80bd0d7638e46c48237080205a48a68d66882b009c00c851b26691006033806d1b56315c07680bd00ba006401286bb1c724b842c28d89092a4a4c0678f8707d6182c200841503de36a46a38d85084a01049914d5780ce01b40a08d8e9aa7019c03680691aba15142a68daf094236b241cc66d093109666ab883904b238cc2a68d529c7319041344e339aae20e412c806d00ce363c6c683950a9a364a208c4112659356611b8d589aa704ec6a94e31873e4c526a9c06725d2354a6acc23b1b05355e12c854d1ab20eb46ab825900da3c9409d8e469c5f07fc04b4d599aae20e412c806d1e3e04ec7204d579aae096441c839b1ab2139472b4d658a4a1f7c3884d5980d239a409d8e2e9aa302f489982629a9f161c0d648399072050412c4d4d83a63df2498c7bf0eb60a5241cc8390a9a096241cc25900da019c41c848f1a9a38e41d08e3a9073096441c81351c7520e66ab89311072019c1d08d4d00ce01a46ad84a502e210cc97093290d764c1c6b280d7021a352e38887df0a4d24c612c806d026a38e2495d29b0d4920e612c80270032123499a4259804e006412c8839125624c46a584090a360dc26a5c06d00ce24e649c8d8f07623c7a49cc3a5072e3632498c92b1072096403680671c7a3654793932507363c8a495cd570a4247bc12c851d0a36009c00c83711256008c498810505da222c36588649257008c00c8d4b020a0bb4495892109ae24e26a5c06d00ce352c6a883b11c81352e1d283971a9d24c603680671aaa39241cd8e4290734ccc09991e284b3355c12c85210a9d09660348259107224c41d28d4b026638ca6a5cd571262129429091ef10ed24c641c806d00d224c40998e30926f07ec77d49319aae20e429091ef0e5201b40998e4891cf1b84038483984b201b46ab852123de01a441c8f271cae39ba41cc06d1aae14848f78069074a39ac394c4a110ed09666ac8d570a4247bc05f806d00d601a40338d4b1b0e363c6bd8d5b1b2a10cc24f83a3072e08dc0b88d991b1a24c422d8937081a35141f5883900ba239c12a82590e52000c819493180d6019c6bd806d1b1e009c00c845906e624c46cd534380ce317435d4d4b8266352a9a0c3a3075e36826a5cd570a4247bc036806900ce35446a58e57894a21da498c5db1261356605e806d00ce4d048f18e571aa235541d190251ab1395e9a091e3017a4d0c1d383a5204a395a9a1d1e3017a01b472483bb204a39328f1c06d23c64d0c72483b71c8d4d0e1d28e51874239428f1c06d00ce478c6a853419aae14849a0854f017a01b49a18133204a4c22498c59f12614d0e099852123de02f4036806900ce008c00c8d8f1ab6365425283a31b321914133884906320c5c08292872282234449781491ac94d06036806702664ccc9a18d8f1b2a31441cb93411b194d0e999806d26863c9c67e83b126823c7a9a1d33307360e948078f232683102c7ce533380da4ccc9a083a51e630e8479853419e4e4cfe1db8f249e6f01b40338ea310363cdc1ce8db6a67b4cf47a283bb1e914cf61d883b31ed14c9e68f83b11a1d4c7e1cd83a7074a3d5a7b7cd1d075a343a751c3a51d453cde0368067103636ea751c3a1074e3dc26abd3271d460e941d08d57263e3dbc6ab931f264e3a8c1d28f36a67705ec7dd4f378a8a04cc79b5339832a0a5499bd2550af9403e9948d149edf04cc7984ea39aae4c7c993806d1d463dbc1db81331e493dbe03681331e4d3a8e6ab85451edd24a611d900e881702fc205930108b523964728255125124ae26a84d11255380e065806d00d63a8c701803d03fe421e843880e9edf01b40998f289e373c6c7b75327a63e355c993813326654cd628e8370a66701b40338d8f1b2a0e746c953279aae151499353319b620e5c6d3532f80260e12996c019013d4cae34586a8914324dc473825511414ca601380190cf219dc1ba532780ce04cc6cb5325804e0064204849106e14c8e0fd8728a64302f4134531f826a355a970c02700320dd430a83709cab01b40358ee525c23b8a729cebf076e3af2725ce4b076e0ee47b44e4b9ec60eec7b24d579aae01b40338d511ca6391c1db8e490a86))) (q (q (ReplayFast.packedGroup 6 0x2f471c8263062e4d0a321c0671b7a033c31b92dc891b01ac0338d81048636f210bc09904b2034c0338023003215148f78db902e210cc252814f0e221f7c424852509e205646b5815f09e635246d983fd013d02fe04c825900d2019c00c8025017e356c06982172666364c1ca842725ee36342468171094a1ca46c38643008201146a293051ae1190e41b883300ce02fc12c80691ab6034c10b93331b26026421383951b1a12340b884a50c861c2497b806b1af60174275909d1ae205dc369833b1b22100c6a280c925f240ca41bc067017e085c9998d9301320e5498e8d8c906702fc0338099042e364c1ca8d8d00fe20dc6a283eb26591ca603380691ab601ac6bd8027003208dc067903325f620dc1f58370891b02fc0338217091a4cca321c0bf00ce026410b933304b201a46ad80d3029e12362a18d96844315340a240bf813201b41d083a7017e4c242a68f34817f088406580c501320e841cd80bf1e0e3c0c31f8e0c817f0884062809907360e9405f848d0c8a116c321840d0a9a3c8a321c54d1c35123611080c501320e84036801926663c846808e19091a4c8432086bb043e0272246c0270032104c246422184b200ec1108070882302f481242218dc21c1c04c83a104b201a410b93331cda034c2a1814f1e65085e2a6806704b203b40348144829f05c4252810c813301b404c82170442053c9758410829f088404c806d042e053c79583b908231534792414f84420964034806d042e39ac069809900760064012854d1e4a03340a786e10e021cc44508eb0829f085c04c825900d201b473580d30442153479280cd0a863ca40b8842908220c742a48cfd00321c1c389903b054e1ca4782920105e2190c35d8e33062e3a3404e814f02be3852394c06d00d63b4402e823710651046034806d1cd601ac768805d059a3c7412082b3106a1b62110c25900d2085c03380ed0289085e04c825901da01b403480270032085c110814108223c4c73283b707763c4478b884706e2151492887291e29211e036863f1c1e0314205932907d6211c3718731126e3aaa423c0c500da01a473280d300d63b2c01d80230dde407c04a8097114e057c7558e8b03fa211c777911724160acc78544118282088412c8099007601b40138019019622740698411119e18fc72a8237205a1b8437186e92056407c393874f114e394c0bb81b90b2623941ba856f033607dc04e48e5a65a00641b3809d03ee43a412e48cf80da0064491809e8823227406580ed00da01ac02e84111c96220c47283bb1dce3d8411b902d0dc215144678f6a91cb032c036806b00ba3b947af8237205a1b842a288cf1ecd220e013801910f70fec7c8886fa3360dc2208c89d01a6032c01d806d10de395481686e10dc61c1c377901f0e4e229c72984111c460edc712441182ee009c00c841103fe0fac0cd856f06e521be07680bf00da009c00c840b11ca116c1b8837324a217848cd857f1f2217f443b886f111621ec44192cd07863d7a49bc587259e3e72472c3fb07d6034c065803b00e21b8437187070dde407c4538e03046e10442a288e4882301b40128095012e057c71781f703f6104474291bb1d492396036805d1c4e3884467c171241d229e00c8025114342742c381af08f20a2c07a489d819600ec03680690032009473d83b7077639e40388e7d0dc61ba4377874f0c7e377c44e83eb012e07dc0ff8d4f1cb52276034806d00d6398411b80bf004e006422d83730c5a161c12e81ff1cb518fe00c840d013d104603680691cb63adc069914284430264036822102824cf2110c09904b201b41108141119d088610b806d01da02fc05e802502823c342a58545093647bc11084110c7e116c30a86190c1607bc45088e5114e22741aa84d11e89239603688e509a224dc7124221842e01b405e806b00d201740a08f0d01964c9c1108e7b1dca034c81682370dc21c1c38991431e823e742a28e331ece3a6c0b68081205e1f8408682a70a460cc41788152844301b40358069076239cc76f80d3205a1b84383806d00d239cc0358edf22863cf47ce85451c663d1c74a816d223d085e05e806d0442085c9948921204a3dba110c0bd00da38e4110854d0c8624be49783ad07663d92497cf4307723d22321c0bd004e006498082670c32185c1b9422180da392c205933c842f01b407680bf004e0064110892f0282392c99e864306e20dcc2a584950cda162c10c8216925f02f41349025028202fc03680270032233c1a7837106e6466c2ed857f07c217f4441886f10f60f0c7a683b71ebd233e46783b707623d0a467cf45075a3d8a110c22101da02fc05e80270a3a233c35d902504c6107410583190282216c41e80ef10e649ec24a83e90cda17fa467c06d017a0504725845904d10886036932d0442147446781411245088605e82212259248e725840d2679248603693291a4623461d98d0e919f01b405e8d51204a4ca47b7448d891a0dc2428c5190839211e0368023046e090411d8f0b24163bba200c06d003200948ab8cc0842f0064012829b03510266036806704b2363c200806d00ce02640a08dac8133019c03680270032211c23c847d1b420dc428e92e100ce01b462b86bb00ce01b40348d5d01a601ac6be80231c76043438787790132359c0ab8e3305e2367412082b306510266033806d00d2) (ReplayFast.packedGroup 6 0x21742fb86570c1e06ac4008df080fb21742fb86570c6a21c41f586b70d6a1abc042807f0106228405780ad088a437421c83f707c61e7c1a2807c815f007c01081ef01820f8a056cf9510ba17dc32b887107d602b4019874707c603040f840ad90ba17dc32b88a10c1e224443883eb014a02bc056807f03de06c406083e3068a20046fc8df51bfe34fc6f783a111291d1e42e85f70e8e195c448808100fe05fc44c8de106121b1244cc60f1002217203ec5b70ff601f42ac85f8912b167c368489190ba17dc43883eb0cae028a427c50d0ce20c4232bc6350cae21c231ac871010a01fc041863490070204041894c8e8f17dc42e8871010a01fc04187470c6b257431a860f129e065410287450f4e0fe41a989088e8f217443885f70cae1d1c443860f100606ac03f80851bee183c400480390e20fac051480190fa065442b474790ba17dc438865707d61adc040807f010611041f183e5006600841a683450a121d1c0508de48e8f020403f88a103e607bc12780a1061e37b46f38de30cd6167c2dd807c8caf021403f86170c26254446088010c7b1e9c1fc8353121918d64ae8613115917de42e86350d9a17dc2908081010a23dc30686090c7a1cfc7f784f90a5e23aa31ac85d10e2021403f863507ee111c36688dc8c6b18d4304860d0f521d1c366863d80fe020c448865711dd18d62fb884f10e21ad4040808500fe18d42a7844507ee45c40b146358bee21c431a863d124d195e0ca82048c7b2424042807f088e0d441fb87a30f723f6c27289348c6b17dc438808500fe13a431a86090c7a18344018895088e0d4c1fb87a30fce195a44ac6c9121d200e2e685cb121d195e2be8195116518f636489528c6b1b244af45f790e218d4040808500fe020c31e88c10bee49f42fc807d0aa2195c94a88030c660fdc297879f127e3fbc27d48038d261b0494a86171166177435586a90b6a16cc12882b9088612c48b1858d02fa071a31ec871010a01fc40087a707ee111c36486350d6a18f4487808500fe20043d383f7088e11141fc87d510061c8c04088950a9e1484297816309f2212a44ac4e9120a0d5c480463d8c2e225231ac08500fe020c31a85f7100620043a387a70c7a080a31ac07f0106226431a82029133021403f87450f4e18cc1fb487190e2183c30a891b0d9a2382438c87d00fe020c43888fd11321844305895d116223040ca917b1005226647e807f0106246c44c8607032a2464102918b118123f63098619123521c6438891300fe020c0ca82050e7e1fec46088fd0c162422459c6c91165245613f82ce9227244c438c8570c3221c2489c5cd0102021403f8083032a08143a0873f0eaa1f9c7f787fb0aee15f446086570cb20d5427d82930d9203b4489860b12be249c8d689429227245448991ad123918f631e83f69b230c541864d8d849207326c4c47d01e9361e017801d035d36160be81ca9ae31574304858a9ac747c42ff46d19e1e1b426afc17b2541357634a846d0a6a130a6adc5352361356602b81049aaf0d5c8ff4d538a3612526a2c5cd1a8935461d0892e9a9328fc2e28a389037352440d4d4f862208247ea480b9a9236dc4058dba9a933a8c7254d47946e35162e88a6692db0d5c1aa8a2e910700e4441450781d2141a4b2d0270221251e1048587126f05fc0d649238ce6410c472c5670069233e19e8f8e914f0ce41f683c6914306147ee489d84820aac7dc4883818a422a43bd12f066121ce18c92d090b7182c2b483d70bf921264b1896d032a2592423c2630c2609a2208c6670cc219b40c3840b8492072212cc055013902fe04080d702d240a204cc59f257d017603480bf00ba026412c885b074a0e8473f840b0a8a3a02205c85b074a01a41d08e7f073639d42058ca91f3a01a4035885b074a398c1d38e83073639d44248e5d02ee14848f783a11cfe10447338237205a211c370485b80d2019c6b0839d1abe15148f78d63093e21da424c587259d211e81581b906fa21da41ec51f093120de2989294906b118423f483382ee4b22403c50902b11ca62a386ba8db30c047e846438352163a31fc8070c51017602e80bf828202fa246c873107a03bc42d441588ee19ca02ec25901a60264035805d074a00ec1cd83a1201e123479b8ee91ea2105431f8f19205a08dc37086e32056407c4538ec302ee3dcc0dc463f817a008c71c8d510d76098c715831702ae3a7c0af883c891b12342a291ef00ba02641cd83a51cae3d52246c25901da151404c805d01a6220c31f848d01320e9c1d0825900760e9405e806b1eea3bac7168f6d1e3601fc19d902d0dc21b8c90a901f114e3b12246c17108660aee2528d4b029d017604c805d072e0e7403382bb1b46128c20a854f0a6221da15dc05d013215148f78217894621da02ec09904b2019c10b8f371b6a0e542138da5091a1054419864300ba05bc15d8d9e80bb034c033805d0db201fc0428d491b66100c996464380ce317405e80c9019e35246c58e391aa10aee05f86430576019c10b8db5004605c40b492e51ad64b4c2978ffe8c8720cc0338099042e36d41ca8da5082a109c05e883506621ca42a7914d1b1635ac0b486429067019c04c82171b6a0e546d28415084e01ac6c080bd054e0acc6cf83310a9e45346b580810e5205a43218d8a8e53019c04c82171b6a0e546d284151e6e)) (q (ReplayFast.packedGroup 6 0x26d423686951b110de694a86110c1e184c35b86b5155229cc5768aff06f202441ab81d107f2213c3d4814712652aa65398a76890b48f42424a7981de38ac8ff49c189de3fb24dec01f20bd25de33486c28af715ec28c8976936b03bc5488a8b14f22a1c48e86830ab209bc87149b38ab2261a4d8c4cf2655264e343898784de42dc493498584de1a1c36a49778d8a1afc334865f22f214324bad1810c9523ce2c8858b06d623ca4a3c26f051d1a3e34d82d289cf139c34786a892331a7408c84c682cf03bc14a89190eb20d3c3908421011e059a350c6a10aed1aae2ef86aa921b11642a748c388b2191a327c5cf251d15ee4a392951b72230c2bd864f12ea26d44d98985132626c44be81950ab22c3c3ab87e90aee170440d89b68c9f251c461857b1b724a541df890d12ee2aa46008c1d165a30645cb81950122154c58787570fd21d0c3d28577040e0fdc2de864e92ef287c6dc83bf0d9625dc4c389bd032a02444e08757161e396c5974b0f84de0b6c14749c18aaa1fa43d285771c4e0fda4dece5b155526b613782db032a0a3a4c3c81b180925de72d8c1a921b251c461857b15921b2c72d8af09187190c72b457b928e36e494a88c3121a2c3c4d689771382261c4de899b06ae06542a9826f05b646842bd4b0f877e36e45878b890aaa2c9c1ab8e610d7e19f43458695131226e4137845f10252e2672d89be964f206c4d74b0f8d96265c4b98a7b9322394c4c1490d92f61b2c72d898091874a544a383bf118629ec4868b89151a2ecc5dc8357032a02442a983f9250615ea486c3bf15d603bc6ae890d06ae2c3c04885151c852c3e72d8ab2921b36e494a8b271816303c13789270d0e154c48685150eb61974869845d161d357672d8c3a95d72bac3658b89151a1454580c3570122390a575c6cb176529ee4a388c301de36e470183bf15d62c0453d8bb106ae39843ab87bb090a120c267865b08be35741498195150d2ec640d8b8c94f736e470183bf17620d5c73087570f76121424184cf0cb6117c6ae829105260b6c0ca8a7a9cc31fa43d2928d1c4e0fd25d8c5551b724a545d88195103639765948c0d04de0b6c343828f0ea21b5422f9031180d2ec672d8aa4961f0c0c2864b01877e4a546dc894711862bac57e8b010122396c0b2c0ef1c8230e459a85590d0e09bc929851502c92c0640d8aae95fb206c6044aeb81de4a54365851515ca155454183571c8602445458a790b82247492a928c95072e1c5878a830b8224740ca925695cb03bc58a8a89170a2ec41378683123a02442ac81658ea21d6436a872102c9230e94a83bf118629d65758a7515fa2c041ab80910aa60fe43d187e70aea170c57248c3a52a02341df8a731cba39841ab8e6301220fe43d187e7251a16f436286bf0c8e0cb434584391186030a731ce5b14ed398672d8aec9cbb2bfc72dc6751c661a2c48683e30a2a0d2c1a690d305fe19ca539c6cb158e2b3c5398ad101220d5c2e083f925064a3272bce3307c5395602980a09ca7065413782dd2342355a725c34b2545391e2f086469c8703bc1fc87a30f521ee4391848302cb059422e81470a19390659a82db176d190e01980210c8538ce0608e329c7b02441fc4e3b8cc61aea71cc19501220812327c253088a193a1bcca7715fe2bb4048835706f22352719c2631c31190e1a6833f0c8538c61b8858e9c5f014c04f4947862e251a715c7eb0fda1d6c3de8e2b0525246e170891a928f14544a34e2d8872153a715c65b0905389e2228e258b7a191a15ac597056938861708a289c37156c2ed858a9c3310e43254e1588ea05542864e0f88720f8a706c3571fb1380e1a2843f07c537fe0a082d29bf31a543394df78d1a16ea6fac5c914c537c6105864a9bdf0fa421c84209bdb02342498495067e42826f3cff505f936be18b8dae95a72c143658ad29bc71ffc46a4de1804206ba6efc2e105ba2c525dfc6cb177d36f608f84ca9b730cac6ce4daf9f0a36a632f86be9b3f13f43254d9d8d2e1b1a6cbc6930ab616ea6c8c7bd0fd5362627284c29aa30b4458bc0e102b1257e41187530f6e0a4432d848092bb28ac16d8a04850f00d4143895388e219ca40dc68b0d7d202e40d880a92a311848b98ff108fd251e4a386be929f0b8453749478cbe1aea2d0c37d0b41250e40287fd0bf124fe1aa8fda926b0e2c2dd493184e21a142a99124924f0b6c929491d85ba494a0d2c36b034a163a48dc2dd162d2466498848492271734947490f830a09340fa490d8d161b0a484c0cd25791e6e218879a920b12d48f646fb82d61bea480c0471b1123f6357923491ef033484748ef86a64a12470c0cf238d2376031920c8a4f10a429348d982e2456a460c4451aa122ce06a88d891630e9c71848ada63e4cf2453c6b7230522860b692aa9133146c94348918192439a443c0c9221d075611e81d4905710c441546f9885a1be2294c1730a51209611f8824903f019440f481d80722072438c05b128d203e21288a69003183494047478a3a496236cc0c5101d195e13c8d908c7b18248c144118b4e104231ac24f0db117de18c9272815b09347c5407d80fa181c2fb860912a22174438807f010a020c30688b1032a081431e874480fb17dc443889100fa01fc04286130c1e217405680af835637da056c60f0c26200203ec5f7110e01f4448807f0106) (q (ReplayFast.packedGroup 6 0xbba83cc4a525fd41ce1ea8416a0c30e646d64a839e162a0c60b502d8b3e45423cdc5f10f352c1650d82e113c917d63fd85f494f729ec5824d5d93d628824f4cd5d13d140a60728672a01f0e7c1dc8d8ea00b1a744a94ff18b1619bc14f427d84f609f401a4fdd85023f727f4c05520f13f76141803484af090c12b49eb85c227aa7e8d27f054a09ec01a4fc582322464265846f07193e2e34e90049eeb037406f86729b5f27846d789f49b13118c27d49e19b1227827b9c47307c52a9e1238264879f3eac8af83cf1f5d2a5655384d709a62a52553caa709aa2a4a7b6c6c90d962df45d184d117313dae5b884d5171d3da699b828e9ecf39740134f618aaa4a225dfc6c9177d220e0ff88829eab0cf41c74f4d88ae47ea7a3c5cf0b9628f27a0c3c3180d3cf641186a4984f118422f8c269e6f09bc5694a8f8d961b245474f3388c2117c5ce4f298d921b2c5cc4f2188c61b522d0c61d0b413c7e831844e9e3b0ee46254f1b8f2e1eb278bc5bd1e2b13bc9954f0d86ae3c32740c6891d0226b2787cb9b0d9a308a786c355178d0ade23082b69e1711842318c149e0f0cb4360445388a6030a782c66d0b69239634c86730aca23922b8c6830ae13c0e4db8034964f0d3c5934efb86c21262777c05b06e600cc0d64eeb8a421afa773c5211d970efc27a4ec58c22108275bd2950c9243fc3234eab819e18dc11c90108ae309bc16e86d524c215c4410828f0ae61a92355c68d0d553a8e91d84829ca7394c3a84e9586ae0d545e744a988c612a2746c4cf0f7a20d2745c4ed265512a625484f68dbf1b7c3f14e85a4ba120a292c0b70fb21492740c26f216d39fe221881a936316f44d84e7d84de1a244024e7989da1252569c19524e912a656984a89ceb00cc23b43f587860fd2739c195128d39be89583929cdb09bc230923e9cd7111c1fa4e698d0a117c9304e6786fa3da2732c5211035398e3e88e269cc30c747fc4e5d88820f9272dc46f0ce5394e7f784f69c8f11041f14e4386a23f6a71bcfe91f0538ce0bf8bb88b1b156c2c64e1b8c1e386a715c5212529389e2308f829c4b007c01983709bdf19dc2ad91ce9bdb0d8c2c749e193c20b7c4f14daf940e0b6c5164d8985c20b744fc4d5d85c2287a6abc441103530762ac861d0be92c0e2e885c7160530661209116981703041324c019bde107a5dcc24703dd2ec633b925a97130cfc1f142858cee0a142b08672965b0f0c6064b2788ba124a187c27f06560c3a580c27f06560c32569c7c30fa12a36309917e94f7253c5e0402782ca009c28d884f22f926de34d89238ace19ca48dc311061e093c0f748d5832a276240cc66f06191ff6307855b0bb61622013c16508ce145c286802708b245f2013c7fd07c600cc013802109d637b23fec43922f91ea634d89228dbb133c24a46438a2e119c02d80570931059e307864282cb059c0b28b970d96206c6104165903605921fbc60f1c8d0ade2318aa682cb059c0b283f7252a36e43fe8b9b172a2c4416e855904de1b7430787a9136e0f9415b84391c491b760b38db9162209bc94a8b950ab20b740b28b930b820ade3418b91077e1afc3628695063a2e3c23188190cba1b543ea86dd104213d415b84a10d491ff60b28a7b07ee059c0b28db9077e1afc335867d0d2a1b2c60b8c1b165e30542aa826f05b6118c40c865d100a1f543ad87fd09f60a3c46a8147032a07447e28aaa87ef0de40b3c16514f6206c1fb8db902ca2c9c30889b7109e14742a784cf15a62c045e08a8d1766266c48d816696031b2c59c8ab318762c044e24167832a059a593c3f71b7205941f38031067e0084177810515a628a4365894f1876303c4e2835701de38da1fbc16510360fdc53dc60f0f520c5c4db83e507ce1afc70c8031069a0cfc33581591a9e163a1fbc165109e29ec30889b71c660fda580c19505b6059a57ecae525192bc622f8aeb86aa4a3c572d25f0fd529ee0b283e507ce030435f8033006219ac53d81ef1c661adc0ac831095531184541c45f185129ee0b283e70d7e19ac018884f077e184c32385bd02b23f140e88a7b0d96289446a87fd0fce4a341ab8a1c94f7299c46a87fd0fce4a3453ac35714911ea630787a894e706544e749b78c2236ba4dac35712a125fe3ee878e92fb071c2dd484f8872213a1fbc3e907ee457a499c05b06e924361ab9196909f11641f247a98c8638cc1f4475d8182098a2f9c2e1144915ee32f86610b650fde010809c840f14744864165877e15ec309860f0c22059494a8db91036081c4be83f7136d081e94a837907ee307c5978c051556306c5cd819501222c3c3ab87e9040e16f48db43f78d962a145c98b95162206542e0826f05ba4b7a1bccaf10d962b22103c7430f4a081c1fb8253088a19320b2c57b0c22183c30986b5077e4a5440d816506f241845758c0f18762c04559437994ea25fa0b2c57b0c22206c6dc860f02ca0de42f9875d137e26bc4c4899f032a355c92a8b0e8ebb1b2c53d89968be7184c4bc86130d9625ca1bcc81b056b2604365897a82cb15ec35a86c5063a184440d8db9252a380c3078613077e0de415a85f302ca15540ca8b011cba2ec20b2cafd012205922f9c0ef0d962b942aa8b0115050ad607787a9155e2a9453e8ab1152215541ab826f124e1a1c16d87570ea21fa43ff875d251a0ad42f947a98d96) (ReplayFast.packedGroup 6 0x23ea6b7c23d207d1cfe05d802d20620e2a2fac66b0cde16ca100c20103a617d439f492f8b7a0e9c4974d43810e022c11680870036022c0158617035e089a6a0cf17111934fe6a08d6f1a7e07e46a14d6f83f607f46b7507f9b8615cc6e74d838116022418a91989adb207c83f88a09a8335046b681ff1b054ef634985630b6523ce30a88f29be31adc6f885fea77746a4890841c851300cc0188288a77318542c448398a3e0d9c41c918892471a4c49153b7806211cc0ab9164a76b0f44296850aa767157490653b18116023487953af83c60c5c04f822ea75b153c35a8646a74f31849d38d32a757419c36c4ad78d9a2b5a9c9c3a1075a4e4a9d4c2e105ba260a1e9c3d30bf94e4e9c98d22a74f0e846914ca581a605c408649eb8cea32944f58a5705c228824f5c6750cf62bdc4f58acaa74b0e8468f4ca589ca246633a867b123236ba64fcc9f194a328c0669150a74703340658cf4a117197c33286750cf64604846908a993f329c3228c9e997333143228cb8837705dc0dd53a18cee19d42f649b9a06226e29cfc40322c14d9633b867906dd26e69b286cb13714e763658b9ea737196414753998f0e1f129cbc6450bd9425e84b925ca72b154c80ed01d0ae94e4e68c805b26dd4e461d883b71a254e3e0bb938d846e06e29c5cbd90d922f6a9c4c40d06dd4e1e84b8076a70b1f2426c53838f0e1dfa9c0c40306ed4dfe2069160a6fb05bc868537b9c822bfa9bcc0cd23a126e633a867b13714dde33a86790cf62f6c57480ef13554dd63658f6a9233198c298891893732bdc33a8679182a03bc4dc45398a721afa9b9c127098d4dc60279054a6df19dc33c9054a6db1b345db536b8cbe198c034806d099127964f280ef12d14da6324936784961b0292cc04724b14d9633c867b171e2b2c0778994a6c718349ae536183c607ac0d6535d8ac617fa160c5bb26ba0b04339535f89623ec29aec25125593af60c3935c9aef35dc1d28ebca1b3007c86c535d84a20b040e3535b84a20ae495653598c2e068c98853578a3e0d9c24952d18bb64b429aac44122a51ea67ee87a8a6a711b41a545a18b8e16829a8c4650d3a0464264534f8cf2145c35d534d8d6a1ae411652bb86720f2495d835a841f083c135491788ca245a36fc4610aaa0d5c2ba83c30dbd4d2e928851b09be01642494fe79fb2117c7f3524788c6491a9a4c56323dd4d1e30a8590a253116489453458cf619ca120c2410379225621a8894a68710ec1c8533d8a3e126a99bc3530ae92a5654a88b4a66b00847ca53339b9e37146e8843502ee0cdc1cb8fc2a6530e5c19b817b086a3f0a2e2c5c526514cb600e8f94a653299c53885bf14d5172e53389f5032a277a2e2c5cb14ca171453145cb8b82172c53453278be2242a992c03d00e50afe0e681c9057e061a991c02d06e5024e01c8092a643035c086531fa43607b298ec30922714c5e22092b4a62b0d0c1b9530ba4363f7a984c4a309b14c1e19d842d07014c1601c8072971310e45c45301803a4c0217dc27505f54c06018837284bf08d412f478582ee06e2379c7850de54bfe0c2824d038d4bee1248268a5f310fc1a28392a5ef003c00a8fbaa4ab182492a52eb87b24592974c5150a5e1432716c52d1c5a142a972c0ef24a54b86212844ca5bb0c5415252d381da354a968c60f232d4b3e336850d0a220d3472352cd88820f82897c67b225d386670c85fc87bf0f7c28552bf80b638227facff509ed4af62cf85971e5540de0449036a557033c84c52a3897a12e490d508180be4202950c18703954a4e0458087044e2162944c5ad1f2d06a60d490e31fbd4a1e1579014a50b05c425090d0a50710cc9615281884e128c961527d80ce426a939c3451f9a47742b18392a4bf022c12680c2a4bb10b419d837e831b07c40f6818d0bf9496e07088068e0700ec38150cd82e2433292cc337072e11f41ac52558aba17fa3c9c7b70f2548de18e9236a47f032c039523d8ac6483291dc43502ee3f0a91ac39b1ea5485613886d4a42335ec2cf8d8ea26b00f490a913492af0c5c4ab520d8c1a45da900c1af035a47c618c827705ce0a8247bc42711ed238611c88e0a3df181c2ff41a58c3206928c4c615231147b628a8d5aa1c70c5487151af8a2e46ba8f1c69105d64992797c4251e5d106e03093168833106c35a84189f87167c7e18098a3a30eb401f8072a39f1cbc3738071000a06e28e3c08125fd46b62b2838aa34314cc35f51979d6e49b28c5c0ef20b5460e18c86baa2fb01641b84fe582c23f9482d517b89d6354a8bcc52f0d8945c62ff80ad0b75459e043808d083d457e044808d0a2141864568da520c236ea8adc11505a54536334866b01d5452e2308482a267119c2358ffe9c2315847084e5b8d3a396a897c27723a14376892864a8403074c1004f6b9ed63bc626984d716e53ab63ad88290d493a9e5638351158938c61b284690931254e34c89529c23183c7184e09811a43726fdcdfb1de238440fe8eac9bf737ec0fc81ff1c1137ee6fd81fb1d4d44b605c8262a24b091c2ff511f848e07b2887c05b0b1122460218890a1cf05fc0f950e384f20a827a0c02f22cd30a66148f41185d437619f8034a1a70f9c2af833f0b1d38c600f80331c614346069810ca16f17c40eb434b86960f82850c4eb0935427612881c8a11f110c1c6508b85ae))))) (q (q (q (ReplayFast.packedGroup 6 0xf226c3cd310436083465b826104a6331465c85731242333411f9023198210d46c35023810e205a698c21b010e098412980a9015603346628cb9124234c440b8d87997e3334665862d19820cdc8e5859526261e3a698c6770cf24e22669c6b10cc207dc10493cb0bfe344c2108ce31a360e8411f8d0f279216b470186ed19a6344439a817b216d3436979922a99db01640824cdd867e4e0266ac3ed25c11e6e701879b1a4d331e66a8a388f370ce41f8879a995f1b2c51345738cee19e42b9836e995b19dc359867b0c2613f48488c9d810e3c5c11745738c8a248430981f707d610344998209245631aa0ddc1bb02663374130802f0cbe19940dd80d90cf619d464e8daf05a607242c982a701b615cc33b8d870062007433c86130c5a32b46428caf007a2c141ba8ced075a331a676ccb32046328a657c6770cf2326c6578cc5198240bc21383a122a21c4465f87b3218e4292656c261005e197c33281bb01b219ec33a8c9d1b5e0b4c0e480290cc2191440b85b2960b19ec5828cac99bb197c33281bb01b219ec33a8c9d1b5e0b442b98031003a008c0148613019a031435886770cf2460409a84570a9e31e41ba8441082e027a64ec573003a008c01484fd193a03340628d0118e2115404f4c9d8ae619ec33b8d871976008c01484fd084600c400e86790c5a115c680837519f632741d6910a994f115c89a8d00993b4c948e889210c8a3402642c5ad0c8d06ee642812901a219ec33b8d870ae63214011802909fa115c3928031003a18b40dd8cc5084619dc33c8375197e0eb488591d08377199433180eb01a219ec33b8d870ae632141308023005213f422b8725084600c400e802f0cf218b401e8ca706ea06ec4908cfe8377108c33b867504a617a464e81bb193f1b8439841bb8cea19dc2f485930846197c38387950376327c66e84430d7d33762c986610cbe18b44be82a7207602c43144cad8cea28fa64fc5931a3633748a885ad1a4906ee8158707228606ec9608929054e34348df8cec993b164c6568ca3193e47442d686e1193a40ac9604ca78ae6034433d86771b0e3214011802909fa115c3928031003a329c9ee86e10846017c33b86750cf20dd468992231a6617a469a859322a2347421f84430b5a349c6988cd702e2090c90753dd8e6215ca663c39b1a391c9633a867b03ee029c06680c5192a31e40a08129041a34046538ce71b5e0a9c81d87070e4a3312642cc850ae601bc33d86771b0e0344663803d19620a9c08a81451952336481d8fbd0dce01dc2b98031003a19dc33c892106ea191488bcd15075a34ba66cc2a70162029c0b791171a160ae466c4cb18cea19ec1778daf1a0532162b98023005209843168c8508ae030a642c4cf0cf619dc6c3802300521ac42a780c3088611042118cb1024e4f6c6428c95007a44d29edc03b137244d468e84a3194d44d60668dff876e33fe85d84509963133c037867b0cee361c068802f0cea051408a80e11b5e071c6588d01197633f467f8cd1010203341db833b226915ce00e8f950ae5335666a85970b32349266accdd0b2a33522b9cdff18b61914490864518c219ec33b8d871896007401886750cf20dd462a8573279f2ddc3658bf29bff007401886770cf20dd46ff84450c26191c62a8c63085611149ea8115188e0a9c06886770cea17a42c993cf18ae0cdc1c0878d1f7a043c0a784a318be150c62e53cf822a008c01486b10cbe19942d682d705a646040a0875e9bff00749ea8115006219dc32f86650cea19e49e783750bd231541ca83a918ae31742d68dfea7ab19d433d82ef1b5e31429e9d063089927964f28a3092434f3c49093d327aa34cc6898d1d074e401c62d53d592424f4c9ea86610cbe199435986130b664f6c68c8d0f07460e9c68a8c55028642ac09693d705a54f6e33b867927b311641b749338cee1acc33c822f11fa24ca9ebd225243e08ba9eac6750cf60bbc6d793d719fa33ec1d3900718a14f4e9e986130c8d4f4e9e9889304c2205a9e9c921279e098468c8d3327a64dba490d3d507620ecc69b814127aa0ecc9e78d330736348c21d93d712420ec469b865f0cca09849ed82d127b2021c8c053db887612dc1c5802d102d4f669ea83b30cf64f3c699839b1a4610ec49086770d6609843099091045e3c5c40b53d58cc2197c33286b30c264f6463093d7207a42ac9ea85b3045e348c91283971a6e050c09682d2a7b319d433d839927b20bbc6d78cfd27aa31429ecc3af0732198432f86650d66184c9ec8c571a3e050c81e90ab025a16cc1699225045d4f6644993cf04c24f5440b8c5aa7af19d433d82ef1b5e341a47ec033004223f29eac2610c26191c7ca93d38036205a9e8c02109ca3e3a9e7c613088a191a9e6c05526dd4f2e35886770cf20dbc02d841d067e0dd29e4c445084231cc6878e030db20fbc68851e1847e47829e3d03308364f16009837e94e7278c5398a24894f0df423184a6a78705247fb53c187420e546d35199a34a0dba27fc3ff09fe4c5a6a0c6072656206c2a086468e7f156c349873f0b65224e6a088689087210c449518d85ce4632703c45f09a612026f2c6152331210e42188f911da238c46588d783a60234043808b011202447038de50786052446b53bf8d9648c447c51998a3e0d9c8b34f17803600ac0d74d418d96350247dc6cb0d92) (ReplayFast.packedGroup 6 0x19d4309812905a615344f5872507ce315a392cc85091b17a432343e7988e12942a18c5e80970f9c025813f1961012e33d867507ce36bc17781251942012c6458067091a26e21f3c13d07ce1c943d6c13f1a051c9602583e71916019c4dc81251942123625184a119fa3414200c44319590f9e092813f07ce019c330865f0cca0b4c65691c90b66191435885330a9d0f9e32f86650d66184c8558401025a0b4c9eb83e7190910060928f95004242ac32f86650d66184c169891927ae3e3c64243e787ce4f4410643e78c8a248400c93d10cee3e549b78c611896488462a4217a66a3e3a106c6770cf605f40d741658946044200cc67b0cea0f9c17782a700320834043816503761ac432f866503ee18b40998141024e085c20082d7211a108c22b854f08864f6c6548cd91a1634bc06980cd19d2020c6b744018cbe19e433d848d2342460210bc6b10cc6325c6448c810802320c0ac8e2d211601b49b58217192110060bc82a7205e1c24387904b2032075464682b9202a321a1f3c67b0cf206ec00c8cdd041a021c0b2826103ee100439281292206108c01e86b10c5a115c2a784430f5a45841f589e500ee2424371872707cd27964f29135074a34724f2d3a51a5d1eb65829391222d1c9633d867919ba01bc32f92b30d7d100600c808702ca00f4130862d080204a48818d030846329a200c67b0cf206ec00c8cdd1916083467081650c5a1004322892113c910066458ca101a601bc0a281911a021c9402f85431a0a10a43d686e10f5610041f5844e8f5b34140b880830fc208fc68444018cee19e48e887ac87cf339c80d8c948033059401e819103761acc309822f07ce006406680730dc21c1c60c8c6d0cf619d417782a7024e1004633902f18d131b65828c709833006406683e702ca00f403986e30dde07dc915913d07d631b45828c1898db0f9c0fb881d003203340b2803d00e61b8c377913d2456184c3598191045e06ec636813307ce07dc00c80cd24560fac0b2803d00e61b8c377913d0cee19e41b78c8e98db0fac0af86770cf210041b78cb28803022c905840102b1306633b86790f5b0dbc67d401987ce184c3598165032208bc0dd81f70f5a04d4099811f183219e433d8105003201646364c198cbe199433a867b05a236bc97f8ca118e233e466880c505663062636c6b123be115c63c854f018a48ac2208c928f5b197c3d68c9511fb151435f47ad87ce27923cdc3451f1d1b668c082d088031ac432f86650cea19ec33182ef0282049c16b8e2d21190f9e0b2803d0cee19d433c81f7124219142f48593080231e469a80c507ce335c2d68d1d0736344c1b783eb210d0f9e06283e68ae740ac64f44018cea19dc49085e902ca03341d084010e620e841d686770cf207dc37186ef0db20fac1f7836f1a22343c21f806d195910062c98c7f18ea16b463683e78e62408496041658cee19d430987ad0ae60f9c222816512420eb466985e882cb0f9c06687ad0ae6082447e86770cf63c5c130862d02ca1e6c63b8c7323a21bac3d9844d0846109c20080c298ef1eb42b9820911fa0f9c0b2879b019a19dc33c867b0c5a016c0d7817d18da31fc2159055089a31d43d7859f208e1b94499d08910211e6e33b867907d61e6c02d83768f3703343168c7323a21bac3d98c7f085611420b2c3e7088a1eb42b9820911fa19ec0dd86b10cc219e4331861303ee1e6c210893307de0fcc68885ff02c924ce066922a8f37033433b867900b634321f3c7ad0ae6082430989330cee19ec2b98f170f5a09843cd8c7707ce31e463f8437086a31ec200909a87cf1e6c63b80ab037615cc3d6820911fa07dc1f3922b07d6326c6498545196a34b421b8d28996b10c41f88d1a9927344c1f88d268f3715cc10487ad0d6219dc33a86130c5a24842f486450b264d246698c7919ce108469a839b047e1e6c68e4c778f5a15cc63b8c790cc2191463e86770cf63c5c32f8261102e16cc90f8cc698ef07dc062922b0f5a15cc10488fd0cee19ec78b866104c2184c1f58c9318f231cc322803f18fa17fc63f8e0f18ee0ce403986e10f0e472c40b8c7499270fac3d68573041223f40dd862d07ce326c64983f119c6346c01c80730dc21e548f04c938cf219ec6ac89e51925326e35886790cf6198c0b243e78412198430985fe82cb391c1f3816502ae14322b9c7ad00be1acc130861303ee08bc635808b00fe031401c8cb700e648ac3708cb9198a15cc2a28ccd197e33241f88437198610e48818c9b02e21f841228243197a32d403591de99731eb46358cb7018a07dc91583f3197e32dc3d68c6b018a19dc33c81f70c5a0dbc1f58ccd0db210ac9e94cb78f5a184c359822f0d6219dc33c82531242191465c83ad074232fc660840106de107421f90908f5b086c6c387ad196e0eb49e68cbe996f1eb46c38d3104360834309862d1b52026c02a8cbf196e19842ff8ccd1c0610ac6618339204536a63d6806d1b0e111435886770cf20984309809f20aa105c21f916899bb014408249e58cf219ec4f247ad9b0e086c66083a1084e34c41068cb70c5a33346d48cdd198617c419d936507d61eb42264cdd80aa19dc33c8cdc9b53086c1068cb7199a361c66083a1084e34c404382610c5a32fc19b9023198636a4035902d196936a66d490a58882030a811c3ed19aa17c43d6c7ad0f2e)) (q (ReplayFast.packedGroup 6 0x37246ee80610466033c2158637249d00466ee86370856033c2c98233018212741c48dbf00c205bc0068dc5049a371c9899218801b05bc03082b300164124829872d002206fa005c00b001a437a490c637019e08cc128824f1b8a371c6238dc312523f1c648438987122482674c08302f64b2262fc2330492092c6e28dcd02f60acc264c1bf204e4a9a12bcddd018210d421b84311ba237646e9838904ae158c2958d6284af14d47e641f18862095a05ecdbf02e237640b48dc10166164c24e817b1bae33a46e6824b1b92377434c80c1017a02e463284c9071234b462e8dd30be2317c6e18183006a039c4188ddb03e21ec41dd8d3c99d308cc0b78ce89a5b164c0e880bd017231942f7856326c6317c92a86731b8609f485e47858b26375c119804f00b634f46e180cd076e4c94370902b1a5a371c12687851b8934b66e1859303a234346e282491b9234a611381f913a1349e163811d01c640a2686c179047606e2654c49d094a32a2685c4bf1bb134262158dd493cb04fc6e7841923f2375c1d48a2e833312741218d091ba210ec0cc8d0b0b2627920ccc0670e561cbc82587271f7a044408682af0566000c06b91d91b9a022481e91df1b86030c6e3824b03323722685d2c1137900560098015021a409c0dc4d09893a090c2cf843519f2484c48483851ba6373c19a83fb009e49441b84cf98f1a1e3c7de9019021a00440dc4ce9856625940df4ce18b5a47241c64cd980ce030a66ac2a7058e40bc6df4cd3810608f48244cc9994e374231acddd086218d46e94cc78856377231ac119194e18d2661d04323a532f6199816f1b960af46df4cb98c6e377265bc2c71b8932d60968dd6996304a46eb4cad9b92033c11c8637244a09740fc8dc6995304746df4ca7886a3772644cdcd18b30ccc19349bda07a370a0ddcddd18b204946df89bd1b9204f46e58ca71b8a04fc6eb8435200e373c1cb92c30f1a411c7de87af03760a9c1568dcd04a232220ddc067021e04448ec816f02e202246e68dd904a249f40618dd5088206ec9554ca7847210d42cf82af037a1cbc3998fbd0f224cbc08749bd98b210d48038dcf027e375c1cb92c30f1a1e3c8238fbd20321ebc09e8dcb137a3714121859f055e06fc008810e937b401c6e78ca7054e26f2653d2a7022237040538171011242346ec8441087a4bec6e98dd50c5a335262ccc590946324a64fc0cd00e5326e153810e992f402c0be9200992b0e841ce8d3d192704fc6eb4c9183f20972646c0cf0f2a1eac21a83a108a132269658f94937b26f47ca4c87873e18d2642c23f03ae479c31246359f623742311c90f061240bc6e04267860a18d412782091a9e099c2f7862d0c463772641c083267532068df8dc098f715046ec4001837a3ee4815800111cd31de2cf8435208e1cb41c08c6d802a0262623cc4718d3033c1218c67874222525c4c3fb1711317e0fc880c98a70fec6e741f198a607c406785451ba9314e3188597046e314c6e0816918b1314e6298dc712521ccc3bd86250bde17c46e98c5d8a123f32629c44300ce477a3d8c0a70b2e24a4399877b18a617c43d88dd298b304946df4c538c62165c11b862283e318c42cb823718a2020c040800d1b8e37047e481b90612093c0fb873303e21dec2f7862498a308dc0318fbb0dfa20cc808817502f61f746e181f71b8e189431a91bb1fbe17bc182891a8f6302cc3d88c49887e01b43188597046e477c6e3817b12523f24399902b03f21dec3708dc30c4a17bc70183fb1b9e4554623d03d1a791ec63188597016608dc6ea85d71ba201b421f83450f6231146e691df1b8e24a439987b30ef64aac31283eb0bde0f8a622c17302d637642848dc08f630d1421f86311f3e0fa41f585ef089a43d43ee87b098330004006912680eb021421280748e9301e469e410b821636fa2ebc7490bae238231fc13d1b95175e31b82390b2a109c31f86370b2a0e7c3fa86cb0bad1d262ca82390c6e109c3a487950c512c165608d3d025a375c1cb90071b9d2b061d283a11bae04be2a08dd4825704ac0978d3d074a375a200c17b080202646e8440182f6090c81e8dc303f206e42c991a91ba617c420089eb9baa279699a8f92880318dc2004921848a10ac1c5838d093a12fc2c98dd902e6246631485270fb22022484c59f066e10d41c2419982f207e40cc90650313062482c474b8856033431b910b00f11c9630b930c8db3450424a44b5896a36941d08f50896b0e541cd8db4895f12d42578672897b12e425e81868803033c3a543e7998a32fc1f98c6a851b06ec72783f11ba906ee1f983ed1ba5012e06690bb19a9006600c804b037604cc0a08127188a317462389b90946128462b8c5f00da10020ddc01900964f5432f866507ce06ec1698069195a115c14686b10cee198432f86750bd21d7c2dd428d8032012c1f38c5d18a219d44908c610d4628fa0ddc04b00324f5432f866504c201ac0dd864518c2224c22b91030db106ee1f38019009606ec1308613051a3214392428d98a24f5435886610cca1acc33c867b0cc64f5c912921f010e33746268c4b028a31141469103058e153c7168c53061a11040ac8c630bfe316462485f105ea2b02392c04b00320f9c6288c5d18b6315c1ce89eb0cf219ec2518c47023e31149bb84d313d10f9e025801918a24f5433b865f0cca) (ReplayFast.packedGroup 6 0x6666ee8233089a00bc0e381991ba610fc2b3823f1b8e17ec0188c65050616320ccc567089a08cc01783bf095e37340cc8ddd047e371c7ef860d22a60722257c2451bb906661788933054e113405880d1058e36fc0cc8d3d20761c2438a84af088637746ec823f1142371c1848dc0895f00a44b24199926611341638283006212bc6ea81990876371c18480eb08e20e2a257c0b1126611341638dbf054e034415c903b1f7a1b9c87182c905060efc6ee8567089a0074017823f047218f46e38dc903c612bc0d887da926711341198573805e071a2b3c44d046600bc0e3844d1bba08fc6e3890f048a0cac6e644bb91b236fa244c0230052030a226cdc504863772140c6bf03bf199c2fe41bfa06200cc1c741bb8b2e090c0dc87330ef606ea0c2c1750066007c63285930ace06141538281136e1a6c0e184bb0b6a371403d8243037e34f481586e11f1e375462491d10e62373c6e1858721b20dd41c58fb10912030420e8641245d06162c9802f00563194012811d253e375424e84bf0d32205c6ec921b0306061c12584371b8e370c6e28dcd02e624cc68640258b2600bc00f8c65189200946df811d253e1a6490d8183030e371c6e18dc500f634f42b98d0c804b10ac62485670b2600cc6328061004a077c6e28249030a16b42d892ad1b8e376c041823f0c5e1bf43f087dd0f5618942f785f11ba610fc8ee83e308da0fac643844c83bf009462481750056090c0ef8083010a371c6e9824702fe10fc6e18cd91a7a15cc0dc41df848601842158c4902ea412437e872d0e761f740df82b31b9a092c19882f10c5218b413581f703be41946e34025805600940b8816f1bb2373422191808993090c252859f099132de0308063196e36fa7dcc42b086a10c46ea8dd11ba6023440b45d9a42e1762257cc4918ca47446e7904300e60e841dc83b71ba2376c6eb84110b5a12bc1c74eab885609148244e4f80c6312415590150e5a334c0b78dbf025236a686b8dd69b0f37340b781271b7d274612389d09267448c397480d86f616dc3228dc50b2609a4904824703ee4d8c6e3880d265217c46e78b891ba5001e399902b0f221b841c0800700ed1bd61d084350dea05cc0b88dcd1b7e092c49985931b0d24ce12583a1086a24cc6c3cc4904d204a43168dd7093e3e8c1c149338b3e37141638d8c8deb0e84624843500ca08fc04187e10dc224cc37a859f1b8a487c9928dc28deb020c11f843500ca312437a493380ca312437f87910fc21b841d08593126535be2f8862a9ab348940e48dc702ea353e11f90b69a63324c670d2fb1b89324e2cf8ddc8837106c1bf496584663362120c2b312ca090262cd0191abd312606688e693d70e5487e49e5807e1c624e8c20920ed246606588e7819e34f2404c0cb0e611fd62d681c88fb700f46e147b18e221e441c147718a3612623b0c435086e10c46e88dd926be374a31fc4a50705189e0078dc7070a164c91245d98e62370a132c20904c91636802838a87470a9c0e342e59f760b363f0800511cd0ab603688930186477c11982510496371c6e28dc9010605ec62981b901964b2439987b10ef60ee487a8dd50be231246e941bb8486108c31441b58b2a0e9c9c38382833308fc6ee4165884e00f41dc8c9f0dd61ecc066863908a1033e09e81991bb606d46e8813f1bae0e8c0dd80cf1b9a372c0b281251b7e0ab44fd4165854e06d46e881991bb604fc6eb90071b9e0cdc1d181bb019e37340928dbf02de05943888791239637720dac1250376033c6e681991bb6224c6df82cd1bb204fc2218dd7211a3724172813d1b960ab40da42e58376019c0cc8ddb1126030c8468dc90466033c6e6863f0ec21dc40b782ad18b10b366df82cd0b2606ec0678dcd02de04fc6eb84a105ca1f6c29389ea85cb06ec9128dc71bba10dc0cc8ddb0fba0b9421d843f1baa374c31791e085cb1f743bc81bb244a371c0418ddd086e033c6e6824502de01840cc8ddb1126427c84681cb1b920a9c31892a90c4e47840e98dd31d560d147c98dd4859b377421b81bb019e37341228dbf02de06646ed813f1bae1284166843b1baa18bc48c42cd886e06ec0678dcd048a06646ed8893211a37243188629224620220ddcdc51bba06646ed8597048604fc092813d1bae36fc6e586a3055e06f439987f9200e165c6e783af0baa40f483f41b586660b920ccc1bb0332371499a8ce0833327446e681b5027e401c7ca8dd71b9e049409e80211b7e0b34159816f1bba27ec1d48dd503323e3a067cf95003e09440e480cf1bb616b40ddc1bb1ba1033e128801f0392013c6e7804d027a372c2de80cf20fe16346e88399146d033e033889304a2030c21d8dd51bba18bc21189e51b92033c64986a3076a11443d787f50bb244ec2b78593242e41fc19e804f06ea49441c749e580ce224c12880c3087616f4423864725f527464f289d09a5f44ac1c64d2d87660e3419e8dce93a3019c8ef8dc7047640f46e18177036a04fc8038f95024a04f46eb8dcf0036008401b8dbf1b9646041578dc9044e06dc6ee81f90e564ccc4e887270716066c8c8835513a9279621f8dd30876375480389e498a7165c6ee4c478b260e246ea824d1b8e09246e48ddd00c208cc060921919a61f7482386290c5618b431885f11bb6374c2d68dd1070a0cdc629845a871309346e380830492))) (q (q (ReplayFast.packedGroup 6 0xca66ee80310c6e37548188f8e84bf092c1278dc91b8e246464140e3864a083c08782a701c236fc030802f0b5a417c97f81c71bba376c6e48dc704a218c448c8dcd02de038c90c831f0e9e097a192c329064a3732194c0b3041e164c08782a701c236fc018802f0566371497f81c704ae0e247c78dd4864b108c1078031004600a406191df04ae37747c78d08848b03846df802300520912107c031041e0e32122d0ff1b9a42341598dc4841f03846df80b101a2108c221843f087637646e98dd502e202146249033006212741c7410f821e110c6ec80e11b7e108c0b8843b1baa312406880b1087e374c042903e821f00740878f951a79043e1228dc900620e2c238849d071a03846df80d1021e12c46ec817102263ef448c859301c236fc0588c65239e371410780e71bba370421b91c6821f09146e4891900620e342c9838b0162375c0878fbd0dce473c6e285ad1bb60eec03c42ad923201e2087c0e11b7e034424e810e848b03846df80d100621224124824b048e37146e68dc707160e3424e8593253a03968138d5e81c7020c0708dbf016203440b780e31b9203946e2824903e240fc7dc8ddc83e3092401783a281cb03846df816f0106018405882b303e2108c22180b71bb237743bb92a881c703846df816f00c202c4068803101c6371415980e50846110c90c8dd9055a3772071c0e31b8203a407380e11b7e05bc030802f18ca083c12280c10846110c0e792191bb2377415382ad8ef24aa2122cc6501c6370407380e9041e0ab46e98083048a10c46ee42ad81c6370407480e7006200bc632843f055a37141078393093a046c0708dbf02de02c406890a925390ab621f81f181c236fc0b780b101a200c415980e581ca1dd419440e5a06a1cb408990c11abd038e0708dbf02de074403080d1028e038c0a984f1064a0ab46e2817b03e2374c7e685ef01ca1bea0f8c0d101c236fc0b780e302a602c404184f1064a0ab46e282b302f600c40f88393093a414c95383c520b907c62c981f11bb90c96221843f1bb213cc6e942ad810602c40708dbf02de01840e8814701ca48643ee8ddd048a164c2d785ad23ba376c6e986310be21892122c0e11b7e05bc05880d1006200bc1c9849d0257414c08dc2a7039503962118ddd086e10c46ec8dd324e647743378fce81c703846df816f03a2020c03080b100621c3405b8423089a0e34211803104ae0e2a070cddd048a03946e482470492371c6e2811b0e5603842c9892881c3046c395824501ca37241248dc5049637341238dc701c2374441282ab0b19038612280e51b92038412580e3018200c41c98fcf22dd046e0708dc1048a03946e4824b1b9a091c6e382f5049237140bd8513018202c4068803120961c540ec81530bde17c427883e91ba5039612280c101ca038c018802f18ca0ab46e2812b1ba2083c1c9811b039504ae0708dc1048a0ab46e282511b9a09346e382f50a26246404080b1265a34f402f8435016e1ddc0958dcb06660c92095c0e11b82144c04080b1005e0af40e5859302561b5a156c9190a26091406080e11b82020401882ad1bb210dc2008d3d0fb6374487b89190acd1f6e48c859f0acf20cc4de44018a26018c0708dc1010202c437e9019080237441668098880309140608400895f0eec6eb44018062045c1c542ad80620ab421584351baa12bc6e842ad80c62464289824501c2370404080e501c602c401886fd20320ab46e6851300c603846e080810162412412280c1006243846e8859f18ee22740958dca855b03041278dc702f6100404c8d3d055a3742289c245018203846e080e501c602c401880a7016605b40b58dd91b9a033c1288ddd1a7a37141568dd1112a0e9465842ad98ca0ab425f8ddb1f6e0e4a257c4bf1f1d0f3664a88951a7909160148023018609146e287db095e371c0708dc101ca159c6e88443087e37642898dd31bba05b427985f1079a29722b3c80d1baa09146e287db095e371c6ee817b084603846e080b10132167c3998c830f2205b42b38dd9067620462208dd2901b1f6c2578dc7084609146e280e11b8202c421d843d1ba237746ec859f02da320a3edc2451b8a03846e080e5189237546ee843b087a10e46e88dd90a26374c2cf84f3019e34f40658dc90252375c24f880d022e3092257c423048a37140708dc1016212bc0b68dd9088610f40678ddd1ba2375469e859f192a1b422c6c1271b9512be21182451b8a018c0708dc1010202c437e90492032411c6ee84af087e10e46e88dd50b3e31b42b345738c5a09a22b3c423070220441ce8cb51a7912be0708dc1010202c421182451b8a018c05b870d1bba412482380d1005e374c1e681f505e222846ec84431ba2167c19d8b0507010f366e98ddd0846020405880630dfe1e7482490470dfa1f742f7863d079a13cc6ec8443087a37446ea859f067618941c0844707910f362118031003a0f341e5833907d60dcc6e7444d8052008c21180c2848b04542b9420f8b5e16c433940b1816237720ccc02f039102c62b3844d046600bc11f82391b8e372405881c9016b454c303820e81631134119802f038e159c11f8dc70bf608e46e482451b9a06646e8844d016a02c4054823301a200bc63282a705060b1c16486731b7e11d40e485930b66239c8a8903b1b9e3ef47c888710dce37546e183a12649) (ReplayFast.packedGroup 6 0x1cbc3b1824b1b9a31246ea80e5024e04a46e58dd705561a8c1dd82e30baa01dc145856f032e00dc01f8dc3035e038c6e740e59b7e24646e482491b8a092c6e682b31bba165c1238dc7125240ac370872f1f7a31246ea80a7048240ec24e800300ee0ecc4678dce81c706147cc40e1989237544498ddd102e030c6e8843901320cec6e940a584a202946e380e11ba202d62d681bf039102963838431077e02946e492ff244a0a9c16380b50c4636fa052c08b010a002c48c80a51ef60b1c65b8dbf0fc205a49058dc0814b0944035878718ca164c2d685a70b56374419d8385070212746938dbf103e376464a80a481c309443ca8735086217c407091cd1b86038c90b40e188621df42f886f909e21e546e480e101c7164c31540e18be209443838735001636340e4817503b20bc47ff8cd51b8102c67ff8dc081330e9c8e5402380d6497c6e386e10f2a224c8468dc91bba18c421891e08017038c6e88ca71bba03840058dd9004602646e090a31baa038c6e8811b1b8a039405880cf079903860f8811b1b8a038c6e880e11b7e02c409581131bba167c0068dcd0496093c6e48dc7124224a46ea87330f22484c4848dd31f22373a089c0c103e2046c6e2800b1bb2038c6e880e11b7e03440538c49123237546e48245048e044c6ee8dc70e1e167c62c412b9bba04ac04c8dc1001637642848dd309e207c408d8dc501c637440708dbf0162167c00690931b9a17c41278dc6825703040f8800b1bb203846df80d1014e312448c8dd51b92091412381131bba371c3848797041d046e0058dd901c637440708dbf033204ac0708dbf023609246e4891904a237340b78c46841f02646e080e31ba213c428486f91ba504ae0708dbf001637640718dd10256066625185431bad04ae08d82491b9224640708dbf04a237340b7824d1b8e020c05880d1005e04aa08dc1f10236038c6e880e11b7e034401780cf1a7a0e840cc859307061e347de8c9b038d07c60718dd101c236fc2518dd70016150c6ec411b80163764011802901490396011802918920296061843d1ba9002e017800b1b8a029412883a300163714052825101c236fc0b880e31ba2129404c8dc101d2039c05880d1005e319486687110f2203948298083010a003c6e38dd3070a0c242c9890f039e17ec164867281cb00bc08d40a5801637140178dcd014a039448c8dc90492046e08d8593039103966e680e501c6374406880e11b7e029486687110f2240d40058dc502e2129404c8dc101ce0184058802f20a6334c0078dc7070a09342c981cf0d2e0b42072c0e31ba203440708dbf014a43343888791206a002c6e28171094a018405880e520a6334c31340e5813237040748c651232372412482bf0b26046a052c00b1b8a07c46e48919054e03846df817101c63744252802f0396311c0e3400b84ce37240718dd11bba167c07280e11b7e05c425280991b8202c41078083014a002c6e3800d054e37341848330841f099c6e480e31ba237742cf80e501c236fc166820f02360a9c15983311b9903960718dd101c236fc06882470496371c6e682b301ca4332166cddd04ce37240718dd101c236fc06882f1059a092c6e682b32552429c86642cd81c637446ee859f01c236fc0b884a5013237040588023041e31246ea90371ba633e440f412f8b3e04ba133c91901c236fc0b880e31ba21294058825f992604ba107c0e11b7e02c40b880e31ba212940689032825f45b497b838481d710cc83c40999bba03ac6e280e11b7e05a40718dd10162167c21a8099025e372448c82670566097c6e6412f8132038c6e880eb1b8a167c0708dbf048e092c6e38dcd02f6317c15984c90946099c6ec8dd7189204ba04cc0e31ba203ac6e2859f01c236fc06880230052083c04c8c490236030c6ea82b3087a10e46e68dd91ba6430c6b6409981c6374421a80eb1b8a03846df81690102018405886fd20320bd46e487db01320b3469e42f581c236fc0758dc501c6374421a81690162020403086fd0fba167c2b9862884cf038c17a8dd0841f038c6e8843501d637142cf80e11b7e05a404080b101a20a9c81f811b81c637440708dbf01a2008c0148c490186375421e84391bb223646e940eb805e03ac08d89190816372208dc0eb041e00bc08d8266841f038c66440eb81c6374401780eb04a2083c0e382a70649083e2c980e31ba203846df80d1004600a40178c491232030c6ea8dc9087a10e482f8dd91ba60a9c46c40eb81d6376c1078c49123237546e482492049083e2c98dcd01d6376c2d3820f01c63744192cddd05eb10d4133c0e11b7e02040b480d1016240fa107c0e31ba2377421a80e11b7e05a4040806101620344018802f054e07c46e48919038e4bfc37b86fd0182371c38a87dd05ea054c2788d6307d235bc6e940eb828e038c07085bd229a17d42d9866d01d5043e21d8dd481c74cb469e820f0b26043c15380e11b7e02c40188c6501c637141598dcd04ce029c0b881691bb2370422180e701d246fc6e3817b037240ac3708079071620c425884af1bb5099e0718dc5005203846df810f05663734058820f0b260c9412f82a70652372419888171baa31240308c831b8e46fc6e080811f761bf40bb87dd04ce370a194c0b112320c9410785931906371c0708dbf021e0acc6e682a71bba0ca462880811901)) (q (ReplayFast.packedGroup 6 0x23444081bb1ba505966e380831892033c69e805f049637746e68d871d55052e0718dd51b9201d40368007019e34f40a58dc30096371c494872b2056412c37081650386374c04680c3049637746e6842b1c9d070e0a58dc30096371c6e4800712521cac825902b0dc205940718dd500ea01b40018ddb019e34f41df84251c9e373412580c3110206ee2d286051bba17c4442416582f6372403a80c1087e374c6ee90751a9d012e0718dd51b9201d403680031bb6033c69e909102ca21c421f862d1b9e374c01f83ad0095052e0718dd51b92001c0a586e120564b046ee414b819e34f4624873081c737240018ddb00ea10ec0718dc500da42446e3817b0c8a3774003826904d6092c0fb8dcd12521cac397904b0fb2353c0ea8dd31b823ec424e91a91bba16949b191dd18ba13c42948dd881c709242d6929880eb000c6ed80e30c8a33840018ddb01c6191403a8dd1019e34f40dd8dd3037e373c1cd8dd10006376c03a80e30c8a06ec6e981bf1b9e0cdc0a58ddc837f0fec22d41bb9ba2000c0718ddd086a376c3228007067602a41c08789209609a4135824703ee371c0bd8d4e829710d47e1923b02f6370c4e88dc68153033c69e83a50151038e03a8dd11baa052c6e3808b211a37140718ddc829707440a58dd31ba2033c69e8dd5074201d40018ddb03763714208908d0c0a4c9c6ee41bb800e033c69e90830f1e40644944165848e09920a5c075011a42346e28dd11bba038c6ea410f848e4b5203acdd1000e000c6ed80c1084601d435a86b90eba40941348ddd1baa18b40718dc527ae043c6e984412529043e0678d3d074231247d1908281c7090c0678d3d1892319a03acdd10eba030442381f70006001c21180c11bb6033c69e8c65204a09a46ee8dd50c5a1aec10582191b8e370c0bc86f5190a37642f8881080d30e8464f4025888a0eb4146804b0672327c30e86e10efa0f22003c0071b8a164c0018ddb1bba167c6e891a9004a375432292071f3210ec1358069228d00966ee80071b8a167c6e885932352374c218808500da090c0678d3d00be312401282472122098c1348443041218b46ec8dc3007a37fc6eb8719006f05c40948dbe804b31240018ddb1bba001c6e2859f1ba2164c8d48dd3019e34f46e380151b9e0cf4818838e802b17c42228431007e0eb414683392576408c2b790e8800f000c6ed8249000e40946ea40078b26000c6ed92251b8e377411f808304924a6400a8dd1019e34f490f8dc3007a07240ba842300be002c62486f51bb234c422086411ba60cec3ae81f727ae356418b87390e7a412c0ab80170f3a1bdc6e0814b0df1000e44980030b26001c6e2908d002a37442ca8ddc802b09240678d3d0222043a003cc530007000c43f800300da01ac2de85b68007377444985bd019e34f400380031b8a16dc03a90910186371c071824b010624a46e6872d20561b8403c80cf1a7a0ecc1dd8dcf1bae43bc3b088dd1bb1000e0038ddd112616f40678d3d211a00546e885f5074e00946ea8439087a374c6ec833b01321e4437580032016370c01e80768007033c69e833b01321e4437583a711261a6c0018076804b033c69e83a71126002c6328c4902ca370c805817d0d36330c6e781b5007e1e443758c9e802b108c12488930016205c1c38dd5002a00dc7d981c3004900560678d3d0492224c40b8dd5077218bc6248cfe800f224c0678d3d002a37148468249243e370c00381651ba2205c0888dd4830f061c0e44165819e34f401e915d1ba610e40b28dd4802b377444980cf1a7a090c03a90910186371c071892920561b840dd8dd1086a00520ddc0cf1a7a34b4067874880eb090c44980cf1a7a03042118007002a374440b8443087e37546ec8dd30c5e0ee403a81bb02da05cc0bd8dc11b9a371c184920502ee370a00ac3a70da1001e0678d3d002a001a001c0cf1a7a002c6328003007e00f46e78dc3201605f466182a7058a12ea0dccd0b1b7d06d62138395215d06666e28ddd18d2239a088c1111bb210a4624921f1b8600f46ee81991bb60ee43178cfe833306fc3fa41118886044412492988223470c6eb83b7088631946e481990726127425f84bd1b7e0ab43708707039607241538251022205bc6e64199a386375c1db8c49066a0cf41a28dcf1ba610949128dc71bba18dc8114197a42e370a0c2c919210904ae48c8cb908a1046e6e7803f076e32e40258113a352374a085cdbf02de042a072c55d0b1d038601e8239123222540398dc50dc201ac39a8239239a22546e3925f1b8902a62a68dd680d3147422d401580d201bc48c8dc91892375405580a91126038c40b909b01c237746e88dd90f1e16541d390190fee00540948dd7024e372c35181b50baa00dc002803d0ade06e46e18c971b89005624f8cb0800f224c6248dd500de038c40b8dd1074e02ac0548dbf002a128c2528dd71bb2050484d8dcb00d637142cc82af000e06f200acdbf112631246ea806f01c6205c6e883a70156029c05480e51bb2426c0358dc50b32005467c838081cb36fc4498c491baa01bc07188171ba20e9c05580e501c218fc03585991b8903961d3878d0f223ef4375814f000601da071cd3d123237240558249048e37746e28dc70b2e24a40718dd1074e001a071cd3d123237241248dc51bba165c1238dc7125240ac37087330ff2) (q (ReplayFast.packedGroup 6 0x540008dd10006001c6e28237019e34f448c80111b9e00fc1d69081183202142c98112802300046e8833d0046371c045800d1baa00046e8806d000600dc1c691df01860e2c0088dcc806f00046e8843f1ba60214025838f0b2600da025c49d0006001c6e282371232033c69e805f002a00046e8843f1ba6021437f87df001a3754221804a804700346ea80150002374400180071b8a08dc0678d3d1232017c64192190b261f748d48dd31bba17c4878400d800237440678d3d0006246403585931f32373c01f800d1f961e62006c0011ba210ec0358593071a0cd40068dd31bba01b4034802323be371c005882b09e215146ec816d02b23702035c00d1ba637740008dd1087601b4034802323be371c2f880071b8a05ec00a8003046e002c494872b0e66412c3cb877b03b21894178862d08b60fac1e584f1029a02c2034c00d1ba6021401b8003000e371411b8919001a374c04280cf1a7a017c00a80011ba2164c7cc89e51b9d00de00a8003000e371411b80cf1a7a246402f82e4804737340b98068801b00046e891a90b26001c0008dd10006008c6e68345087600546e2823712323ec47e0849d001a36fc25f86c6804700046e883450876005403680cf1a7a000c0038dc51232477c6e38f8f2352164c05a892919d2373c815803f0dc248fc1d88dd7096e4d7c6df81711bb100560008dd1198e375400a8ddd0862044a00ac0011ba201b46ee84311ba640e42118003000e371411b8919019e34f400a810b1b9a477c12b8fb0802b00046e8800b0c6a047425f8dd9086e3772000c00b000202cc0118037093a18d408e4001800e371400a8dd51926033c69e8003046e000448c86d1074a375c0948dbf02e201a62a28dd88003001c6e28c93000608dc0678d3d1232002c0118037093a04741538000806f329c00180071b8a08dc48c825e804737740678d3d0006001c6e28dbf002a375411b8919112a10d409783a5094a31ec6eb401580060664003c003019e34f401b82331bba008c6ea842b0c6e00546e88c8d000e164c3144007819e34f40018919006e08cc6ee824d1b8e09446e680231baa00546e883a1000e370c2eb8ddb010602e400581111b0a373c01f80cf1a7a0e84215891900d100560118dd5006e09346e38ddd0182000c48c80cf1a7a01ac94485ad1b9e46a400a8dd280d7377400180231baa18dc12980cf1a7a376c32683b9147901a603490810dd232f43a788e0800f020c02f803d03f205e403986e10dd21cd43a791cd20ca001c12d83210c3e1f82011c037049a371c6ee80031232033c69e80991bb618c40118dc3226e001c2f785f10e9a374c3728b8922aa373a011c003006e377404c8ddb0c62033c69e8251049a371c119806b1232002c0be8023257e373c1d99155147a02a437480a50e9e09740e98a0b0cae151401340a9947a4d248d48a390b2a3742052c0cf1a7a2e246e783b31475008e0be8003019e34f401b824d1b8e377406080b900d6002c6e985f1004645546e7805b006a0cf41a18dd10c0a0e9c51d4099806e09346e3808304a237346ee82330006033c69e8c65013237442d6878b224246a41a48dd30c0a10c42f880a51b0a0a9c72d82c51b7e05bc38540a59b8e094c0524099806e09346e3808304a237346ee8233000624640678d3d00be10d407180991ba62e2419f83fb1f2217bc92a8373188a016c37e8dc30e76473204cc037049a371c6ee85f101c6026406080b90006033c69e800b0222370c05480e0822301ac0be805b0b0e361401a85e9035e0d0c1a0869104ee4d12071c0cf1a7a373c1cd8099006e09346e3800304a6038c6c28d291b85038e0678d3d1b9e0e6c01f80371bba10d41268dc7010609446e68233000624640678d3d210232f450d4099806e377421a824d04a2373411980c1017201ac0018919019e34f42c985ab0b4e07140e080991ba602d48a88dce816b06fc9a48b888133377421a8dc70106094c0678d3d077e17c43028a0314760e6c6e78099014b370c11381f913b5026648c80cf1a7a017c0058c6500b6161c6618075035e06b413c8dcb03ee28541998323202501d602d8587052e330a01bc06b00ea375481c8dd3013200dc6e8409980ea3754035843b018600b44498ddb0b5a448201bc0751baa01ac01b8dd9087a030c0678d3d158221b201bc003019e34f404c83a51bae377401b8239067610b40428919019e34f402f800b20921bf48238779014a207c1c28dbf19520af416382a71912372a052c2391232033c69e805f22d61b842c985d8813310b404280031232033c69e80991bb6377411c80a50dae42042c9803d032d02960678d3d02e63734052909481330cec0018919019e34f46ee80b5013101d603a80cf1a7a376c1dc80030c761114129864d147902d63c886eb00f101d600180cf1a7a02d46e8842700ea164c6ee82390c6e32343144075816a37440018253019e34f490b8dc3007a01a4374874f195a3772003c2351921000e0678d3d1b92000c6ed807501c637540038dc5049216b4088404b8a4e3762003c0e31baa31246e4807500da001c0a58dcb02ca42440258423088610fc6e18dd91ba6377404292c1048640640e141658296372c0718dd51892372403a806d000e000c6ed8dc7010608ec494872d203205940dd80c30846110c6ec81c3824e4a946df41bb9b8e) (ReplayFast.packedGroup 6 0x29c44ef825514591bfe25187b08dfb400c35b85888df7122c7d6469185d61a4493844138826458237cc8770d891bde25283348deb18342b581e10bfd1bce18b81e320891b5e0ac83128da302b40d982ce8d8f021c11388a28d471284190469b8b822bf22d5c679217d100601384008a5b16ac7d4446d809e0dda1eec46d098d09060a382410cda4ba2120c14707ba093c92a8241027e04c409e85ff0d6e18343038fa50a5a195e29792948a5b051c8f6914f04a2093c125813f2336049409e86570bca1714002852d13ae277c26989d48caf013489f452d9e723a0c78090b51dd90f7603383dd248a030a1eec3dd0a2a14b428746438a3a190622c841c8c7f19ac33785b4883b107412c84168c6b03bc22f83571d090ef62688fdb0f260ef2317c5c30aa64cda314c6690d7d189e197926c8c4b08042dd46238bd635c230fc1490a6d17d6566897b02922af205ac6b90d6e02d22f8cead20b5176600d93228b2f0c7c2cb45d78d7210ec3af45d58062008408245c7944a16be2e78a1a8b57423c98743238d66386c2ad83651eea0c8a2cbc14908c216567fa82fa8b1b016c83445739aca0c822b3c0c521c914e623291b28a6f0c7c17d44c588da131229ac2e113cd14a635c86b70b1e039496744c5898a142a293c46d0a6a356c34a9149098d131623691b122921312289d28b096645248d840ff82ae144207cc0f901fe00d208ac1150f51097e2b1825e8993176c39f439f873e4f021eac3d5276d12f628a8e2c8977181c70c4385870a49b225cc51b1cf112d621389ea81c7040c07140698c3201a2163c2c70395003618c800c895f147c77d44898a2a4ed2238d3bf11f511363089128887b0314982443189c24d42208c49f2505100628b884c879b182488343c58d2a14e21d1c60722a50e4e232934a8713146c85043878d1a24d21c2d2d91d6d0e0e6ef8e408703146483943498c0e43721a1c5cf1be90cd66b290d086673ec4467841c865306ac0d7817f26990c96958871711650c8e02b9000864305a4990409383f6024a0dfc439037d0bd62848fae815302a425a83a5073a0e5c6d140a981520bd41d883a91b550bd67a183b71b4102a60548f44839b09440e642b38aa6170426982b285cb072c93642b385663f62171c2b3127d0b7634b830f04fe0cac6a842cd9f6242b2164c4d7202d0b1630c917e857f116430886bf0d8a192c32f869704960cc422c851d0c222a34013912904b2107215ec67923690ace91987ba815302a47b142af88ce190c86a42ad8a5e206a155c45b0a9d0a5e1b7837500aa3eaa146ca7b1c4227c2133c26715aa2c1c16f8ab884cf099c58c82e11675099e16d82dd17850996061853704ca1ad414042658a1e142c89c86690cda36e436391bf0c09097e8a986050c1a02b212dc51f0925094e2f0825284af09c4149418785a20b4c128818684a7183c2c5424d82920bea072c60901c9091e13a88148087010c1ac86f3012909160ca87e50ea6090e9cd85768483004433692ea84773a545ec8353180508de2a986850cb908d61388f68841f1a4c8d041f38b824b7a0ecc1d903e62912100d12b071507e65708ad906ae2b6a0f9ca4103b20d4451b41f180b20b2a0ecc96d14810756210851907d21062055c7890dc60dfc05580728397094419841c388720f820e0c0d50e0506f621791e8837709dc8978f02837322ac0d18036836f014404f4199a2560e3a035c1a30d6a1ae4035919f0549065e23a84731f1906160c285bf0b8e28da0c2ca390b9a298a0bdc60b26050596019885b03e50536349868b0bd1052e1ec9104825f177c8cb412b8612141a08dc02f003a06b2089c60d03c60c5c11741118c223e12085c31904fa0a92084c3570ae9038e338866d034e0db415286b70b1d038613b82e701fa0a8a067c27705ce3e2a05ec319232502d6210841d067e0fa2059c43907fa0f92058c08d214900160028e131bfa07e470540a9896a0eb46d640a58c26186422d40998c0e18f498a85fc80db4684061406b86ca0db42488fd080d31464025c67b230500de30b858e804b1c14079402389a6383200ac60d03c6180a008c3d9221100360d081030549002e30e85590401001e06d8158800b001477981fd1d5d00160ff81fb1d51000e13c92dc8003033c69e8003000237440068dd5002200142218dd91bba05c46df81291bae0edc3a540058002374400180071b8a00440028dbf02de37340368ddd001a375431b91df1b8e008c11b8919006e1b84374902b0e9e4054943892911c2097464881091b96164c0fb8dc325f20e4c86286cb2012374c20c91f905da301a002c023001a375400a80011ba2000c0038dc5046e033c69e800b023a0a9c01b86e1205606dc0de80050b264be48628dd31b9e00946ee4037804600346ea80011ba2033c69e937922c6373a011c00d1baa00046e8806d019e34f400180071b8a24640118dcd23be371c01b8593125240ac370804b096e36a2025c0cf1a7a001c6e2800d1baa00046e8806d004637348ef8dc7006e164c494902b0dc24de46e780111b7e05a40b88dc11bb2022425c84b101861e1405e4037802200346ea80011ba2033c69e8003006e36fc0b88dd90962375c7cb811a806f00346ea80150002374400180cf1a7a12dc6eb83b7030a1ebc0954023802200046e8816f02e606e2008c00d1baa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x61412f85630d261afc2838fff23ae00c433992cd0d5e17f212fc8a3271606142f185c502ba051c1b7888506ae39dc1e0835717d22fdc12f92ec878305741ab8e770bf60d5c0a38795113a097e3f587bd0fc63fbc2309173106a13dc24183c1094205c46a59284830b061433186690cda19c4227818b0986206c8a9825f24da49bc3fc860d1fbe44ac9518443070d130e4908909089e061422e889506ae130c46e881117ce133c57287948987225422788dd17d10d360178e7485e72d4c1798b4c84772d342699031169d062e334834b0d7d06160c586b5047606142b191531f3e239a0c2c921121208ec44a835705e606145f48bf708c220920c2c23b112a0d5c0c28be70f2a1fac3de8811099e3f642718bdc830b061411d889505e60d5c1b785e726563a5c2678149106a1eec3f48795134d0bce1ab8b5116b22d5430287948477062c35886b504761a4c2b191530d8208fe7cf82c08477228c9c585e30b8a0dbc11d8f9f110a0d5c74b88a1098608fa11dc5e30b8a0dbc44283571d2e08ec5f4823f96b205244d4423b913a0d5c74b888b11020bca0c5c18b1f3e08ec33a868b1aae0f841a6867304da239c11f892091cf19d434586731bee3af47fc423f847e24222cec6cd17b108fe1df823f17ca2fa45f38f0d0aa61e543f587a707f2167454b809113451676306804b2062167211fc461047e22541ab88e711832fdc412c8c1099e20d43dd87e9104a4bb2473c3570c5508fe2308b5316b22d541ab85bf0aa61e5480e87eb0d0e1ef45848835099e4a4211dc8a303163e7c11d85ed277908ee0c58f9f11424e2c11f85e30b8a0dbc23088e716b22ffc5fb8bf1047619fc2a98e971dee0bdc80e48e78bc617141b7888506ae3a5c261c881098517ee3648bf889870d5c5ad8b5505e60acc3ca8b4f0fd61a5474684c2847f17ec9c585e30b8a0dbc230823f17fe2fdc5f8823b0566154c33f8d1917c240741368df8847f178c2e2836f110a0d5c11f8e9691030524491423f91ce0524440418b831608fc490891924de225448488dd86ae18ac51e48c197ee154c99592910b7a2c8c084827525b518ae0c286cd16f24bb4302c7eb0f7a20d426788108b3b18145f28bd517d22f74786845f0b39181644a890908c20d5c2ce8b5917ee26a45738be104e21a1431a459d918224c42df88dd0d9a09c4562423f8316228c937836f114217142f18885271617bc23083571dee222c74b8f4f07820bcc17b86051eb615442b4823f203a423c7a4859d0c564c1a179c35716b62d541598531169d062e0c58ff905e524c63668b7891bb154c80e86cd0d0a2dca179c8a303162374450926d0bc617141b78931110a0bcc5a68a93029202440518dea85e711841ab8f3f1d2e052447382f292630dbc2e285e3110a4e2c23083571e7e3a5c49182f28c5725fc31542f396b22ffc5fb82f30cfe4e52491c6c91355239e3648b5a91bb228c46e888192e21b244d4418b83a20c74440818b0cea1a2c985860d0096454c81888e712432f3c3668b6e91cf239c48ccbe9121f1b345ba48e7912a239c484cbd90d9a2dc2473c46111ce1b345ac8bf715ce2f84342855304e218d2473cb3d158a2de44988b7291c31a142a990ca912b2fc43668b768317220412788a311c207b40c588e7112a2282473c9230d5e454a44ac24f03da15ac1b785c50bc617f4357931f0d7a2252470c8a311bb18348a988a106de4e2c2f185c5110a0d5c74b814911b32d64460c6cd1679228e5e886c9179d22865f4889d8d922faa44ac88b10d622543648bd8912b0d5c442488b9eb23d3c2798e96910b2fcc3648bf083f32ba456d8ae303f22b841598adc9103263c36689a890ff1b2c4c7481983c6206400a487190e20c2497548718c160f6430040118a320f64008931d0a1d21ae5ed8a7517e50f7e02e871707be00d2432c667108d213602e90b2908f14bc35f48338a3242c2415c569259920960c28a3c903f181c32448178c223e9a408c5e7265520361b0825a8ff3158c3068605015a37da2d0c5590b411fde0d186171fe11fd630685fe8fc31f7c15242e386aa154c17147df8ce2354a3eec5152355145e28b91948fb713bc8d1405d8fb60b6402e886a814f029c03947db90ca1b2c933888a8d5b179c34686ac8fb34d8413c873c8f633ac4750859f1d691ea6309804a8f3b0d5c159479989a63f623cac5530b7e15d23c9c31502211e3e2338f808f0b118c9e1477b8d122f8a3bcca3f14ce170c535439f873e36dc91a8f64873f23041cf8db0850f04fc803849a850b19dc142828689db183c2f084ed23451dde19586c08eeb022406145b196560b6c5c840678b6207140338f950036030c22192948ec71ac42a745b18b62427c0e3876184a21b023a6c74d0ebf3d1c6a38a648e9b29c46a28a3e8e9710fc9a98fb08dfb0dd41b886152621141617386fd2401113e2278b7d0d922dfa227c6cb0d9a2ffa04bc097089d106e7b58ba509a22e6a007d3c7001e106a1a5c50508820d2a3a4c7b102191cfe5db86cd18791cae0be872a8e7b0c5c186473b878626d204bd063012d1cd612a89628e67146c24d40eb810203aa397c9fd14420b7c52b472d8d9228aa395d09d255d0b4613b82e705a11c662318b908e2f11d423980348e1f280453382df14491c3659d8bc3063e2db2385c6cb14391bfe37f903a8e07) (ReplayFast.packedGroup 6 0x1cee34b87768cbb1a6c35f4635865644422fdc05d0a4e237c227868b016a13bc99585e7041e3c1c06145278d9a28f2176c2ed24cd144e30c804a891b14bc4ad44358a5e4ba47b9850e816b17ec05a41858f7a381a05ac0b50cba12340c2426580ba48c41ec814b086a0774132448d8c2214bc22c9295091910d630883d9029605ec0c68667078106160c2843485e7454c2b181f99f6216ea011c02316dd061632e82f3016a14bc28a92950a2607e43d48185279d07e605a852f0a2a4a5428982f3279e07e413885270d961cec5b7452797a22f8c5fc89ab0d0a154c31a45138d2a144c29341858a5e4a5435081850ec71a5c42346ff9076211a0c2c6ff030a2dbc5bf873b96e61e745bc41858d962f8c5928bfd08be0c7c0c2402380462dca37fca810d962a6a350c52f108e219436286690d2e47bc8df92e88cbb17ec227465ba272143a0c2c55503a60612302c90d1e790aae28a852f108e0aac33484bc85e70bcc2fdc2ad0169174e865853684bf0c74360410780ba492c22c86111b3d02d602e8107016a097c308924b0d16468422c89750d8109ee335866f04f61b047ef91ee852706540778ffb0f761efc3f4875b05260a5432c86a0816b02d421a44a983ea0f0612786c0816b0bcc12f81070bf6181405a851d08b2184418d85d30222133c2548762816b18149e780b5078117e628e84590c22081c254c3cf013a10740108fae816b118433d811108b217e40a4863f16f62a042548b0d0d2e468405a808f0d7e148494b463f8d9628fa302c4590c22216c81886470c961814299838b0bd20534315c56322e1181636286bf0d2e47922fdc1070a3a097c17987a90bf6174e2e983c08bf7017492584590c22133c10385331b3d174e2e985f901de3fec3df872302c117e643f89aa8ba72ba43658ac485e70bcc5ad42fba30a0bea12fc909089e236448c825f16fa478c591831f0ba626a212fc25f0d9a263c73085d382921184259ce650b2912a613a855503a60bf43b49031100a1a245b9425f8d9a478c586418584ea0be43b4880520621dea0aec4b10b6d041e0c2815d020e2f1c5a58bc517922dbc230825f179a155425991e316de2d2c3458675163a12a45e58fed0bbe0b9431f85b7088612c410044b38aaa118494a8bcb0952478c58e44a984ea1a1c32e876f0a6e05244d0425f91fe1a2c33a86070d82206c34d824f025e08ee02e91a12136367a097c24f031a062c9854107946206140ae836f020e04bc11d825f14690ba6298881a84bf0d5c12f82e913822fd2174c46105d2478c59042e98aa609d434392611362407211dcb5104be2d5a097c3570d1618146a086c1103616f418e869b03a2093c198823b05d21f8c3f5812f0eca1ef48758adf05f246e432d84cf08fd0ba61ab92ed147108ee5a88b5525da04be3f587bd106a133c971410780ba1a7c3168be516a6241c23081070b263fb409792950bbe49b430284cf0c26148472e8bef153206cc1e181d309ea3bfc77a87d10fa6174c41b85410f861ffc3f98bdf1dfa17e43c381b52439041e02e8b5317ca1184483868b17da041c5f783c30ab23fe440d8521206246845ef8685223a09d48208b1e820f2fb45f2881b0d36074491281070d0a08ea083c81b0a421a2c360831d0c0e2d4c230862b020e17ec17c85510eda17f43ea8eca820f1484136827115c246e417484cf05a6041c2598bdf095205244d2469ba20a20ac8f7462b863a2d4c58f833104ea093c2fd855123dd06160c28b6f0d962f42302c05d252a49b4303934926aa477a2fdc805223a1da41df82f903a244122cec2750d062012261c6070ac60e8c9aa8f9f09860f82283c5c11471130e019897c830b06141e0cbeb0d962dd20c2c18502ba4f3c1e0843508c2130c94a85210a0e2dec46f83c30dbe13d42de87d3070a1ffc30992431501141e94a852108c2141c1e186cb0dbe13d448885bd0fa60e143ff861324862a6a261c46106ae130c5bf8b7b16f21a6c8188f6a8987130c2ce42f78aaa0f0c23083570e76383493087bb05ee378a2cec46106ae141c1e185550dbe4a3429087e30fd21afc7f787fb0cfa389c2fc82f71025141e3658bfc89c70f0c4ac43c1878210d65ed86cb16e10f060ae93cf06de0d5c23083c10b261a4c2b19295074649b49a48521259a0efc7cf818b049e13d4018931905823ffc19887d1058e346c6518d0f19660a9c3dc843501ae05a437f883487834f3c1ab83c116fe2de4159903116e50f060ae81850782130e3658778850301743038647103e48c414085fd21fe199c36043c180ba11841ab92310d962fe4818855325da2f8c3f186850daa09d45928697255e0cbc036423ba0622f7a0c2c15d16a62d345a88b5b06ae11841e08b57078606145aa9295047614847f9418586ae0acc2e08b4f0d2a06121e0cb4d08c208ec41a87b51fde40c45a782b316aa4a5477383a285e71b2c59e415d9242246444a844f02ba242412fc3c306ae118412f85bd2656133c41a87b51fde399427a415d82ba2fec3668b7a84bf399436f41859dd61b7a0aec92102ba2dc42ce815d830a097c1e0815d112a0d5c1798be917ce1e543f587bd1022133c23f8e0d08ba47545ee42f388c222541ab82f3030a097c1e088c1112a0d5c0c2825f078218aa179c18504be0f041798b4a87831a2c33a881b0ac6141c8eb867284bf)) (q (ReplayFast.packedGroup 6 0x19bc05e406b86ce03ec25785391079003603585f70346003405e8e3106da09f224bc5550fca2054946845d092d2ae600383109537494c5674a9389aa2bc24cec36304f91efe4ce85fb0f7d012e30b804a804711e4549928f00452a664d48b82952f1854986934695272e4c5cf8b771c862e12544cacb150e3cdc5cf44e386ae138a3bcc26f0ef12a16364926317450e0630a8363070129ee36589f885fb0a3c32a86a485f3265c5a289b504ea0be417e831d028e05245d392e90a5e25da531c5150f512916539924890731b2c58a48198d961b2458c481797020f0c5c8477984ea2af20dcc3bf11e503ee8c48de501f620e2006c31924fe06e401b866f001914b62ad852c8d8f022c363434386861de2049c0c501251efe4ce87be860f19ac18347fb88b2205a37dc31710310d061a086fa899313243fd499d8abe2672257c469095d06ee33d81ba8e4b1ff439241a982fe06a2157c679055d1b6689986d894830ee49c94a3b8c1a4eba035c5f700d506e62fb81b88b431a142d04a398d961b245da8245151d2476364891c946f1b2c5634a358cd21892183c671060e4ba2519d043146301641bb4a2f8ce6410c245917c94270d541a98b5c8ef70cb43bd47198e322e3a508cb9f1c0e2e4a505c32d24d9086e10d80a08b832ed42e08bba940300c41f149fd9eee28aa2b8c4d308be15c20c2c0ef030a4b92242c26f090927ee09a90e28fef0c643fb450f804e143a4f7c1a101fa000a4f5c091029237a24f3c559078623ca4dec67f1379279650885c11425276e125864c85bf0b7c50449d1950a06545c949c1812237ca479c27511e526f634086831661256e3658b86925f256c114448581de12122b0c5611155239e3658ad08ac315842e48cae8a7311ac2fd439384ea239a183c52f060d0a162ad869908ca137c1c9853906ca0a12183c3070d8522c649788b11b420eac6d549b7a01e364c1d38f24936b2a245d981d3168926c63658ace935319dc30a8f84934f1b2c5154185830a1d624d2c4d509ae304a084c8930b7a04224b2c6770b0625924d1c6810cfe1b2c5d049a18d962d1a4cec36327712466364891892ff259c5048149144525f644989758b8e1a5c03645c7865e4aba2b0c8930b8e1fec36585608ba304d42a745619436174451540fb8abe158407d496d92da1a7c6a48a3c92db17442e48a6892d30b9c48885fa81f30acc07c917a92cb121c339495b9c5e08b24acc677112616f4408882525e114b62af852c9287115406149358a2a1aea288c6cb1449141e2f989ee835b00cc01081ac86870d0c2838343146d06360c6860081ff03fc06d851091ab23544f649338cf2119c3394931828204a416944758d6e1922239c47308ea0f8c0ab850e85ef1a0417b45c78d96171a321c6110c850da635a853d0c8d040e44980c281f7040c07d43618a3e0da424a849306c203e21b4c51f08d20acc07c8369093516de2db85b5088646b2274c22909d208b2491cbdf09a62f5a14bc2970899151e35a85470c8d230e30888c29243036c7ff491d8d962b5248cc6cb1339228e451905a81f703ec01a49118506456a486c6c90d962ed241dca1b05be27ea237c46f107523762308ea320b52286018815690db040493d45138a3a144a0fcc1f922a51a4613a859583a6239a274c053035d0b5e58b82d6816b237405a868b10da2302097c607025e1b0205ac595016a237445084e924c60ab43488fed0d161afc29089fb12d2282c51a8a390aa61a1c7f58463146522865bb80b5134a237427486911141241e30982bc91e7074c4a148e78786118c0a48de709f523968bd8669118123764558a3e91b3110c10048c19e0e01b245ec45d25a5041e299810691571b2c50d44018d4214bc200412f825e1a6a451c1491ca516562ca852711be113c345881b0a66220678380c28b2b220405a8527131e113c3488b0d167a498c445881b16e62dd42908463029239842ca48a1816a222c9318b5317be2c7c5f2881b04ea0c7c44ec463029214847fb489585661252445c467233622168a092e8910302d4274844e85130a2410046258cda19c4312487f82b2001c08d8002816b02d4518477586021a6a02ec05d0ee91c5e02e8716850b017414240f980ba03e2191c05d0645045602e811480d70174035410b80ba042a0cbc05d032d06e602e81b881630174058483b80ba23920ddc05d037501b602e806c9057017481c482580ba330a03ac05d00e9204e02e92be9023017445547fb80ba4b423fcc05d206d1fce02e8e0884fb017413e445380ba114a3eac05d1e991f0e02e8fdc8f7f0174479479580ba42423c9c05d23bd1dee02e91fa8cbb01748c044fd80ba13f231fc05d22d117ee02e8f8c81870174061403580ba00d2159c05d1efd0a4e0f1865c8213184c1c240b585260ba402e80b50bf60a4c3458f070212492c0364109852613bc99585bd24ce0b642fd8fed12d202d41598a370d164684783881b0a5e042422f846117b9042651783570c7e120c3dd87bf0fd21d6c08492ed0cb20a44571463f80ba03bc45e80c285670bb4149c5fb016a18fc5bb8b7f131e0acc3b68ac501de40c45b98f6b1c0e1efc3ad891d161a1a5c6dc91a10a5e2dd4083829315011db633d879285672dbc1ab903116e6008c15987b516f23fbc349929524da3c1c423852106562dd492384c316f5) (ReplayFast.packedGroup 6 0x2a668958fb31cdd2a265c68b29154a353460743d78ad205960b283d695032a045448c1a951714ac26247df89d604043ef4a298cce28a2544c35106aa3022540c35306aa301253dc8b503a6236a522c5151c291f7e3ef82a0831b0e348d480c1031928a630385fc87af0f5c8844a119c064d248d449e78bd60f324dac59914dd0eae4da83ab07760ebc1da8da293a3418445693410db111be2b1895308de00d24dbd1a90c7926d61d589b507620ea46db49b59b4e0edc7a949a58bd6162a4cec03106e91ad624986b50b1d20ee6c58f1907423c4a1d5c83b133a0eac1d68dba933b36d41d98f7092b7397435f49519f62213c1cf48b18c4e22c2491c60703f1242e97f9254912f225c6bd490381ca1fcc87948ffa69249542f448cd926e2112458cf271e62365244bced107423b52445cfb10c7921ce40580b4908b17fc300808d109920ee7ab8f5107723692414cd791d860e8475f482580b20dd23f0c36f01511e8e48588ff119a225c42288d712051e867508e0103fa3b1a3ccc7991afe0e746be4799874a0edc77147799b023b941d08ee88e5f3d5c6dd9061075a4d0c7b8472d841238ca38cc38b015100e68958fb30401000601d803900010e7e458839e8db322b4998464f94ae0df453545f1936e17c2313c6271b260e746c74627874a4cfa2f8cd991e6a0e84795459da382206a2ccca4907862982223c4471e4515d67968edd0b323cea223cd9507363c9a1dec44706a20df41de451f8a3e2e4a2b8c6972496171c036451f89a62e7a257c20f0c4e030a24bc67f0d022e82235c191040910061c988208047008c53d410b8632042c2fb81a310e60a7c07e899c8727156490a406b9bca040403543678a3e19e416240238d96008c51442f989a618120d2c08b010e08ba085c1a30c320a94085866f1bd9042e0d185f7054a042c33781a485bf184c0458c9c859305244a84023a062008a158cb9916fa2e2c1648bac80471b2c011400d82020032154d1bf0d890a1e14384d709aa2bba143cadd09a62b6a123cb4d09aa2d820dcc9a5124503ee08382068047008c39640378d260c1c339402380461a0c2b0869f050e0ac47b5803705b220ec3978a1f08be1324513855906fa03ec4e781b91fb249843dd82a90fe2168a0dcc683069e0d4450e876d089a06e416f40fb8632068c439829f069e09b493040378562008c1438f6b0d06158435280371442208c3db860f0d06287c22f8fd91c0e0d3c07687fd01f6390c12382f908b21fec826864a85f3208c3db8e431439091e307858f00061544333855f048e2cfc226884723420fa207dc7cf0d062de42ac8815048e09b459e83150eda000c7ea8bb116de051c28a8f8316e900de41187b71ed60c645318539006e2e3c5b9847f06a22a6201bc1a310461edc50f87991c0e0d3c07680fb006d0ac614380230c1e1a0c275886d0a3604040068d531c62126c22e846b069e0d9c15e8575062a17ec08e8e1b071e0ac45438ba1173a2e0c4f38b4285630be426a82b085f3263c5bc8b3d05f215642ce87a285630b6434185610d4a208c41387a10fe2259c09382f905622a2c4ad829117510ac62ac837d102a39ec15885a285f32a045ba8b6f05230f0c71e42878d3e36bc341856105f2158401182870d3e0bbc08e80ed1442146c341839309aa2b14137829109922ec43a88b790636156420086d508c62dd21c9c6830d4a208c3a9925313c50a1e341828705f33dac35288230ea6287c4b392e513c50a1e34f82ef0c5a19dc34184eb0a3612bc546811d01da0a1c14887510eb21d6c39088290d4a0be44ca8b43111605845ce42f989d61354264888b16f22dd42ac8f20850f146c2758acb158a222c26a86d90bea3a3a08ec51b050e0472011c2f900461a7c38742f980461a7c17c872f0ac22a4c05a42f98726287a011c393092e1a0c2b08571173e2e4c26986a510461f943b387b70d922ed42f882f90eda008a2f8c67b06320444011457187261a0c2b08a1f0ae2208c77886a48ae31f9432780b48a733ccc38c4393892e1a0c2b0869f09d6146c0808495093611741a783930ae209d429c870e8ae30b647fe82de872713ac080886d0d9215c42f888f1173e265c5d38bb511ca17e44da8b4507262e122f8c4eb02021a0c28d849509360d3c22e8561251a14e43f48275104e1a9405a84d511d223945a145759b06210a2b8c51b092a11ac3388669093619ec18c87a90fc223ec0ce8824892f1a7c6d784970ae22b3c4cb8b930aea03bc3ac87bd142115c62b084970d0617c454485711592134c3528f89148915c62aa826f24ea15c44e845f18d921a0c2b085f115962b2456a84d30c0a2b1c08382be8be3155450f8571144115d6567899725ca2e4a24bc69f1b5e125a08ec4eb1aa60514235811c892f13ac3418561016a17c454484d50d4a208c3f287530ece15d40768d530ef2125c33488f111820be22bac6c90ac22a6c92985550aea3d8456a8ac7069e46bc2fc45f18d92146c2758683095e17c40768d5309361174334834f0a7223c45da806d0d7e184c13085450c9517c6257851b0cf21a0c5688ac115b22e7c5678bb509aa2a342f88b4495b315542ba8b270da92b0634187ed0fd21d6c4138ac095a31a0c3a888211583494c35284d515951de613787791176239229cc555203912be28d867904de1de45468ad481f7))) (q (q (ReplayFast.packedGroup 6 0xa5a08ec0e305420a8c0d4800b035a1ae435b811d0a5e1a8472b865a823b038c15082a3035221cc005c19104460474008800a823b04740ea42238446046c15588a91569088e447849903ab2b9c39a848c8353038c15082a30592047435b81a908b2492c2cb819700220f54244822303aa161c3234597833e19ec2cb802314de28b45358a57140e277c50c8a4f0ab21a1413a8d4d1552432a2cbc55d07ae28a20d4c6b91caa06a4922852f032e1a84285802321ce4be432789708353165408e81a70aba49540d4829b0d8a15141a442c981c60a8c0c882c90017008c0058a708593038c150811d0d6e157445382c900222c72164c0e30542229c1df811d0b2e17ac1e6834f08061bdc52b8a4f147e134416446f78bd625b437b87358d9227f237bc26b1c7e3c2437b896f0e6a259a37bce1d02be056c749459781c60a84453855d023a1adc58e418d8b2e28b2071c18d01c510d630391050bfa199c1e0429ba40638440f6418d89e214bc28a927b031a1a84011865508ae116421a91c505364d0c1b7886b068617a47a48e451eb239dc21981710ded0a6e43285150a5e183c5d8829b0b1e2e2437f46558a2a14bc0a0854e8c9f29bc4ef8a19149228fc32781d3012238120c6d27b0caa063400880b500461dac78785c511e62ef41718ba491e7008c47946558a5e06344d486150bd60a6c2c586670d7d06360a082aa81c7038c0c686910caa063407188738d221656011859513bd1a4634887618bd2230a348c67b0bd217022caca6114de25c452b8a0714321a4452440e3831a038c2ca8655828217e22cbca61149e25c450385971431165622c860f0aba2c7a164ca61149e25c41648a1881c70634593887311ae038c4ef8a6114de29ac5038a19136a3c2c2ca865481c7183c8bd82bd0cd219b407182b305360f040368761031d2c9e30780230aba21cc22c8b1f86922296131864a90e718f492a855d0c1e19ec8de86c5262e163c14d920305f73e6c1a4418d831a28b40c682fb0bca0a94301c6cd0e190a968bd84eb0cd211a435f9113027a1514439418d80460bec2f282d9054a12341eb860b22f613ac33480b5031a1afc09e854510150a9601182fb05b21234275851b0932126c77782a4891b3db424644998d721adc8bd849909d619b40c5849b0c064364452400b94de29ac4ef8a190e06002a17dc2fb053626a458f888e96470acc8bd4b1f85f60a6c4d4867b0aba18242fe91b51639269e36489a6963b17ac8d242fb854a1adc3118023163a2c7c54b834f05f62c863668a2c963f188c447c023111d2c768bd866d1349233608d88cc9153055c45448f38d9a29c2154c2a924a919562ac88f28b2b19542ca86850d0e2cca58cce31035928a6514845923de0d249014b0da48a12ba1a3c56305864c641a38476849b2cec6188c431846093413a845f0d1215548654ac1a6c649b40ee833095631a4c93681cb0b691dae5db8ab10ed62b021f4cfaf07d2030437c4afd882a163a470cb490d9a2db2386cc4118622db46118c3d1676093422f88e0849b271c5b6870d1676093461b4ae7816a171457386cd176e2ef45d282e317352b9e6118c3d06aa0bea241caa9090524861a782fb1eaa248422786cd133e2ef45d28b49175e106c1be8149026a3a6a17dc9c718622db43868c23167630dc5ff8fdb02920bea557c453079d0f061e08b089513438c13c83150a2a14bc2e886c5065a1f52435ca8110d5270e5408ae7155e2bf455484830f761ed43f48765151218bc4e145298d6e14a42c78089102103fe334866b0cce0a7c35b86b90b1e03fc71287f28b2b16545b44b0986621b02582c52f0a2a0aac8a0850d0cd22ad2578caf10169270e5b489c3186a187c59b4af18bc604d40988af107552b0661d8c3d187230745608c3a95632c1459a4aaf981230ec5b389bf166a30cc5578691185516564e18c2d186a30342ca8ab0960b30ec5b38d4d155d235e4b0885511b622d448f88d71295223e57386cd111d2bf65978c17182a307c60d8b6315fa3c2c470c27511c12bf65978c21155635345b14af1a6862742500ca0102ad1706140812f0b822bbe33391ee95cf2a444cf8b1b171a2e945a48baf0d222f0255ac5430d7d22be3668bbc911f310c6088b3b18622ad44e38c370d222db224cc51b0cd2199c4478499260243643f985fc915319a497445f78bee20420d9c1b30d8122967ef86c0911f0084333888f0bfe46f436246018bfe18042b483e085531ae4154850c913f1b345c6489b947601440894415a0861052447d2cd0bf9139629884e51f891b1e4e880b485ef37ec363889f113622a4457888f05ee2292426c02d06ea459a0b2c84d02ca00d2514c607145204bc3258667223e47ba514c12f038628a2572d2cd0df12b8e42680351c9617f2570cb9909a62e8a56fc6cb0d9220645c58bad17322eec13a846106ae4e524d0c6c913412b7618388470546221633488848b83181c40f8647223e00cc0e1448d921a1b2c24686c9168d12364de86c916322eb45dd85c1174609d42318553263624aa097c12f0d7d00462978865091a00444bb43df8a5e145452283de95b7182c7c245ab8c1616aa56cc0071235240e2ae818f12052b4606081ce958b12543348f0495374d0c32345d78bae0e42165c2cb15360dba560cb6703a62aba54dc3750cce0592544ca8916bd) (ReplayFast.packedGroup 6 0x1dec18640038132002c00185191b0614bc362832d08a619544fd854e8007002c0fc81b90132000c13c83150cf614bc49a861b04460c3419687d50caa2a22001c1f90132002c13c83150cf6070c8c3860d02aa20cc00181a1047d000e44d80028387026400583150cf620cc0fc824d0c0e02640dc8e550a5e4a542e285e5045a093404c852f03f2181c94a827b0d92070a13dc86d013109360058099062a19ec49a42478d260bca11fc00b26c22112111cfd30d8907e60fc80230016026418a867b126a183c11141f98016360c04c81b9034e067c1ef41b98016091c001410f8aba182434981f88133002c04c876d013206e400583150cf62b6a04cc00b01321a4c6c1820f110102f67c0891a8133002c13c8315021e026455c810103c6008c05e8613049a0dbc2f480b506862a6c4358f49047e3d3c4278646849f184c35e823a849b068c123c1331f6908be1be8f5e817b0264087800b13de03dc05e8af102020dba05ec617034617dc4d240998016043c04c81370046184c13c80bd0006360c472822f016a0d0c1b78a9b10d63d2411f8f4f207a254211fcc2906fa30d45968c3e845f002c0878279017a17a209bc1e315de0a4a04cc137001609e408780bd045e008c2e28a6f013229c430e8a6a845f09e405e800313de1f641968e2f04d21bca09bc00b021e000c0ce89ef1b062c8a087c10f0202002c13c83151572038c1178ad9006605fc7da8e11027604dc51885e9016a0e3c4e8422f801609e418a810f1572038c33d91ab047e08163ae8794821f002c0018e5504f20c546c1810f13be25c45248a5714d602444728a4f040a0c440ac80311fae0e3c51f835106fa387a102ca4f13be292452b819103a208143a087b91c8628fa087c00b0006038c18a867b004646ac11f810f24aa08ba11fc607103e192c22b853d11fe1e4c362422f84f20c5443f8310845b09ac4ef897114921c0c0488e128437060c2b641d580a6086a0e1ca6503aa291a0d9c5eb0fed0596303864a809717a440f400da43612a2005d0310016059418c800d24da1ea419880378c260984127892f045a103c325400d8016195c006800b02ca144c0d981c3143200dc11f824c806f002c0b281b30a26003401b81c30e7d00de18c869326b2185c0d1804b0e4a38942548413045d0036005867b006e003211fc6cd048e2c6a01bc46710ca00da006c1c302ca144c00581b3001a083c1f2874d02b608fc13d88e1186e2cec4e38c31188630440a4846304ea1a242aa8e3684f7070c0b285130016056c0d9820f07ca003411f88e10d9a2c6c00581650366144c123c275113e267c5d28bc1175e1a242aa814908c638da11fcc3b16ce26fc6198c0902920f0c2f68e9c838705940c6800a8367144c18c86930cf6158c306929522a624d4936834b047d0636560802282cb070c0058165252a1a4c1e0934900461484297818c82cb002c349884702ca008c34981b302b606a20b2c6930ac60b940b2888b0b75070e005926d066203040e586930cf60404312917a835309ac4ef8a6f143225c43818a6103a6052474441658ac617b45584099949229845338a6f09c6293a005c1a90132002c0e1802302ca298c541802314de29ac5038a1912e228b4530855904ea05242e941c3813206e601182228353002c0d4861306320af20d4c00b001a1794005800d0632040415287de8133002c18c867b0c1a24d40dc80990cf6002c18c8adb0352091c0e185c5149e299c0b28a830e1a09ec140c6cd163509ee13a889f06ae40742a988ae848f06e40e188e083ab293452a879d14d106e60e1824703aa19ec005831915b606a413d81b88387026433d800b0c1a0c6435d8adb035202d42f4836f15360a042a386470386274213dc9bd15bd091e04c83428373026433d800b0c1a0c6435d8adb0352243405a85e906de06e414085470c8e1cbc0e1d3350385075604c89e50cf6002c30683190d762b6c0d4906b134202d42f4836f1426151c7ab84d7048d0266005855d0fea07740f080990cd62c2204cc1a301ca19ec18c8adb017a016407b86230fe602620d4c00b0cf6183418c91b482cb05945998685166d059634386891859002e0b281a9001619ac18381d5156a17e20eac00b060e05940ea8023145a180c00581010cd619c455a8d5283ab002c0d481d5053226a20eac6150cde162c2c7836b06c609f492585ea8353002c183859502cb002c13d80e3934e088a005c00b01c603fe442884681c703fc005810101c603b433d80b50bd2230c2e08023138503fe005810101c603fc0118ae681ff19ec00580fd0202038c07f83d7071e0b2c05a85e51f2a04d44e840ff86de2bc2071c0e3001603fc4d4851d0c2a0a7456e8165035211642e8900d079d06a60b28023001603fc4d4829d01c62b740808921152d059600580ff13520a7407b861501fa4ec46b88165121617ac481845903ce229207fc00b01ee040407e80e30cf606a42ca88650a2a2c145d8829d0a5203fc5174197a48a2b748a0819725d106a6304855d0016040433d81a9053a07548f791bd05360bec3624223964229c20eac00b0352067c2ae86090bfa03dc40989e6835303dc08080fd01ca188c71287f308690476528896b14a6290c4f58a0c81c704cc005c0e305421adc15181a9023606b4005811d03aa22a442341d588b21a442fc83e909d6)) (q (ReplayFast.packedGroup 6 0x32404b40f79216157408785eb01ee18f46f883ff1761044e9d5856680ab28ec02a8112823b008c08e86a1004604743048677126a14bc1558ab50cd20aa208ec0ad004649540f18023015a039492a802303ba0406080833f0c790406572863c815b008c056890b2062043a056c02301ca02b4080855d01ee0d2430488a4815b008c07281010d4202b208dc69f0d961b2422784d7173103e630493b10cee46d407c831a80730394712803881f349540f580f88203008c34f862281fb0b5c96240f787f618f2056c63d0c1202b4325875d2569038634f8004815b3e4431e40a589ae20d2043c5150a1901ae88f9254809705c419a4039a4aa18f40f680c125690016001869705ce00146c1831506560c3c7da90e305ba2c0448a815502fa03f40439224800b40c400180050b8e09dc34b804b099200e48f8810101fa184c3d48319252a49b433d820f0a26093c7cd853b146600b47ca82228073012c0018b0d000a012c2648039035a000c2e392032692046c34b820f00d611dc13c801b018501ae2e382e7023900e60258003161a000c173869704ee19ec002804b222a1adc14b806b0da2132405a918d2282040407085c7041e15c405083e5014a01b489688d700720bda052c003026a4632035c5630c5616b411f404b800600142e3827705ce1a5c33d806b23e20c64309810101ee03f414f81a3242e06741698a990246048402580ad00d20292056c0030d2e09dc17385c7242e0b4c09081230cf602b41a090430435029651980ac8097012c902884480d7000c34b884700d6001405281ad0236000c2e3827705ce1a5c33d8571025e086c23b811d92ea04043ef801b05390296035800304ee0b9c34b918d030e0b4c0918121014902b62f486c6814b040400185c704ee1a5c33d806d0bd207c401681b880d7000c13b8005014a067c0d3869705ce171c90b891112b219ec0d98a9900d602b403687630ae2093415186730b0240f43d188ad0db236ea056c00304ee1a5c2e380a5242e24c2035c00305ce09dc33d8697014a069c2e392171222067c0d9897510da01ac14940a580060b9c0528add030d029600182e704ee463434b811f05a500e654a84d502390016818819700062c3433d800304ee1a5c00280ad033a06848f8810101ee06a401c903d0346144c0528a330d8d029633d8005015a068c00191f10d2e09dc08085131466065c107819d063206a481e80f7034202d401c839f014a1ca20d4c005015a068c2f640ad800609dc0ad8005032e1a5c33d81bb015a070c0e2810101ee03f439b9255045a0a8c30a897d089e06a45478bbf0d961b244d081d317322e2c1a88ef6838b00140dd903d0532000a0e1c005037640f40018197038a09dc34b867b0b4e19cc0e1824d04f50a661738697255e1afc16392b283870b9c08092af058e13ac0a241bb80060b9c13b815b000a1a5c167832f240606ec08081970d1e19ec4888347134e06a20ddc00305ce1a5c4888005032e09dc33d82a10d6e06ec0e1822d035a11dc14c801b04f10a660cb800305ce09dc34b82cf065e09ee10780c2845b156c15185888387000c173827705421ae40cb81bb09d62b120ddc005032e000c13b81bb038600ac00d824d1bde48020e1c5ed0cf6065c001827705ce1a5c48880050bf644ac6cb41bb80060b9c13b82a10d72001434b81bb0056006c90085871262126a0ddc00305ce09dc15086b9000a2c6434b89690bd9021e38b81ba800b000c1739115063208b4056867b04ee065c8c6810101ee1adc0e1826b0bda09ec0438893000a216213dc197000608b410781c5018508b6001827705ce065c8c6811f0d1d070e34b855b161a2bf20cbd0310006065c3958003032e1d8c0c3d18d02021a5c0c382c70d81061e17382770cf60b440c3834d2139065e14c81970bca000c34b827705ce0b4c080867b0242048c35f8f5d038602d20d9c6090535065e00182e70532065c00182e70d2e09dc16982990242048c07e8101122219ec0d9819f05462a642f589d10a4e286a0d9c00305ce06cc135869704ee0a6407e8101059e0cbc488867b222a1adc35c8afd0cda1574408855f263e021c13d857f180208b214cc0030ec6000c8f8918d054a06b42f2829905ce09dc34b891108ee09e4026805b126206e2152c0030ec619ec00182770d2e0b9c48882a10d6e46340cf81a705360a6415185eb231a069c0cf82e704ee0a8435c86b723e21414408916704590a8e2c1841485374ec45714299800647c48c6869704ee0a6449982af0b06145a14cc00305ce09dc15086b9231a0a6402d90a085330a6400182e704ee0a848c691f10d2e0b3c197829b053b480401586b70d2e0e2477786bf013a2aba14dc003231a0a648f882e704ee0a8435b88cc8533000c173827705421ae48c691f116321a5c488867b12d2067c0d3806b01764ec454c845b0bd61e8c7ca880b12ca0e7a13dc893010e09ea14bc6b7070a44b423a418f831e19ca149c8430d96235a13dc005252509e633d90d4849b00a40168476847f4a5446c9318831f063c159422d91f6235a111c719016908562f4847483f315a45729104838707c44e841b9816a274489083ab016902662668905098d000e8188002801725c4524809113bd000e0058d83000606e40d08099033a1c5c13c83150cf614bc49a8515148a142c10a803507b6) (q (ReplayFast.packedGroup 6 0x192a144c28907150aae1548f1b101d01d62ec930121b201d2154c42507da20b2152c7070f0e129421993c5029d08063468e7f0401072e0e58ff88547363432542a1803a267214ec24b1ff10a6e0e68ff8853324e42234297a3821afa141c2831fc10a4e76884331db10a4653d8960851b141c533428b9aba295a13dc9e9149d09e64d38a7084ef24349b6426594460b844f6424d8e760c6a123c78f000e45ea07cd1e301f222344ba423f84d61d342f68eae847709c43c24235938a03bc610422f81de293a116c14915f5086e2e1821a842b0d5410a422389a239a210ec36f073d086e22f84d115d508561be86851dd63f9a0fccfb10666107a0f9c4570c9507be13f832b12ad07b634b8777025d078e30c821d00a907268558f95009e10820e2c155018506e628e915f0912030a0cfc19f1cb205c4748419f82d205b4738403590b6476c0f58034832f067c68f418d80663782001c1c50005055630583d280232c5c0a240038d3e000c008411b869e15e2008c1c903c607b4137819702aa008c305801112321b24365851d023619e42d5917f151e06540f98bbb26ba0c04936401183c607b41378683032e008c0aa81ef0d921b2c0088bad023606e42d58463063606342758bbb0aa608dc80e875b069e494c076933c82371b2c3648b990236043a0f7c197123107b60cb891c83c7065c40c41bb88b2182c9a4864b0032082c088417b84ca05ec336866710e21b020cbc155004640c40e9856f032e230a0d4c56f016900561ec80150df619b443841558ade1a7c0028154814b0d5405241558d9616bc4f081a900aa278c01181ab03c218340c890310dea04640d7805700b61dc40dd826f03e62e540aa8ba083772c440aa8b12835325ec9d4897b00aa06444c1826f03e6266401181e10355048e0dd857c823319b409140558d9600e4512811901f2015208cc11900aa1b2c4718974823b1a5c91881a882331a7c00281190e76015208cc6cb03da078c08e805503de15544be80390a36498c0f88119251a1f8c3f687e90eb6209c82d80ed03f21a04474897483f34854352845d0db907c6465897483df23e44ba41ed8d96078c08e805512fa28240f6896703de4a343f6875b2316287a0f7c357143d07b65cb899b0ec60d5c07788dd1755078e3658055117625d208ec6cb0bde015408e86c908e228ac34b81a98b8e06a435f411d80aa0c6c08e86970d9228ac33c8607269e04ba08eca1f00aa25f401c8357023a278c5398234823b2af453f811d1315078691e8ac083a7181c9a492ff048d015602a81c5838a278202ac70b00aa07262e788aa80ab1b2c34f81d305160bbc011803913f21a0c3648a2b0c0e1a848188a2105f2287c15e81e100aa072410a8261041607e48f741e192ce29cc4e780a31381074e365869f0006278a0e4c02300aa06320e2c69f0005070e2698af2837715bc08c41b98d962a120d9c469101906b617680048353184c11d41a786461ff20d0c5cd05c502b60568a48833f0e6c68a41978d3e17a20c5c26f04e227da0aac4d3021d015651d80551136007428b920d0cde05648c3411d81de4ce208cc3530169040634f86cb150a135422740398072386c4d340fd93461a92056c535143900e6056803901f3038434b85c700da21a4170885e807302b401c80fd01cb1a5c2e3806d0d9623a426a88de807302b43b1803901ca1a5c2b0892b10421f0434f86c90d964a6c22786bf150a2eec5d68521094d0396056803901ca183c07e876321a61a5c8d083910ec613ac4ba86cb08e2238c47688e911be23d41e1822e81cb02b434b803901c219dc9d880e50aba0db41b287c30ce60acc92a81e101f103f6056803909c2046201cc0ad01c200e40cb8101206203f40c5811d0d922efc48c86cb13421d8c56a8b8b17762eb4138855902923ca461388051cc5047616c83170ec60b7207ec0e1032e40c40c58101007202b433b869f1c2227a41468d5d023a117c2e381c901fa1b2c3b1819f0f6a05520cfcfef033e28241c98a26833f2b1c2fa8e27159904060568039033e04044d34197832e3ca481893750cee02b401c8e110b8e06840e480fd01c2065c81885610d961d8c24b8b9716822e54564853908021a920d0c197015a00e40cf81011e51065e818937501c240c42b081970d02117c35288230f6e1b2c0aa40fd8d2e09fc18b832b061e36e4546850101f9065e3658196820303942e386a10201067e02a80e4833b118c90a41979596043c4ca41879eda1b2448c86cb1732043c56a4039807202b40c387630d3e1b24547844f177e246436582b117322e2c5d687bb06a202441e1919c830f384401c80ad0b8e07bc307869701c21d8c8d090d309ca0e440c3811d13d21a7c3658539143628740aa83510f761e941468a23143a259c14889ce83171a0433f849705c22bd20c3d3750072038405682a70ac21b2c24b85390d4a208c41388210f6e1f3c3f887c102aa2e3c5b88b91172e2e045ca837d102e3e0c2ac84ab0b460b5477c415588fe120475380ef131e0d444c84123831617f208ec9e909a6357201cc0e1023a182433b831b126a00e208ec0ad06564abc056411988ca245c2188119211e14b41b286b4821f03bc329895f0d4903de0778ea325c902b601180ad01ee18242ae869522ee17fc0ee8b0881ef008c6b8869f01ca047407b80ac812f) (ReplayFast.packedGroup 6 0x41418a822b01d50146119805101d7380403f80c50a4a10dc76e40d9900e001c76984f100523b3c2a281311daa0aac6bd40d780523b3c05d8ed7072e035c23c851b0926037c08f8e5f09464c243e287870e0e0a9492e83211db20f0476940d781d6035c700900d021a397c06c81218a263372086c0bb1dae00a47678397094640c417540d781763b5c0148ecf072e0dec06b8ed5023e397c25182eb0a8a132a075c1b71c02035c76a837b023e397c0758545052503ae0db8e0101763b5c0148ecf072e128c87e878d0f221f2437584dd087a015481e8d7a81af02ec76b80291d9e0e5c21381530192117c2258d7b0f5e048482392811cbd00a605d8ed70052104c28a8e01034e3b440d9810d1da63e4427f8ed51db20a4c76e80c9093e001c08f8e87033e397c07580d7053e1d243d5862108a106ce0fa81a780521474248833d22f90436148842d0052104c70080bb1dae10f420786eb093e1ecc76c81b30a7a3b52014c0bb1dae00a4768810d1daa4dfc70081a71da604c46bd840f093e08962a28ed883eb3b4405d8ed7074a110a0d3c0291da202ec76b90071af60e940868ed5200e35ec19f83fb26fe38040148ed1087a1b9c3e481a708f245f20d3c0bb1dae4c2421a410d80523b4405d8ed7073a04343d786e5034e3b4c0fa8e01087a0a420fac403036d04360148ed1021a07d405d8ed7073a109c0988d7b019a112c1f5917c83eb02ec76b839d084e0cfc76981a70f5e110c0d9c0cd044a0bc422541a781763b5c1ce9047088e4972086ced101763b5c1ce8427021a0cfc0d98ed322c2380406483ef06ea112c6bd87af034e411c1ed410d88f23b4408681a71af602ec76b839d0865069e76880bb1dae0e741f282ea821b11e476880bb1dae0e74213849d09b21f143e387870f5e49747698dbd0a56110496692b707d63804064844a80530a4408680bb03ea3b5446792270052122c0d3845926ae042a0d3c10d0052122c7cc88cf0d3210ec02c907d08b62ec42ed81a711263b6a0fac1f51c02043419e805901760dd41f583ef1da6023421f87f31f3e3e5c01490d907160a14545437581763b5c1db843d0dd61ecc062844b059b10ac76e41f581763b5c9bf8ed5026235ec06683b7044a42143d7410d867a02ec76b80d101b2036c72f8e8702d207d4700845d021a1c443d98443044b4dfc76a81b701763b5c06683b707ad07d619e80d91cbe036c743816901be037406880bb1dae334422e810d1f7a1b9c0988d7b087a0edc1dd81399daa3b6c21d8830817733440fa80bb02723b3c02c848f067a00a482a917d01ba147430a81f92776156c4a94139819e07d409c8d7b08be10a42128ed926be3b4a05dc0bb019f153476a40bb836e147480681f5088a02ec26f848f059902ee22281b70a3a40340fa81391af602ec76790ad08be10a49af8ed8817708940db83eb00a207d419e802906ea00bc06880d901b6397c74380cf01761bf2112c1b70a3a4034668822483eb04e46bd8ed10a9a3b5444b8427019a117c767848f08ca0fac22581f50f5d119622f8ecf019a45848be8e01067e10f476986eb07de4b9a22fc15326f241ec4164443a00e35ea1ebc3eb08060f5a049cec701263b22211ced51af60edc44b84b71dad0f2e21e80c5221901de03b8d7a85e30fbc700429f8f0e1c1c1bf801302190a460988d7a84fb456419041f5a10a35ea0a9c3eb07e606dc700410b8bda1d3476d40cf82d20cf48d4838f071a423c4db8ed3093a03042118ed9064213cc38487150f2e054c1e582f103ea49da05dc0d91cbe05a406f80dd067a33444188fb7105e108c221838f1da63b6424e84f30ae500a6014805920aa0cf41b8861519da1efc13e85fb01c2042c14f900d0d724eec2ee85db0e0609ac764402980b20cf41b890550056022c01480bb11264ec495c8ec719da0e2c76d85dd0216360c06780230521117624e84a10716110c76c4453a6f21bac3d986e70f921364154849d07a510ce2198447894610d608f8e5e88674e1447b4431883242b436d441fa732136a089c1ff0225103e1d2840e882b0e94251840fa12e10f2200c0c927a602521ffc1291cbd010e1f9804287d3419c89e43e58946048472f43df83520d6a1edc49d24b90f5e769842508950f5631d8a3c87a73ec4769412d825a397a1e7c9371d8d0f064038e86875714ac7c843938d162c221c3cc990d750e164a1885086d71b3461843658f261b02172c2e51aa90d460118bc116720c7c5b5434788c203bc4c343418a661be219ac0f90e1d0cce3f080b4865f17840024323931203bc597430d8a124b32183c08322010bee3cc877885f306ac2e58cca85ef0b6493342eb96e606a45ef82eb0d962f8c179c5e11e290bb6411819124990bae3668be085cf0e8400042dd905235dc1db839d1ae5080616e84650ce219b433c91e30402083c061931924da0cb40e542e59ca23922171cd6b073a359a170ce99074a3a7a16ed26905d600ac05c8465017611a433681c7070d0b5e98b8f910a9d082610492548003000403942d581f22782168c0f91b5d0b3e339818301ce204a164c2c924aa0b3c360868b0d8a0b440b285450d890b460028209201214bc96642cf8592157436284410c1e163c29792b48597183c81e90070b1d0b26362852f1cb90b1e34685dd0d510ac67d893431eaa105a157c4590c22))))) (q (q (q (ReplayFast.packedGroup 6 0x4a038c4f1000e38d425f85091cbe3a1c0b4832480cb0d1421f8fc123523ec47018f9f08b61d2c2b18a1123da14ac28a867306161312021d0311f6101068558e0080273b5c76980071c6a35ec01d80131daa10a489a86331db9004e76b80071c6a35ec00983fb267a116476783b108fa2422009ced7000e38d46bd803b00e21b8437387870f92004c76783b108fa0102009c439000e0cfc7c88b89233606fc00992fd233215741b7404188221364768849d0f35009684b8072802735ec0098ea10c5a191422c8ec91dba032c11c88090dd21d3c063825d1c0207dc5254013800e016c2c3802508b2004c1b785d921b20acc2a68494804b161c2a686ad0215004e204851b06dd002676a802501e235ec0048ec900263b6c1dc83d48027002476480f11af6004c04a805b000e38d402180d51d0e034c72f8587008220740fb81fb079d01066bd805b01123b546688897076e108c19e858d1dae0e3c8e284870229002607880071c6a010c0698e5f0026009403281f70012225c211833d18160e2a004c0f100ca07dc6bd8013012a016c0038e3500860354743800901a2009476a80c900820f2c21e83eb07de1b94769833f0fe60c340bf8ed91d8e10a48988edd1d9a05cc183409581e2009408f80659af6001c71a804301a6397c76a881d076e04a476b40438026009476a80071c6a01040218ed700ca0cfc04a80f11af60f2c21e881d07d61b8c80f80f308f243e408fc1f7011e047c55387a081e3401c0094095873a012c76840658086004c0038e3500823b5476b8ed307de110c1db83ca8087004c76a80c9000e38d4020813f1af6010c76983ef23d60f2c37888970e0a40d487780f31db211e40908028808704fc6bd80131daa0324003808f021a3ec476882e70dc21c1c2a18ed9029e0ffa009ced51d9e221c6bd801307520172009ced51d9e22443788705110e35ec0038e35008204e476b801308f211ec02180f100ca3b4404a802880cb22443788783208e1bb41f9807f00ca054419b84b5036a0d6c3678685032616fc139904e8087001c71a80d30259004e44886f10e0a03240208043002603ca09cc8910de21c14064847d2192004c02140259daa03240038e35008204e476b816b1d9e0ea423e889100861bc4009802482d704e476b862d1daa001c71a804102d63b4c1f7842508020edc221416b82d60cf409c8ed70c5a3b540038e350082012c0cf8ed90852100489a83eb1af63e7c027886e833f05ac025833d088605b604680071c6a010421e83cb07d63e7c18684f101263a1a0b5c1391dae18b476a80c9000e38d4020808f1da20e74213840107d60fbc769808d067e05ac27f830d06964c5c7238e87092a13c40b68d7b01260b9a0b6c33f04820b24236416b9daa3b442138ed7073a18b476c913508a235ec3d582a502a7049472f4139827e04e20a8c42702a1025606480071c6a010425884b71db2397c09080d30e121bbc80f8891012a03cc76783eb08f2013c86d415187e60e5420041398c5a3b5406480071c6a01046bd88871d9e04e421e83cb0dd60fbc3d98ed3021a3ec4768842708a104e676a8d7b110e3b3c31680c9112e012c7698f2f23d60fbc78f4121800e38d424e84b7194a397a08fcd7b1d42220c764410d893a001c71a810d00964d7c25b8ed91cbe05c48688fbd0dce10f406b410d819e04346bd84e1023d043624e833f1da2043406480071c6a010403986eb0f66109c370878706fe004c1ff88f71f7a109c0038e3506424df40a78e871d9a3b64058830d04960fac76e90991d91047e8d38e010192043419f8ed1084e04fc092849d1da2397c265930f088202c4119800f238e05bc7438ecd0a120bd43c98d62821b1114768839d112e017609f8ed68097012c086844280973b640259007023d012e19f843f1f8246a47d8800719a201747cf8e030e9613c42818563059e012c76a81bf1c3649441b7404b893a001c71a8445085204840258e5e8243001c25b8423231e013c1b8405d9f62127421f83fb08063b5470080c90852017472f90070845017603f80071c6a034c0b890330466017208fcd7b1f6212740038e3500763a1c08f83eb07f6100c76a84231c02032472f815f04fa025208fcfb123da3e7a086cfb126be3b5c1db83ab1da9041625f8fb08127001c71a815f01aa1b8437187130dde024c0a840eb9daa037e2a68ed68127001c71a815f02da05ac76c8ecd08821e4c32e809281bb0cfc027887a81b713c47c840d981a60aea014c02901770cf47aa820f071500a60148ecf1daa02ec06bc13f1af502ee01f83d280a338bc02a403fa6f241ec1544029800e00a40a280291cbe3b3c76a8ed70752001c71a847d1f622f4c76984a107da3b645e2853f086100a60928ecf1daa3b5c1d480071c6a11f42298d7a800f10d406b8ed100523b3c05d8ed7000e00c406d8e8700a204c46bd803f00ee1b84383845d0641014606f80dd0062035c76880291d9e02ec76b8cd107520ebc09c400780523b3c05d8ed7000e0ec4148400780523b3c0038ed90a8a3b540988d7b059a117a003c0071d0e02ec76b84a10d461c447de87cb0dce136423c8291087a38048068121036d001e03080291d9e02ec76b80d91db212840b881311af6001c76a842908bd001e8a080290176001c8d781311af613c406b8ed119a210ec02e823300a2) (ReplayFast.packedGroup 6 0xd1c2bf8993223a293c076883d0b3100360078007a57a15d2000c00f1af6004c767800107620eb40754001804a3b6400b80131d9e003c6bd800d000204847de86e726f2033a000c01700263b3c007800d00023b4c0038e351dae464423e8145098200a41f88e0107d649940288bda8053005c00380131c6a3b3c76b847d001e051408b80011da6009476c842f067235ec01d83590efe1df41e381bd09e205647434025802e003c0068007097e12c40a24017802e009476a80131d9e003c6bd83b101bd005e0038e35001e35ec01d807700023b4c00b80131d9e0ce40038e35001e35ec01d86e30f020f7a00bc00d002e0e2c01080131d9e000476983eb07e20222012c0011da6004c7678339001e35ec06683ad07da06a4977401780263b3c0078d7b001a0004769843b007e3b52009d03101760032007d007000e38d476780011da6003c76a83ed027e3b5c23e83a900262f148558418802704fc0038732801f04fc80381531dae3b3c81e8ea10082001c71a80d300c200047698339008e021400986d30e12003a009c0011da60ce41f880071c6a11f4023801706ba034c0c980f500261c0200bc0071c6a1dfc009c707001f4a14112400d801e003476880011da6001c71a80131daa04946bd8897007603340124013801e00340008ed31da20cec0038e35024a35ec094803b1dae103c1d28e0124ba02ac9bf878d0f023b3c3e4925908fa0fac02884da801f3b440078ed7093e3b6400680011da610b42a28ed5073a00c40008ed3000e38d401d80cd007e01cc76786eb0f66112c1f583ef00c9003e094800d9da2397c009800d09460172006c0131cbe3b440068ed9000e38d409f8ed7018e401c767400d9da200047698e5f001e003492e85450a863b541ce8ed6801b001c71a80d300023b4c19d842d19a21e243c687971f7a0f240a7832126fa17bc76c8e871d9a49dc09583090d7a0032009ce5f1da2000476980071c6a35ec01d8013002e00a492e40179af63b4444b83a501bd004e72f8ed1094a128c76c85431dad003e0038e351cbe034c0008ed31da210b41f580131daa005c76783f11c02453c93c800f044900a63c687911f7a1bac05390d0802f397c0098ed51da2005c700844300023b4c2a684151dad005e009937f1da9004e1f580011da60fbc1f68e0122c23b3a004d29507210006004854d1daa00a400b800907fe002402480011d9e010c6bd93790dc21c1c0a780128093001c71a80d307fd010e09f800880530004767800900521b849bc80d6805312740008ecf00121e1c38384b51da212c40908ed8802f3ec4768400f829e1294388879121f900060048007273e38040868fb11da2003c76a80c9027e35ec44b80010dc204a472f82a50027150c76c400f8a9a002600b80091c02004c024800f1db23b5c0038e35013e0ff4201933d1daa3b3c1d4847d0086136424e80288087001c71a87c50e0e4a140a94017801238040098049001e3b6476b80071c6a3b4424f809f07d60ff42018ed51d9e12d49c192588027003c76c80091c023b5c1df8d7b0026012c0658ed51d920ff402181d51da20e9424f80071c6a4dfc02a8ecf08fa107c208400f800e38d40048e011dae005c1f583fd08063b54767800f1af64de4371878124b23b440828144801f005c0048e0108063b3c1fe8ed507d63b5c0038e35001e3b4492c877f0f0e4a040a9400f802e0024700800f013601ea007c0071c6a0024700801708063b3c1fe8ed5267a0fac0078e8701aa02740038e351dae11f402383a90092014c6bd8ea126f21b8c3c0901f06be24040ca89d4802f002470080a3000e38d40388ecf008e003c74380d50102002470081f7011a008402480531c8e35ec75085ef00be02c411981dd1d8e05e40eb8739002e0cdc0218ed0811b0024044c09f1c0101c60048065a2c23802018c1251af500761968312801f0024700808d000e003c76c84410a12030c403815b005e007401880e721c6027c04e82f512ae101c0ed831704962004274400f801238041df800f1daa012c290914f080a153a025cd7b019a004a007c0091c020efc668843907fa003c76c914f013e028c6bd80130042032c1f18ec90c1a087c7ce400f87fa142418680b3006200842b48fff241a0282004ced7011a001c71a80651af603140258ed1074a10f40078e8702be0704049800901b63b3a007c065077e022476c8545077e01940448ed91af63b5c0258ed1074a031476a925b001d012e1df806501123b646bd8ed7000e012c743925b0289012e1a280c5000e38d40af81c102da012c76740659dae001c71a8cd1012a0d148038ecf08fa03647c78f9300ca01c4092849d1cbe034474388b3219e0c82068cfcd0ac61fe406891db03d23ffa06cc095000e38d4668800902be3a1c0928345087e3ec47e080d1100e0f740ac40d1868a10fc7e091a91f620234017801d01d2039c263846f18b9025676b80071da2034476780dd1daa0e7404a40d19da23b5c0928e5f000e38d41cb80c7044a0252063d2851f7e104204aced11dae001c71a8ed5001203240af8e87024a003e72f84a3084e001c71a8cd1012a3b6428480b1100e14fc0ad82330062003c9668faf02de42c41818ecc812b109c0b880d880e3001c71a8ed719a201941fd8ecf08fa0d1421f8fc11f620efc0388ed907ba0494044cd7b018a)) (q (ReplayFast.packedGroup 6 0x206c299801d09de206c2908073140a1a240028a5f08c64cac137896f0eae1d443ad87431fde1b547bc83bf00d21774532855514da07848a9926f13ba182c0e88e39148d01a60028a5f08c629a411b855914ca18f4536402980e6281401489f312de4b9407787590f7a01a47fd4077800a297c2318073005227cc0378a1712de2814515888900ee293497287511fde399427b407788c61a2c40d82470a4214cc27b87d10eaa007649380ed097219c40618365003901be4b7800514be01cc5028a2b02920c7c0d689f3005201bc52a8463096501ce51586cb23c629c2038c0ef08c205244519237031101be4b7818901da03bc9288a4c80d71b2c538406989a2019650d852700c3000405a40058cae001202ec4eb0ba9009e6308d23001b0e6c68c4005800a03fc28a852f108e19a428592e9001a153c3fc832d0d89003609a80058ec60ab40069179000a1a842978515108e19a428592e9004e0cc40608027057e2802006c52f001a1b12029c00505dd0146001890c801b0144423866925d246fc0298251065a40c4423866925d2471428a852f0a164be4333881b000a014493d815700ba04f400787f5004629ac05a85e3001a099c13d828b03424dea02ec00500ba1534177814480bb02d42f182a1073d014e81885150a5e211c334850b25f2206c92280c3037220ac25e84eb027e02d42f1821c80a314bc28a86ff0a5e145440d9031108e1b1497c866925d24714029800500020b44177822100a1014e09f854f0ff20cb4996815680a3153c09f844f0bd617c2025c29504ae03e45854049927e364431740478a3a0b1201cc689068d005e4e289bb078626ba00ac26f0445004e887858a80230014168400b86462aea000c60f0cee000401c85870016147485c87fa8017000481e82f30026183c00586b90a2a152c2a4853f0c961cb400286bf0d8a19ac34b82ef23ca0c4455c80108017002c2a6801505b203e400b40158016151422b82f300260054362832b065a008c44680c2802b19dc307800b002a3e741798005063500560058677151a005400081a30026213c70788a1008d005633b8a8d0002068c01c800b0a8a153481e85870bb60bcc0c8801320624d0c35f86c50dfe1a5c18e82ef00460a6400a400b8c1e192c0008bb10432446c362800100262ec410c911b05e614bc002800b0d8100e630780390a8a191a01cc60f0c8e00e436280010c92086488d40398c1e19dc7ce400b8cd61cb410c911b1e821b5c18d40018c1e00042f087da800300140008e1b0026002c2a1853105a2470401c86c1255e199c01182ef059622c451f40398002183c00585210a6214bc32585330a7e19dc88d831d0cba2a34083803910aa23144a5893d0476236a005c6bf00260afc01c80011c36183c33386970d2a163c7aa834f200e0b44177860f0cee192c362911b23ca2a344b8851b0091000670d80130c1e116422b85450a9600e4535804b0dfe1afc33386970d2a162c2c793430c8a0b44177937f0d8a1e4c0e68227000229bc00585991c51012e7078b890abe163a023c54b0a8a115c22c850f08e6021a009c60f0026116432586770026147485884590aba37c4009855d08b20d2413140138026157425d92550c7a1e4c164401593562d6c574905117d5004e31e80150aba183c892801324aa011c2c7833f06e20af41058262808f4954104906c8027011c00a863d0d42004c09b875c808f007c00a863d0aba183c892867700d6495410587dd0682004a00ac32f1ae2068c31e911b0591004e2ae860f07c24ad40b382090b1d001e3088015000e1464025817b2012190c00982f5004d004e3088519009605ec297850e800f05ec28c861100622ec40258007060614bc01389770a15001e28c861100621cec011804b008e004c0288007140d01460378e1b0a321844011850f008e29ac17782d12312163c1b1908f069e14645038a6f147e25c44fa8a4f00921564137822307f648b452b4049940e28fc4fa8a4f0c4e1212009c0311c361cec28c86110046012c287804714d60bbc16885450702191c84782a30092163c8038012809315fc00990ab1d89011e30885e104a61644336916517120fda018c6110a32011c0a58031009614bc01340318062184428c8048806300c44a18a0b0062250c023814b0a32184402580150b8e3c1c0a6868b05a20bbc1a180230b963aca024c01b24722132023c04700920f44028814d1e0d014604580c2809719ec96b40498c22005402383d90092079404586111286191a024cbb90c91011e28c80150c221902021c5cb0d9629ca018c0150a32184420e40158c22146418b8bb100d21aec16f8019002a08a40ed8030802b00543088519062e1aec5d8806905be010c0ed82130709010e00c8665062e184439e864b08aa1dea00ac015062e184428c850907a21aec18b8665258a1e4c1884015802a146418b86111c76142a00ac01500d2009a020c7210e8900ee22288ee8063250c32540258d3e0092014c95d13e50096001870e802f3e940028dae802748446cd400f801e1b24007890d001e2a3c007891d05a2003c00982450d96208c495903102022b82009c75f001f1c0c0d585cb047d001e00282a705de199c516800505a21984336855b054e4a8400089f504de29ac343855d14de19bc2a886bf12e21484298852f14ae0664530800708c6) (q (ReplayFast.packedGroup 6 0x1540c880ab123901760248033013e208c3a9897d01f21a7c0d68f29123a2464087918b013a18d403b4049835a0004024924b1e2e0152024c0330b8e004c0364033800a004c01180330d82468435f81070f261a6a019c003121a005600089a68027005400581ad0026000448e4013802a002c34981ad11ce002c00a8033035a004c06c86950cfa02d414389b1146e01246ae86048067172405a40158026002c06c868b035a2bb4019868b035a1a4c535869515ee005457f4033802606b4345800b15da1a5457b869314d60364000806f15d22c0c1de401580922ba2009c00b035a1a2c4fa800b0d1606b403080131046002c06c86970d2a1a2c33e81ad123a230c2de80110006070c35240138cbe036c56d860b0016036400286970cce06b43b387cf002624748f785fd077e000c0e881ad159e2adc57c8f7d22322afc29083010d89004e0d6868b00c2002e345800b002a000400940158016036400286970d2a000c2f9801509a61b2c5d38b15019e265a00ac0032739004e364827880171a2c00280db002a182400086950d26036434b8667035a17ac1e68d7100260d3c92a819120da4ecc040800b0eb21ef424180ef12e1005634586930066005404388c2802b1a2c00286950d26036c01986070cce17f497c869723de3dec06f8a8314d6036405a886b06de0df476f8fdb1e96166c3da8985002a0124594403381be1a2c3498a6b01b21a5c34a80b51f4217141be805d10d60dbc7ed8f490f7600cc3f48f5b1dc24bb42cd801480bb1a2c34a80d90d2629ac05a8fa10b8a037c28e80db0c160ac406e837d035a25c40778e4d027601744128f2b1e920d5403940df8d161a5452b40dd89a2399a00acb35002a30aa06dc68b0d2e008c3498a6b01b61a5406c81ad01ba2bdc57f89f104362ba206ec0dd0d161a5c01180050d2629ac06d80d70d2a2a0c06c81ad130a1d4416892e512e1037634586970046036c34a869314d603645018b33166a086c59240db81b61a2c0008a7081b71a2c0d68ad70d161a5c140868b0d2a036c3668ba481b709bc345869314d6001434a8a830cfa29bc2ac88150fde168403240d98d16033452740d78aa6156461d40d583ce2112069c51b09d60b5c8d940d19a863c5c0f181a4819f03bc73640cd8d96287a064d1a126d2030a003c007016f28e448e40aba0ae268204fc09f0d9625f407c8001016e06b42e380e50d4a03f4340926d252a23a45cf8acb049e02ac54340b78d3a468441b84e4813f1cec04f86cb0d9225f407c81ad0d2e24ac002891d175a02dc9318f2900e22462055c195015502de0808f6c813f1b2c0f84041808202da049c5631245021e2f480010bd501ae299836480c3000404f404d835a0304026806b010e235403040878d1619d494a926d0bbe3fb4355824b010e4d6c15c8e8b095a0d340e340879fda177c94a815d0191018652d804d13b2288c03080cd010e154c06891b713fe1fb407c875b20ae1cec5074087835a27b2035c1ad13da40c404981ad009a235406a80610b86033c8db87ed0eb601ac16c8e7313fd01ae03080d30b3a06b402688d50ade06ac06a868b14a249a41be8eb100d6021a049d2e301261a9c93340cf809a2762049c1ad009a235497a82d900c203542e180d30182350406787ed0eb615bc0d5828f04da024c760837d09ce2942049c68b0cea024c2ce40d594b6034e06085df0d161aa406092950a821932068c19524ae2c3a067d24914b90136060808d009903362e18a5a811b041c40d404da062031c060868b2342184c0d6856f0cea02342778a8d062e3fb428d82df0b3a0ccc27e804c811b0304063861323c6023432540c98d164a542ef85b6809b42ac02640c78a8a206a062cdad0d4e36c2060ca5f0d9a288a030c90f00c228f2059c6cb159902160fd81ff1d49012e4dc8c8a8017251c005804a810708bc4fa4081835a0bdc168407f84f201fc41a87bb0f4a39ac227407fa3ea2eba03ecaed1302024453b404180821b2c433404190ce010403e8856808320fc040807f02c601fc041871f0e8611ac041808510c21c6c3b28f7d10c6010416c82db1f6a2172020c71d0eaa010412a801d010a218441f80b3035a217497289ad10ea13b443e4041907e020403f8083040601040b14085a3c602ca03ec0b30d1606b400286750102021403f807d018a146c8bf86bf0a4203043eb84f9109622fc4699175100503060d6807d018a02cc33a851b22fe0204391876f0182031c401853723c622da063c08100fe058c42040c58166020404280c50e3a1c6c3aa8fef018e399427c40c7816606b4002884b11d622fc49280ef124e478c46340c5928220fa060c8b91006232205ec30f0a0236e2059c0b310a6020403f87cd010202148b9892d24c6362449d40bb865a030a059c005129102c60d682d4815725f407c86a505fa194492b40a7845a2b0a050d07104610136118804d065100ce1c7839100662b4204fc6c900dd027607280228137030c360824b0c950256366897e81270f14697408d9ff2092c1c9408b93e21584924406b89a2085200eca2b00d606b400e40898cc628d2043c0f90b61009607c802480f718b413b407793422382039c0f9070501be48e8b0680d319c405e40298b9e2a4a00ec01d05d2295200ec68b13e601bc50b800514be01cc5028a2b111201dc0a38029149a) (ReplayFast.packedGroup 6 0x15a007c675003a010401f85930052008400686770d661abc33d800f035613a40ba803d2746016466b938d20561b8403c8d450bda34ca02cc0650cee19d42f68a40807b19dc33a801d004200f202bc5ed19ed010633d804120de00840bf915700b619dc0d581f7003a015c02c8c5b0c6e318a02cc6af0d62108433b867901ba18dc68d93790dc61bbc89e8c7e80af003467a8c4f18de33c41f493788083003433b8675001e4e843a68cf6801f19d400e80210cee003c01ecc5b0c76015a007c675005200740108677001e335c31d85ed19b5003e01f8675003a016401e8593004219dc9c7902b0dc248fc6a280410bda34cc0079379279a346202cc021198a18dc666403f8042003433b86750bca171402f8cf68053003433b86b30cea19e4357867b005217942e29225007e332c1148072807f003433b86b30d5e19ec0be803e8083008433b86750bda4e9a014c059008200a401085ad00bf34cc69d86370039016633b86610cbe19d42f685b2808300340148cf70b5a0034627802119ea33cc1d08064805300740068029004218e467a402980420074318863b1a6900860148020801f003433b86b30cea1abc33d8231001d008601086770cea15342f68c61199634dc013804080af17b4630404180ca003433b867907620e946878cf306de10341f5811318e9009e21d86b10d661abc03280db22c64dbc24e805913720e1a010c021004d00fe27481aa804f01949d080272742019433b867b087600a463080db019e06341c6838b093a12c425b8d39195605c40068cf70196017c35886610cbe1acc3578d3b0b6a08e421b805700820e1c7de90d0805319dc33a874c8043016c00686770d6619e4357867b035606348ab8377081a028200cc6770cea19e433d828d04f60d5c056400d801a019481886770cea19ec00c85e90686318469d90071f2a346400f802108160e3c66d8d230b3e0e5c5358d3705aa050c68340198052003433b86610cbe19d433c867b0bda00640d5803f0b7603648188f9500421d741c5403f8cee00a433a85ed003202aa014c00d0cee198432f86750cf616d42bd806718c21d342b080190356172c625400d812e40c4330865f001a02d49a1843b0052116c00c80ab0b6900a633b80972062003405a86751f62233c226874d010e0332006d031012e3ec435886af001a02c40fc400d80ee00a481880971f62003433b86750cf20dbc01f874d0032274a01fcd2b1a6600fc68c4077805240c404b8fb10cee19d433c83eb06de01dc00c874d1a5634cc1f68d1880ef19e433a867707d60dbc33d81ab00ee023c1f380550b9500a681880971f621ac433b86750cf21abc33d85ed0bd200641d181ab014a07e41b7802900e60f9a014c00d00ca40c433b86750cf22a745528aa1154600a454f4097801a019433b86750cf219ec07380e91a3a3dbc1dc836f1a460fac2f6862d003206ac6928cc100ee10ac01e809681d3039c03286770cea19e433d83a1074e34cc2f68019035601cc66240e780ca02d40738d23074a153469b40e7816a19dc33a857b0685039667d840d18e1003633b867b03ee06ac00640db87760ec468c40cf9a2a0ecc69b4027804e033c4688c56819f0e641d38c5481634f3420b400d819e19dc33a8679001a039480390ab0162036c63940e583ee033c00680770cee19d433c867b01b301cc625407780ee019481886b10cee19e435780a518f20e841d68c7518e607e41b740a58cee19d42f490310d6219e435780a501b23ec49e6841701bb076468940d98cc2197c2dd80ab8492098a052c0650742029412c8f6e814b40c435886af1f624f3420b80a280ef01940528d3318fa42ac9d38c61279a01da052c0650cee19d433d85610b9631ac66290ab1e39003606781f700ca40c433b86750cf602d400680a50ac215ec2e588cf042e02aa052c1f7016a0292006c0b500ca40c433b867526860d0c6918c7d21563fa40068c60819f07dc10280ce814b19e401980a4819f023c03290310d6219dc33c86af019e0dbc0fc80d901ca0e9c80380dc81cb1ac481886af011e19dc33c80cf06de07e406c8065200e03741d080e503fa332c05a8cc481cb33ac05a8ce681bb31340fe8c4a819f023c03290310d621abc06780e503f203641cc80dc81cb19dc33a867901bf00cc43540dd819e023c35886af01ba108406f81fd016a33aa06fc0b51995037633b86750cf2036e02a886a81b333040fe8ce4819f32fc0fe8ce280af015c10640cd8cbe029400c936704d102d633b8675272d02c635886af039102ae62583b3197d029633b86750cf60be2043c6790065020633a867b05a101de1d68d1880e700cc2e5406d8ade164c2f34049810e191a019c0cd00920004036809f104625f40588033035a01cc365899712e609144bd4073a0621b2c024806d0002027c41187b712fa02c400281ad01ca043c5678acd014a02d2024c06d12fa02c40d6818700da027c411897d016201240d680330c6a0c6c4d480b680df40c446181d3010d01b60368003016206b400286cb143e2c545678997174e40c4077851f1cd901b605881ad000a1a7c000844f0d921b2c48e881912323ca45d680ef09ae39b2030c00310710176015801b276206c2024c055006606b44d38001035500ce02e803300921d1c4ba4049835a00cc02e81ef0092027c411875301f2)))) (q (q (ReplayFast.packedGroup 6 0x6c28e8007035a0c6c001809f104625f407c856f009602da00dc007035a0c6c001809f10461d4c3f2897d01f201540c892490aee196414789f1006615bc28d8035016d001e0198003000e00842b781ad01f225f404f88230bde015405b84710062006a010c1ad000e000c02e8974800f06b4001809f10461d4c3f2897d01f2001c02a81910486022a003c0330006027c411897d01f215bc00384eb0bf202da003c003013e208c4be80f90ade001a00dc51b0035007619a8005004626fc012801d187600b45b380050046498c6158463176e06b457f895512ea23044728b350cfa1a4c07689b314d5007600e851b000a00840d6895500f630f401a860706360464460804581a6077a00ec021137e0014011801d16ce00b461d860d066a06b457f8fe501da04648bd402d937e0014011814924c630ac231802118122edc4aa8f830fae1dbc4ba8537166900864df800500460cd40108025804a2d9c009895511810086002895509d6008403d8c3d005303ec2fc4025835a2bfc60d801f802601c200ec31712aa01ec61e89070026230200dc4eb003d0026277881b0a663fe4818802d00524b8c00d8fa50012001401181ad00ca00741a782d9027a151488d879304b201144e489cb12c6275415b80f6803b00a4971801d0536019440d8ff9005a006c9958fa500121a2c0d6851b027a0164000857f0b0a46241b6826b004a028c18d82ff060201342a2804525250166971801d053601949958fa50bce04cc00481ad00524b8c7d2813d2062206c29985211ff20c74016801b000a008c25c854522361e4c12c82dd02ca192c96388490d6e01a402289c913ae27340c58784808b37ec69f83b7074a388c0428f10803b01947d2813d103600247f682c7005a006c0d6854505ba29cc366801c805b00a419e80608053031c8f180450d1606b440d80630a6614c402c805f005a02ec7fc401ba6563e9400481ad0356161c0638029027a018a004c81b0a8a002427781ad003600a40c680619036016629890ec80530b1c40d85310b390026030801b09de3e94995868b035a018c02d8587035e00a40c0800900b2023410085e680c702a4032406189de011609e8fa48037011414e868b09de4cac812826900023fb48d09031011a13f42ec829700ca006c7ca80a8808b1a2c022822700d61afa022c4ef0d16206c299863f1e0e019485591e3103614cc7d2932b05d207dc002868b035a056c0e5805f00c24adc9bf82fb05ba04cc093863f22c208cc083801d008a018c04a82e31ad1018e1db809505c101160bb80630b7a20ec172804500ce032c39886e10dc640ac393938f00da066a033c0c51b6636d46b08d6b067610b422480be80c3478c17481ad0d16206c299805f21561514054402f88d215940174009801201d202fc0090511016600491fc80af00241414051801207b2026c009031d012e00490fa808f002456d4041801204ba01fc009033100f600482c2806b00248d5402f80120b02015c009151900a60048182804f00247ce402580121aea011c0c100022964011804d14c1007e00f8360804700cc0d682650046000c04f897d1046009402a819101661d4c3f285b9051e03b432c811b07110096364802509d60d849258944804b00ac01189750005007e0048a8d0222007c2fc40238d962e9c00091f280330024023401786aa0192007c73b00c20a9c011801900aa005c0708033001e06aa00cc0e1054e000c00c890c803f15ac017801f0dea00d418d402189d60d842b5802f003e182c0aa80d50185006615386cb000600944cb9031173e2b3c0c28a1f0046182c47884590032494c076917b09d619a433682070bfa110404d401988b20a9c365800320622e7c13788f100461a0c3a8817b174e118c36a85510692071200bc2a700a1003e3068005120e086410881f30c01002600b808100ca0064004800f19fa0e5c8038cfa801f00240078d010876008499a838a8043002424e81310095003e0328019073a0ea467e800f19f50066004813d0cea19ec16887ad0011005e09e8008801f002433b867926e10026004800f0a8a0082004c00f0cee19e4014803d00ca006400493d9032e0ec41d28d0e801300640328009007a00a400786b10cee197c33a86790cf6198c22c836f004e00fc1d880410f164d0c7d880930266142c688809d191e020c00b40418cbe198c9b9403f8cee19e41b781d91a29009e06d80ce80330504004400d80663052004c029007a0024040800d19de19dc33c81291a0601941d883a5077633ec67e802706de16341f580e5022632ea004c65f0cc6026401e8029001e002400c8d210cee19e4032839b08b20dbc68b40199a0a03e433b86750cf210ec467839100ca3ec468b83a308b2008c54040098032328401e8029001e19dc33c800900ca0e6c22c836f1945006601e8029001e00fc2528041001319dc33c845908ae0dbc00c80091a1d010633b865f0cca19d433c8cfd0876233c1c88fb100ca33ec1d1844d076621ac0118d070f160b4a01fc03d0052003c33b867908b20dbc03284570cbe199433a867b051633ec1cd83b310d633f468383911f621e2c1d182d3004500f60148679001e19d422c867706de037c62a4029801e008600686af0c95003e0148021001a19dc33a803f0b26010400e800f189e337c66793a3125240ac37080791a8a) (ReplayFast.packedGroup 6 0x1c2de86bf000a40c40048095001a000400181ad00e601b40288075008201dc0ca8f070d1209bc261904f012d0036004800f001a004c00480010006001401183eb002a15541e19031012a1afc29084f50fa21f4c3f387b90f4a1ffc920806501be18bc99b83f907ea47fc04b83b503fa042441a8054801b006c30384eb001200540008003000a003400b401b8012006c0078014803717bc012800500460f0c004800100060084349801b012d008600280230012009c04b83c30041009e36083eb0bde00144ad91a10046498c0048001000601941a983c307d606b40d580431d7247fc8b187eb005e3aec3d3837307ea013c1d08d74804b00140118009002a0f0c012800b0d8100960048693012e008600080030037019447784450091003e1f580010006181c00d811d03c2003c04b8667002617f44838065077e00ec6f8401ba0620fac0028001035a014400d80130d7e1b04020869b065a0c140f584c3039e00fc04b82d10356010c02987b08037181c1f58005057a006c35f86c10eea010200dc60707d6004600281190089003e0028137023a2c248d0800e801b00040019031000a008c2aa80270126003400d8013012a1b0401280110061006e00680930002000c81880050bde008c00d85550a3600ac019400d812600040019031000a17bc011802700360f0c2aa83eb035a003401980a31ece00f4010804b005a01342318689130e03b4472403d8002065404880ae801b00040018095001a287c02c8e8100a900ce0d680330516020c7f288bd004900ce1e18463004a01ec019826f0d12261c88e80ed0a4218a46a9402584e205247c187d10fae20143b7867d04be416200bd031002e008c0148037003600540d6855500ba02043448463056a0094030809904ea38da012d031002a008c00b8029006e0f0c00d81ad06f2146c7b3802b014601f402982d11c2d006e0d680230036009415a401b835a25d4045801b0109009634b86c1002a0cac34b91a10b8e03e404380250d7e09c4127810315a6018a00dc6970d820c7401e8271003500f6195922912e900de00a85552062023403c806b00da146c00e897500ed007623181ad00e639f4740876900ea00ac033861f0069005e81880170046005400e802700da06b403580ad08f2004c2aa86c100ce06b403980ef1fca00e401a832b00ed009e23c80130d82009c01b8eeb0dbe16f41b493ac806f11e400991a10a9e148436f81030b7a276a013c3c306ae11141fa80650f3e23bc7f780971c56446200ec017002a008c818801d06ae0f0c013807e802f00540148017004600dc41a87bb0fd209e44898064806f40c4013c06508f2106c268809c803b01a4366806a8023004418b8613003224bc0088613062e00ac01b83050faa192a008c001062e06b401382df09f9002e008801d062e00ac01e89070a7e002c35f403d835a0c5c130808b0186009e8d089070025007600891e50d2e468402b84fc80230044309864b11fa153409986691aa6004a008c09f0022115c22c8793207a453c11340118002000c309801d0022027c22b8459004e15142a687930a96019418c90310126192443b80b904a200f414c834f06de43648b08899044e008c300819100b600548ff88950fd61fb407687210eb6058414a8060807b175c4678f8f0b52169404484930baa017c01e8144813f184c325401d8c260c5c013864a8007000c00e407d800601f203fc00300fd0276001836a8133000c0534097800629aa04ac0031505024e0018970811f000c53a408d8006247a045c0031189021e0018854810b000c49e408380062d92040c00315ed01ee0018b4880f3000c602407780062ca203ac003154901ce0018aec80db000c603406b80062e32034c0031821019e00189ae80c7000c4bc406180062b0a02ec003157501660018b2e80af000c446405580062aaa026c0031521012e00188b4806b000c5af403380062c2a018c00316c500b60018a7c804b000c4c6402180062ab200ac003002a2f0200fc69706563674936827f062e4b14000802b228a02f402b8158802b06b44f8894f002a1cec00181ad13e2253c00a89c51672007c610823525ca1d643de800500463fec8a584cf23ee000c0028001003a0d5c60780190bf1007e00181ad13e22ce44a7801512c20014931851b004630bc23186cd18860004015801d15663a0406b8a6b041e1a4c4404015800606b44f88b6b04e227144b08005004600549318c2f1fca03b44ba917b06a219a400dc89d0d7d00560018005004606b44f889c5003e3082007c60d03ba1802003d2310191000e00a8511000e03e400140078006001c02a800f12fa027c41187e50322048a007c6cb000e06b4563800f00362cfa007c56f001d006e003800300aa0bb404f40078066001c1b38005005a0084001809f10461f3c3b38821054e0fac01180250062006c23185550aae1b2c4cd81491fc6253482c84fb0a4605cc11e832707921e5c3b94031800640c443c8974804b00c4001803312fa027c41187e5251a0d3c01284eb04b500c60168a14804b001c7c38025134100b64d3869f0ade001c0dd8760804306b40108003000e047448e40258ff6087c1574021800e000c4be809f10461f944f8928d069e00842b7869f0d2e12bc2f4891d0c320322010c0070c3215bc06886b922cd006e340819c800f)) (q (ReplayFast.packedGroup 3 0x240008003000e00542aa800d000a008c0d6801100e602b40358067001614c40368017002601e40388039006a007c03b4017800a008c0048011001a003e0008003000e11e401b400b8012002c00480050022003403580010006001c00a855500461b0c8888d9d002601b403b851b0039001e003800f00230abc00c810704c21be2007c0090002000c003811d03c2025c2a981ad20620034002802300e601b409b806b00ce01dc231803504de39f40a4831f24d5001e3038005000e0af4007801123421b0402083010c01003e007800900dd003e3038007057a06b41264007801206b40038047049a01ba003c6070026) (q (ReplayFast.packedGroup 1 0x26a001c001000a001c2758028800300140118009001a003c0048001000606b40068073001601d40ca800700ce00240d6807900e600540478a788017) (ReplayFast.packedGroup 0 0x12038c00084592496184400180132342)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32986 : (runProg 6 (evenMask 217) (s32986,get4 s32986 0) p32986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h100 h112 h119 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u80 (R u76 Z791 76) 80) 112)
  have u78 := (R u112 (R u80 (R u76 Z797 76) 80) 112)
  have u72 := (R u112 (R u80 (R u76 Z802 76) 80) 112)
  have u96 := (R u112 (R u80 (R u76 Z803 76) 80) 112)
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
  have good : Claims4 f s32986 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3808,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5096 u20 20) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1956,Z5713,Z1956,Z1956⟩,⟨(R (R Z2769 u119 119) u125 125),Z6961,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4172 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1276 121),(R (R Z5235 u96 96) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6102,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),Z7287,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4475 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1475,Z5408,Z1475,Z1475⟩,⟨Z2325,Z6550,Z2325,Z2325⟩,⟨Z3412,Z7683,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z845 65),(R Z4950 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R Z5598 u96 96),Z1788,Z1788⟩,⟨Z2590,Z6814,Z2590,Z2590⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1118,(R (R (R Z5118 u20 20) u84 84) u96 96),Z1118,Z1118⟩,⟨Z1976,Z5784,Z1976,Z1976⟩,⟨Z2832,Z7016,Z2832,Z2832⟩⟩,⟨⟨(R Z296 u72 72),Z4218,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1337,Z5262,Z1337,Z1337⟩,⟨Z2196,Z6194,Z2196,Z2196⟩,⟨(R u64 Z3089 64),Z7491,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u76 Z574 76),Z4554,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1556,(R Z5450 u100 100),Z1556,Z1556⟩,⟨Z2401,Z6642,Z2401,Z2401⟩,⟨Z3456,Z7743,Z3456,Z3456⟩⟩,⟨⟨Z907,(R (R Z4991 u78 78) u100 100),Z907,Z907⟩,⟨Z1825,(R Z5620 u96 96),Z1825,Z1825⟩,⟨Z2634,Z6856,Z2634,Z2634⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4067 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1146 7),(R (R Z5138 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z5866,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2917,Z7145,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z332 71),Z4295,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1378,Z5336,Z1378,Z1378⟩,⟨Z2235,Z6374,Z2235,Z2235⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z7550,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4631,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u65 Z1694 65),(R Z5511 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 Z2485 112),Z6719,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3530,Z7778,Z3530,Z3530⟩⟩,⟨⟨Z956,(R Z5047 u78 78),Z956,Z956⟩,⟨Z1873,(R Z5648 u96 96),Z1873,Z1873⟩,⟨Z2668,Z6885,Z2668,Z2668⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4131 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1212,(R (R Z5170 u20 20) u84 84),Z1212,Z1212⟩,⟨(R u57 Z2089 57),Z6022,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2951 121),Z7220,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4427 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1407,(R Z5357 u100 100),Z1407,Z1407⟩,⟨(R u76 Z2272 76),Z6454,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3351,Z7610,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4716,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1743,Z5542,Z1743,Z1743⟩,⟨(R u121 Z2542 121),Z6760,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3581,Z7821,Z3581,Z3581⟩⟩,⟨⟨Z1056,(R (R Z5073 u20 20) u84 84),Z1056,Z1056⟩,⟨Z1919,(R Z5677 u100 100),Z1919,Z1919⟩,⟨Z2703,Z6918,Z2703,Z2703⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3822,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1103,(R (R (R Z5102 u20 20) u84 84) u96 96),Z1103,Z1103⟩,⟨Z1961,Z5741,Z1961,Z1961⟩,⟨(R u126 Z2803 126),Z6978,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4180 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1282,(R Z5241 u96 96),Z1282,Z1282⟩,⟨Z2167,Z6122,Z2167,Z2167⟩,⟨(R u57 Z3034 57),Z7332,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z512,(R Z4499 u100 100),Z512,Z512⟩,⟨Z1487,(R Z5419 u100 100),Z1487,Z1487⟩,⟨Z2336,(R Z6566 u119 119),Z2336,Z2336⟩,⟨Z3424,Z7695,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z853 65),(R Z4964 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1805,(R Z5604 u96 96),Z1805,Z1805⟩,⟨Z2607,Z6832,Z2607,Z2607⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1124,(R (R (R Z5123 u20 20) u84 84) u96 96),Z1124,Z1124⟩,⟨(R u7 Z1986 7),Z5794,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2850 u63 63),(R Z7026 u119 119),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z305 7),Z4232,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1343,Z5273,Z1343,Z1343⟩,⟨Z2212,Z6218,Z2212,Z2212⟩,⟨(R Z3118 u128 128),Z7510,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4578,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R Z1579 u63 63),Z5462,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2427 u63 63),Z6662,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3498,Z7751,Z3498,Z3498⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z4999 u78 78) u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1829,(R Z5627 u96 96),Z1829,Z1829⟩,⟨Z2647,Z6863,Z2647,Z2647⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4086 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1161 71),(R (R Z5146 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2049,Z5966,Z2049,Z2049⟩,⟨(R (R Z2926 u119 119) u128 128),Z7154,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4371 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1385,(R Z5342 u96 96),Z1385,Z1385⟩,⟨Z2239,Z6390,Z2239,Z2239⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7578,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z609,Z4643,Z609,Z609⟩,⟨(R u65 Z1701 65),(R Z5519 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u112 (R u80 Z2493 80) 112),Z6727,(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,⟨Z3545,Z7801,Z3545,Z3545⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5057 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,(R Z5657 u100 100),Z1894,Z1894⟩,⟨Z2674,Z6890,Z2674,Z2674⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4140 u20 20) u84 84) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u96 96),(R (R Z5184 u20 20) u84 84),(R (R (R Z1233 u72 72) u84 84) u96 96),(R (R (R Z1233 u72 72) u84 84) u96 96)⟩,⟨(R u121 Z2117 121),Z6038,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),Z7249,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4436 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1424,(R Z5361 u100 100),Z1424,Z1424⟩,⟨(R u112 Z2280 112),Z6478,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3357,Z7623,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4909 u20 20) u78 78) u84 84) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,Z5579,Z1756,Z1756⟩,⟨(R u121 Z2550 121),Z6774,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3593,Z7828,Z3593,Z3593⟩⟩,⟨⟨Z1064,(R (R Z5078 u20 20) u84 84),Z1064,Z1064⟩,⟨Z1923,(R Z5684 u100 100),Z1923,Z1923⟩,⟨(R (R Z2716 u84 84) u100 100),Z6926,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1107,(R (R Z5109 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1966,Z5750,Z1966,Z1966⟩,⟨(R u126 Z2812 126),Z6988,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z267,(R Z4203 u96 96),Z267,Z267⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5245 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2180,Z6142,Z2180,Z2180⟩,⟨(R u121 Z3048 121),Z7359,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4508 u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1498 u125 125),(R Z5433 u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2346 u125 125),Z6606,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3430,Z7713,Z3430,Z3430⟩⟩,⟨⟨Z864,(R (R Z4980 u78 78) u96 96),Z864,Z864⟩,⟨(R Z1816 u100 100),(R Z5609 u96 96),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2612,Z6842,Z2612,Z2612⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,(R (R (R Z5128 u20 20) u84 84) u100 100),Z1128,Z1128⟩,⟨(R u7 Z1993 7),Z5814,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2885,Z7046,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z314 7),Z4243,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1355,Z5305,Z1355,Z1355⟩,⟨Z2220,Z6254,Z2220,Z2220⟩,⟨(R u126 Z3205 126),Z7524,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4602,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5476,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z6678,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3505,Z7759,Z3505,Z3505⟩⟩,⟨⟨Z915,(R Z5015 u78 78),Z915,Z915⟩,⟨Z1833,(R Z5638 u96 96),Z1833,Z1833⟩,⟨Z2659,Z6867,Z2659,Z2659⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4114 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1172 71),(R (R Z5157 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2055 u48 48),Z5990,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2939 57),Z7163,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,Z4386,Z387,Z387⟩,⟨Z1390,(R Z5347 u96 96),Z1390,Z1390⟩,⟨Z2244,Z6410,Z2244,Z2244⟩,⟨Z3318,Z7590,Z3318,Z3318⟩⟩,⟨⟨Z621,Z4683,Z621,Z621⟩,⟨Z1723,(R Z5524 u100 100),Z1723,Z1723⟩,⟨Z2507,Z6741,Z2507,Z2507⟩,⟨Z3563,Z7808,Z3563,Z3563⟩⟩,⟨⟨Z1023,(R (R (R Z5061 u20 20) u84 84) u100 100),Z1023,Z1023⟩,⟨Z1899,(R Z5661 u100 100),Z1899,Z1899⟩,⟨Z2683,Z6894,Z2683,Z2683⟩,Z3737⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4147 u20 20) u84 84),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u57 Z1242 57),(R (R Z5190 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z6062,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2963 121),Z7254,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4448 u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1447,Z5380,Z1447,Z1447⟩,⟨Z2295,Z6502,Z2295,Z2295⟩,⟨Z3375,Z7639,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4919 u20 20) u78 78) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1760 u100 100),(R (R Z5588 u96 96) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2563,Z6796,Z2563,Z2563⟩,⟨Z3606,Z7844,Z3606,Z3606⟩⟩,⟨⟨Z1073,(R (R Z5084 u20 20) u84 84),Z1073,Z1073⟩,⟨Z1931,(R Z5695 u100 100),Z1931,Z1931⟩,⟨Z2735,Z6947,Z2735,Z2735⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3839,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1113,(R (R Z5113 u20 20) u84 84),Z1113,Z1113⟩,⟨Z1972,Z5775,Z1972,Z1972⟩,⟨(R u126 Z2818 126),Z6996,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z272,Z4211,Z272,Z272⟩,⟨Z1319,(R Z5252 u100 100),Z1319,Z1319⟩,⟨Z2187,Z6162,Z2187,Z2187⟩,⟨(R u121 Z3058 121),Z7378,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4539,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u126 Z1544 126),(R Z5440 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2382 126),Z6622,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3446,Z7723,Z3446,Z3446⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4986 u78 78) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1821,(R Z5614 u96 96),Z1821,Z1821⟩,⟨Z2623,Z6846,Z2623,Z2623⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3939,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1139 7),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z5855,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u64 Z2895 64),Z7130,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4263 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,Z5324,Z1372,Z1372⟩,⟨Z2226,Z6358,Z2226,Z2226⟩,⟨(R u126 Z3209 126),Z7540,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z587 76),Z4614,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u1 Z1666 1),Z5504,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2444 127),Z6702,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3521,Z7764,Z3521,Z3521⟩⟩,⟨⟨(R Z940 u20 20),(R Z5027 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1837,(R Z5643 u96 96),Z1837,Z1837⟩,⟨(R Z2664 u119 119),Z6878,(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4124 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1202,(R (R Z5166 u20 20) u84 84),Z1202,Z1202⟩,⟨(R u112 Z2070 112),Z6006,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2946 57),Z7178,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4414,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1394,(R Z5352 u100 100),Z1394,Z1394⟩,⟨(R (R Z2264 u12 12) u48 48),Z6434,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3324,Z7594,Z3324,Z3324⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4699,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1734,(R Z5529 u100 100),Z1734,Z1734⟩,⟨(R u57 Z2518 57),Z6746,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,Z7815,Z3569,Z3569⟩⟩,⟨⟨Z1049,(R (R Z5065 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1905,(R Z5669 u100 100),Z1905,Z1905⟩,⟨(R Z2692 u20 20),Z6898,(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z3754⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4156 u20 20) u84 84),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u121 Z1268 121),(R Z5209 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2136,Z6082,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7273,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4456 u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5391,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6534,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3385,Z7667,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z817 1),(R Z4935 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u100 100),(R (R Z5593 u96 96) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2584 u58 58),Z6802,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3611⟩,⟨⟨Z1077,(R (R (R Z5089 u20 20) u84 84) u96 96),Z1077,Z1077⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5700 u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6954,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3809,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5098 u20 20) u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1957,Z5714,Z1957,Z1957⟩,⟨(R Z2770 u125 125),Z6964,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4174 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5236 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6106,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z7288,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z486,(R Z4484 u100 100),Z486,Z486⟩,⟨Z1476,Z5410,Z1476,Z1476⟩,⟨Z2330,Z6554,Z2330,Z2330⟩,⟨Z3413,Z7689,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4953 u78 78) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,(R Z5599 u96 96),Z1790,Z1790⟩,⟨Z2596,Z6818,Z2596,Z2596⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1119,(R (R (R Z5119 u20 20) u84 84) u96 96),Z1119,Z1119⟩,⟨Z1977,Z5786,Z1977,Z1977⟩,⟨(R Z2847 u63 63),Z7017,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4220,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1338,Z5264,Z1338,Z1338⟩,⟨Z2198,Z6202,Z2198,Z2198⟩,⟨Z3091,Z7494,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z576 76),Z4558,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1565,(R Z5451 u100 100),Z1565,Z1565⟩,⟨Z2412,Z6646,Z2412,Z2412⟩,⟨Z3458,Z7744,Z3458,Z3458⟩⟩,⟨⟨Z908,(R (R Z4994 u78 78) u100 100),Z908,Z908⟩,⟨Z1826,(R Z5622 u96 96),Z1826,Z1826⟩,⟨Z2637,Z6858,Z2637,Z2637⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4072 u78 78) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1148 7),(R (R Z5139 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),Z5869,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2920,Z7148,Z2920,Z2920⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),Z4306,(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1379,Z5338,Z1379,Z1379⟩,⟨Z2236,Z6378,Z2236,Z2236⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7557,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z592 76),Z4635,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1695 65),(R Z5512 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u112 (R u80 Z2487 80) 112),Z6720,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3531,Z7798,Z3531,Z3531⟩⟩,⟨⟨Z958,(R Z5049 u78 78),Z958,Z958⟩,⟨Z1879,(R Z5650 u96 96),Z1879,Z1879⟩,⟨Z2669,Z6887,Z2669,Z2669⟩,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4135 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R Z5178 u20 20) u84 84),(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,⟨(R u57 Z2095 57),(R Z6026 u119 119),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2952 121),Z7223,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4428 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5358 u100 100),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u112 Z2274 112),Z6462,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3352,Z7613,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z4904 u20 20) u78 78) u84 84),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1744,Z5549,Z1744,Z1744⟩,⟨(R u121 Z2544 121),Z6761,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3585,Z7823,Z3585,Z3585⟩⟩,⟨⟨Z1058,(R (R (R Z5075 u20 20) u84 84) u96 96),Z1058,Z1058⟩,⟨Z1920,(R Z5678 u100 100),Z1920,Z1920⟩,⟨(R Z2713 u100 100),Z6919,(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1104,(R (R (R Z5103 u20 20) u84 84) u100 100),Z1104,Z1104⟩,⟨Z1962,Z5743,Z1962,Z1962⟩,⟨(R u126 Z2806 126),Z6980,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4182 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1288,(R Z5242 u96 96),Z1288,Z1288⟩,⟨Z2171,Z6130,Z2171,Z2171⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7346,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4500 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1490,Z5429,Z1490,Z1490⟩,⟨(R Z2342 u125 125),Z6586,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3425,Z7698,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4966 u78 78) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u100 100),(R Z5605 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2608,Z6835,Z2608,Z2608⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1125,(R (R (R Z5124 u20 20) u84 84) u96 96),Z1125,Z1125⟩,⟨(R u7 Z1987 7),Z5805,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2851 u63 63),Z7027,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4235,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1346,Z5275,Z1346,Z1346⟩,⟨Z2213,Z6226,Z2213,Z2213⟩,⟨(R Z3119 u128 128),Z7515,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u76 Z580 76),Z4582,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u127 Z1592 127),Z5465,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u112 Z2428 112),Z6666,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3500,Z7752,Z3500,Z3500⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z5000 u78 78) u100 100),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1830,(R Z5628 u96 96),Z1830,Z1830⟩,⟨Z2648,Z6864,Z2648,Z2648⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4091 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1163 71),(R (R Z5151 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2052 u48 48),Z5974,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R Z2928 u119 119) u128 128),Z7155,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4372 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1386,(R Z5343 u96 96),Z1386,Z1386⟩,⟨Z2240,Z6394,Z2240,Z2240⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7581,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z612,Z4644,Z612,Z612⟩,⟨(R u65 Z1703 65),(R Z5521 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 (R u80 Z2495 80) 112),Z6731,(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩,⟨Z3546,(R Z7802 u119 119),Z3546,Z3546⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5058 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1895,(R Z5658 u100 100),Z1895,Z1895⟩,⟨Z2677,Z6891,Z2677,Z2677⟩,Z3732⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4142 u20 20) u84 84) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R Z5185 u20 20) u84 84),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R u121 Z2119 121),Z6046,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2957 121),Z7250,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,(R Z4439 u96 96),Z436,Z436⟩,⟨(R u76 Z1430 76),Z5369,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u112 (R u76 Z2281 76) 112),Z6486,(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,⟨Z3359,Z7627,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4912 u20 20) u78 78) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,Z5582,Z1757,Z1757⟩,⟨(R u121 Z2551 121),Z6775,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3594,Z7830,Z3594,Z3594⟩⟩,⟨⟨Z1067,(R (R Z5079 u20 20) u84 84),Z1067,Z1067⟩,⟨Z1924,(R Z5685 u100 100),Z1924,Z1924⟩,⟨(R (R Z2717 u84 84) u100 100),Z6930,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,(R (R Z5110 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1968,Z5755,Z1968,Z1968⟩,⟨(R u126 Z2813 126),Z6990,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z268,(R Z4204 u96 96),Z268,Z268⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5248 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2183,Z6146,Z2183,Z2183⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7360,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z519,Z4515,Z519,Z519⟩,⟨(R Z1499 u125 125),(R Z5434 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2347 u125 125),Z6610,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3441,Z7714,Z3441,Z3441⟩⟩,⟨⟨Z873,(R (R Z4981 u78 78) u96 96),Z873,Z873⟩,⟨Z1817,(R Z5611 u96 96),Z1817,Z1817⟩,⟨Z2613,Z6843,Z2613,Z2613⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3903 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,(R (R (R Z5129 u20 20) u84 84) u100 100),Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z5826,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u64 Z2886 64),Z7049,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4247,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1358,Z5308,Z1358,Z1358⟩,⟨Z2222,Z6262,Z2222,Z2222⟩,⟨(R u126 Z3206 126),Z7529,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4603,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1611,Z5479,Z1611,Z1611⟩,⟨(R u127 (R u112 Z2435 112) 127),Z6682,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3506,Z7760,Z3506,Z3506⟩⟩,⟨⟨(R Z916 u84 84),(R Z5016 u78 78),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1834,(R Z5639 u96 96),Z1834,Z1834⟩,⟨(R Z2660 u119 119),Z6870,(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4115 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,(R (R Z5161 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u112 Z2058 112),Z5994,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2940 57),Z7164,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4391,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,(R Z5348 u96 96),Z1391,Z1391⟩,⟨Z2245,Z6418,Z2245,Z2245⟩,⟨Z3319,Z7591,Z3319,Z3319⟩⟩,⟨⟨Z625,Z4687,Z625,Z625⟩,⟨Z1724,(R Z5526 u100 100),Z1724,Z1724⟩,⟨(R u57 Z2509 57),Z6743,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z7810,Z3564,Z3564⟩⟩,⟨⟨Z1032,(R (R Z5062 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1900,(R Z5663 u100 100),Z1900,Z1900⟩,⟨Z2687,Z6895,Z2687,Z2687⟩,Z3738⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4150 u20 20) u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u57 Z1244 57),(R Z5195 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),Z6070,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7265,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4451 u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1459,Z5384,Z1459,Z1459⟩,⟨Z2310,Z6506,Z2310,Z2310⟩,⟨Z3380,Z7641,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4924 u78 78) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1761 u100 100),(R (R Z5589 u96 96) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2576,Z6799,Z2576,Z2576⟩,⟨Z3608,(R Z7845 u119 119),Z3608,Z3608⟩⟩,⟨⟨Z1074,(R (R Z5085 u20 20) u84 84),Z1074,Z1074⟩,⟨Z1937,(R Z5696 u100 100),Z1937,Z1937⟩,⟨(R (R Z2740 u54 54) u61 61),Z6949,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R (R (R (R Z5115 u20 20) u84 84) u96 96) u100 100),Z1114,Z1114⟩,⟨Z1973,Z5777,Z1973,Z1973⟩,⟨Z2821,Z6997,Z2821,Z2821⟩⟩,⟨⟨Z292,Z4212,Z292,Z292⟩,⟨Z1325,(R Z5256 u100 100),Z1325,Z1325⟩,⟨Z2188,Z6178,Z2188,Z2188⟩,⟨(R u121 Z3059 121),Z7379,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z535,Z4543,Z535,Z535⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5441 u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6626 u119 119),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3451,Z7727,Z3451,Z3451⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4987 u78 78) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1822,(R Z5615 u96 96),Z1822,Z1822⟩,⟨Z2626,(R Z6847 u119 119),Z2626,Z2626⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3955,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5134 u20 20) u84 84) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z5858,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2897,Z7132,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z326 71),(R Z4264 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1374,Z5325,Z1374,Z1374⟩,⟨Z2230,Z6362,Z2230,Z2230⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7546,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z588 76),Z4615,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1672 1),Z5506,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u112 Z2481 112),(R Z6710 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3524,(R Z7768 u119 119),Z3524,Z3524⟩⟩,⟨⟨(R Z941 u20 20),(R Z5034 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1838,(R Z5644 u96 96),Z1838,Z1838⟩,⟨(R Z2665 u119 119),Z6879,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4126 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1203 u20 20),(R (R Z5167 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2079 u72 72) u100 100),Z6010,(R (R Z2079 u72 72) u100 100),(R (R Z2079 u72 72) u100 100)⟩,⟨(R u57 Z2947 57),Z7208,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4416,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1395,(R Z5353 u100 100),Z1395,Z1395⟩,⟨(R Z2266 u12 12),Z6442,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3326,Z7595,Z3326,Z3326⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4703,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1735,(R Z5530 u100 100),Z1735,Z1735⟩,⟨(R u121 Z2535 121),Z6754,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,(R Z7817 u119 119),Z3570,Z3570⟩⟩,⟨⟨Z1051,(R (R Z5069 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1908,(R Z5670 u100 100),Z1908,Z1908⟩,⟨Z2693,Z6899,Z2693,Z2693⟩,Z3755⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z4158 u20 20) u84 84),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u121 Z1270 121),Z5213,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2145,Z6090,Z2145,Z2145⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7274,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z476,(R Z4460 u96 96),Z476,Z476⟩,⟨(R (R Z1470 u30 30) u61 61),Z5395,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6538,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3386,Z7669,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4939 u78 78) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R (R Z5594 u96 96) u100 100),Z1765,Z1765⟩,⟨(R (R Z2585 u54 54) u58 58),Z6808,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3613⟩,⟨⟨Z1079,(R (R (R Z5090 u20 20) u84 84) u100 100),Z1079,Z1079⟩,⟨Z1951,(R Z5702 u100 100),Z1951,Z1951⟩,⟨Z2764,Z6955,Z2764,Z2764⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3818,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5099 u20 20) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1959,Z5715,Z1959,Z1959⟩,⟨(R (R Z2771 u119 119) u125 125),Z6975,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4176 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5237 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6114,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),Z7313,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4491 u100 100),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1484,Z5413,Z1484,Z1484⟩,⟨Z2332,Z6558,Z2332,Z2332⟩,⟨Z3415,Z7690,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z849 65),(R Z4956 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R Z5602 u96 96),Z1791,Z1791⟩,⟨Z2598,Z6822,Z2598,Z2598⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1121,(R (R (R Z5121 u20 20) u84 84) u96 96),Z1121,Z1121⟩,⟨(R u7 Z1981 7),Z5791,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2848,Z7018,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z302 7),Z4224,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1339,Z5266,Z1339,Z1339⟩,⟨Z2207,Z6206,Z2207,Z2207⟩,⟨(R Z3095 u58 58),Z7505,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4559,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R Z1577 u63 63),(R Z5452 u100 100),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2423 u48 48),(R Z6650 u119 119),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3488,Z7749,Z3488,Z3488⟩⟩,⟨⟨Z909,(R (R Z4996 u78 78) u100 100),Z909,Z909⟩,⟨Z1827,(R Z5623 u96 96),Z1827,Z1827⟩,⟨Z2642,Z6859,Z2642,Z2642⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4076 u78 78) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1149 7),(R (R Z5142 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z5958,Z2030,Z2030⟩,⟨Z2923,Z7150,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z335 7),Z4308,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1381,(R (R Z5340 u96 96) u100 100),Z1381,Z1381⟩,⟨Z2237,Z6382,Z2237,Z2237⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),Z7561,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z596 76),Z4640,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1698 65),(R Z5515 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 (R u80 Z2489 80) 112),Z6721,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨Z3533,Z7799,Z3533,Z3533⟩⟩,⟨⟨Z961,(R Z5052 u78 78),Z961,Z961⟩,⟨Z1885,(R Z5653 u100 100),Z1885,Z1885⟩,⟨Z2671,Z6888,Z2671,Z2671⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4138 u20 20) u84 84) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1231 u72 72) u84 84),(R (R Z5180 u20 20) u84 84),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u121 Z2112 121),Z6030,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2953 121),Z7241,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4430 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5359 u100 100),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u112 (R u76 Z2275 76) 112),Z6466,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3353,Z7614,Z3353,Z3353⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4905 u20 20) u78 78) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1746,Z5557,Z1746,Z1746⟩,⟨(R u121 Z2547 121),Z6769,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,Z7825,Z3589,Z3589⟩⟩,⟨⟨Z1060,(R (R (R Z5076 u20 20) u84 84) u100 100),Z1060,Z1060⟩,⟨Z1921,(R Z5681 u100 100),Z1921,Z1921⟩,⟨(R Z2714 u84 84),Z6920,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3824,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1105,(R (R Z5106 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1963,Z5745,Z1963,Z1963⟩,⟨(R u126 Z2807 126),Z6982,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4184 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1302,(R Z5243 u96 96),Z1302,Z1302⟩,⟨Z2173,Z6134,Z2173,Z2173⟩,⟨(R u121 Z3046 121),Z7355,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4503 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1495 u125 125),(R (R Z5431 u96 96) u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2344 u125 125),(R Z6598 u119 119),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3427,Z7705,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z856 65),(R Z4977 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1814 u100 100),(R Z5606 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2610,Z6840,Z2610,Z2610⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1126,(R (R (R Z5125 u20 20) u84 84) u96 96),Z1126,Z1126⟩,⟨(R u7 Z1990 7),Z5809,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,Z7031,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z309 7),Z4239,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1347,Z5283,Z1347,Z1347⟩,⟨Z2216,(R Z6230 u119 119),Z2216,Z2216⟩,⟨(R Z3120 u128 128),Z7518,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z581 76),Z4583,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u127 Z1594 127),Z5469,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u112 Z2429 112),(R Z6670 u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3501,(R Z7753 u119 119),Z3501,Z3501⟩⟩,⟨⟨(R Z913 u84 84),(R Z5008 u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1831,(R Z5629 u96 96),Z1831,Z1831⟩,⟨Z2649,Z6865,Z2649,Z2649⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4103 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1167 71),(R (R Z5154 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2053,Z5982,Z2053,Z2053⟩,⟨(R (R Z2929 u119 119) u128 128),Z7156,(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4376 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1388,(R Z5344 u96 96),Z1388,Z1388⟩,⟨Z2241,(R Z6398 u119 119),Z2241,Z2241⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7588,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z615,Z4675,Z615,Z615⟩,⟨(R u65 Z1704 65),(R Z5522 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u112 (R u80 Z2498 80) 112),Z6738,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,⟨Z3547,Z7803,Z3547,Z3547⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5059 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1897,(R Z5659 u100 100),Z1897,Z1897⟩,⟨Z2678,Z6892,Z2678,Z2678⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4144 u20 20) u84 84) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1235,(R (R Z5187 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z6050,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2961 121),Z7252,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,(R Z4440 u96 96),Z440,Z440⟩,⟨(R u76 Z1436 76),Z5371,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u76 Z2284 76),(R Z6490 u119 119),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3372,Z7628,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4915 u20 20) u78 78) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,Z5584,Z1758,Z1758⟩,⟨Z2556,Z6794,Z2556,Z2556⟩,⟨Z3595,Z7837,Z3595,Z3595⟩⟩,⟨⟨Z1070,(R (R Z5080 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1925,(R Z5693 u100 100),Z1925,Z1925⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z6931 u119 119),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1109,(R (R Z5111 u20 20) u84 84),Z1109,Z1109⟩,⟨Z1969,Z5759,Z1969,Z1969⟩,⟨(R u126 Z2815 126),Z6994,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z269,(R Z4207 u100 100),Z269,Z269⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5249 u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2185,Z6150,Z2185,Z2185⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7370,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u76 Z522 76),Z4523,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 Z1533 126),(R Z5437 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6614,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3443,Z7715,Z3443,Z3443⟩⟩,⟨⟨Z882,(R (R Z4982 u78 78) u96 96),Z882,Z882⟩,⟨Z1819,(R Z5612 u96 96),Z1819,Z1819⟩,⟨Z2619,Z6844,Z2619,Z2619⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3915,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z5830,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u64 Z2887 64),Z7097,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4248,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1363,Z5310,Z1363,Z1363⟩,⟨Z2223,Z6350,Z2223,Z2223⟩,⟨(R u126 Z3207 126),(R Z7530 u119 119),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4607,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1659,Z5497,Z1659,Z1659⟩,⟨(R u127 Z2439 127),(R Z6686 u119 119),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3517,Z7761,Z3517,Z3517⟩⟩,⟨⟨Z917,(R Z5017 u78 78),Z917,Z917⟩,⟨Z1835,(R Z5640 u96 96),Z1835,Z1835⟩,⟨(R Z2661 u119 119),Z6874,(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4116 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1197,(R (R Z5162 u20 20) u84 84),Z1197,Z1197⟩,⟨Z2059,Z5998,Z2059,Z2059⟩,⟨(R u57 Z2941 57),Z7167,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4403,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,(R Z5349 u96 96),Z1392,Z1392⟩,⟨Z2250,Z6422,Z2250,Z2250⟩,⟨Z3321,Z7592,Z3321,Z3321⟩⟩,⟨⟨Z644,Z4688,Z644,Z644⟩,⟨Z1726,(R Z5527 u100 100),Z1726,Z1726⟩,⟨(R u57 Z2512 57),Z6744,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,Z7812,Z3566,Z3566⟩⟩,⟨⟨Z1044,(R (R Z5063 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1902,(R Z5664 u100 100),Z1902,Z1902⟩,⟨(R Z2690 u20 20),Z6896,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3739⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4151 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1248 57),Z5204,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z6074,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7268,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4452 u96 96),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1461,Z5385,Z1461,Z1461⟩,⟨(R (R Z2316 u46 46) u61 61),Z6514,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3382,Z7661,Z3382,Z3382⟩⟩,⟨⟨Z811,(R Z4927 u78 78),Z811,Z811⟩,⟨(R Z1762 u100 100),(R (R Z5590 u96 96) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6800,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3609,Z7849,Z3609,Z3609⟩⟩,⟨⟨Z1075,(R (R Z5086 u20 20) u84 84),Z1075,Z1075⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5698 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6952,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1115,(R (R (R Z5116 u20 20) u84 84) u96 96),Z1115,Z1115⟩,⟨Z1974,Z5779,Z1974,Z1974⟩,⟨Z2826,Z6999,Z2826,Z2826⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4214,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1331,Z5258,Z1331,Z1331⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨(R u121 Z3060 121),Z7386,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4547,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1553,(R Z5443 u100 100),Z1553,Z1553⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6634,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3454,Z7734,Z3454,Z3454⟩⟩,⟨⟨Z895,(R (R Z4988 u78 78) u96 96),Z895,Z895⟩,⟨Z1823,(R Z5617 u96 96),Z1823,Z1823⟩,⟨Z2630,Z6849,Z2630,Z2630⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4050 u20 20) u78 78) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z5135 u20 20) u84 84) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),Z5860,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u64 Z2898 64),Z7133,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4268 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1375,(R Z5327 u96 96),Z1375,Z1375⟩,⟨Z2232,Z6366,Z2232,Z2232⟩,⟨(R u127 Z3256 127),Z7547,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4616,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u65 Z1689 65),(R (R Z5509 u96 96) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2482 112),Z6713,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3525,Z7769,Z3525,Z3525⟩⟩,⟨⟨(R Z942 u20 20),(R Z5043 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1839,(R Z5645 u96 96),Z1839,Z1839⟩,⟨Z2666,(R Z6880 u119 119),Z2666,Z2666⟩,Z3713⟩⟩,⟨⟨⟨Z88,(R (R Z4127 u20 20) u84 84),Z88,Z88⟩,⟨(R Z1205 u20 20),(R (R Z5168 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2083,Z6014,Z2083,Z2083⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7211,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4423 u96 96) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1398,(R Z5354 u100 100),Z1398,Z1398⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z6446 u119 119),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3339,(R Z7596 u119 119),Z3339,Z3339⟩⟩,⟨⟨(R Z651 u79 79),Z4711,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1737,Z5532,Z1737,Z1737⟩,⟨(R u121 Z2538 121),Z6757,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3572,Z7818,Z3572,Z3572⟩⟩,⟨⟨Z1053,(R (R Z5070 u20 20) u84 84),Z1053,Z1053⟩,⟨Z1911,(R Z5672 u100 100),Z1911,Z1911⟩,⟨Z2694,(R Z6900 u119 119),Z2694,Z2694⟩,Z3756⟩⟩,⟨⟨⟨Z194,(R (R Z4167 u20 20) u84 84),Z194,Z194⟩,⟨(R u121 Z1271 121),Z5220,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z6094,Z2151,Z2151⟩,⟨Z3018,Z7276,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z480 76),(R Z4471 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5404,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z6542,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3388,Z7673,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z840 65),(R Z4942 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,(R (R Z5595 u96 96) u100 100),Z1773,Z1773⟩,⟨(R (R Z2586 u54 54) u58 58),Z6811,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3620⟩,⟨⟨Z1082,(R (R Z5093 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1954,(R Z5703 u100 100),Z1954,Z1954⟩,⟨(R (R Z2766 u119 119) u125 125),Z6957,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3821,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5100 u20 20) u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1960,Z5723,Z1960,Z1960⟩,⟨(R u126 Z2800 126),Z6976,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4179 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5238 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2164,Z6118,Z2164,Z2164⟩,⟨(R u57 Z3033 57),Z7322,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,(R Z4492 u100 100),Z493,Z493⟩,⟨Z1485,Z5415,Z1485,Z1485⟩,⟨Z2334,Z6562,Z2334,Z2334⟩,⟨Z3422,Z7692,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z851 65),(R Z4962 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1803,(R Z5603 u96 96),Z1803,Z1803⟩,⟨Z2602,Z6829,Z2602,Z2602⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1123,(R (R (R Z5122 u20 20) u84 84) u96 96),Z1123,Z1123⟩,⟨(R u7 Z1984 7),Z5793,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2849 u63 63),Z7019,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z304 7),Z4230,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1341,Z5268,Z1341,Z1341⟩,⟨Z2210,Z6214,Z2210,Z2210⟩,⟨Z3117,Z7508,Z3117,Z3117⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4575,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R Z1578 u63 63),Z5460,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6654,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3489,Z7750,Z3489,Z3489⟩⟩,⟨⟨Z910,(R (R Z4997 u78 78) u100 100),Z910,Z910⟩,⟨Z1828,(R Z5626 u96 96),Z1828,Z1828⟩,⟨Z2643,Z6861,Z2643,Z2643⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4082 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1158 71),(R (R Z5145 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2042,Z5962,Z2042,Z2042⟩,⟨(R (R Z2925 u119 119) u128 128),Z7153,(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4339,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,(R Z5341 u96 96),Z1384,Z1384⟩,⟨Z2238,Z6386,Z2238,Z2238⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),Z7568,(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩,⟨⟨Z599,Z4642,Z599,Z599⟩,⟨(R u65 Z1700 65),(R Z5518 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 Z2491 112),Z6724,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3534,Z7800,Z3534,Z3534⟩⟩,⟨⟨(R Z964 u84 84),(R Z5054 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1893,(R Z5655 u100 100),Z1893,Z1893⟩,⟨Z2672,Z6889,Z2672,Z2672⟩,Z3727⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4139 u20 20) u84 84) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1232 u72 72) u96 96),(R (R Z5181 u20 20) u84 84),(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨(R u121 Z2115 121),Z6034,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2955 121),Z7244,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4434 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1423 76),(R Z5360 u100 100),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u76 Z2278 76),Z6474,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3355,Z7616,Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R (R Z4908 u20 20) u78 78) u84 84) u96 96),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1755,Z5575,Z1755,Z1755⟩,⟨(R u121 Z2548 121),Z6772,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,Z7827,Z3591,Z3591⟩⟩,⟨⟨Z1062,(R (R Z5077 u20 20) u84 84),Z1062,Z1062⟩,⟨Z1922,(R Z5682 u100 100),Z1922,Z1922⟩,⟨(R (R Z2715 u84 84) u100 100),Z6925,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3825,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1106,(R (R Z5107 u20 20) u84 84),Z1106,Z1106⟩,⟨Z1965,Z5748,Z1965,Z1965⟩,⟨(R u126 Z2809 126),Z6985,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z247,Z4200,Z247,Z247⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5244 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2177,Z6138,Z2177,Z2177⟩,⟨(R u121 Z3047 121),Z7358,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4507 u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1496 u125 125),(R Z5432 u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2345 u125 125),Z6602,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3428,Z7708,Z3428,Z3428⟩⟩,⟨⟨Z859,(R (R (R Z4979 u78 78) u96 96) u100 100),Z859,Z859⟩,⟨(R Z1815 u100 100),(R Z5608 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2611,Z6841,Z2611,Z2611⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,(R (R (R Z5127 u20 20) u84 84) u100 100),Z1127,Z1127⟩,⟨(R u7 Z1992 7),Z5812,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2884,Z7045,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z310 7),Z4240,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1349,Z5301,Z1349,Z1349⟩,⟨Z2217,Z6238,Z2217,Z2217⟩,⟨(R u126 Z3204 126),Z7520,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z582 76),Z4590,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u127 Z1597 127),Z5471,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z6674,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3503,(R Z7758 u119 119),Z3503,Z3503⟩⟩,⟨⟨(R Z914 u84 84),(R Z5010 u78 78),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1832,(R Z5630 u96 96),Z1832,Z1832⟩,⟨Z2655,Z6866,Z2655,Z2655⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4107 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1169 71),(R (R Z5155 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2054 u48 48),Z5986,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R Z2930 u128 128),Z7158,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4382,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1389,(R Z5346 u96 96),Z1389,Z1389⟩,⟨Z2242,Z6406,Z2242,Z2242⟩,⟨Z3317,Z7589,Z3317,Z3317⟩⟩,⟨⟨Z620,Z4679,Z620,Z620⟩,⟨Z1712,(R Z5523 u100 100),Z1712,Z1712⟩,⟨(R (R u112 Z2501 112) u128 128),Z6740,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3550,Z7806,Z3550,Z3550⟩⟩,⟨⟨Z969,(R (R (R Z5060 u20 20) u84 84) u96 96),Z969,Z969⟩,⟨Z1898,(R Z5660 u100 100),Z1898,Z1898⟩,⟨Z2680,Z6893,Z2680,Z2680⟩,Z3735⟩⟩,⟨⟨⟨Z141,(R (R Z4146 u20 20) u84 84),Z141,Z141⟩,⟨(R u57 Z1239 57),(R (R Z5188 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z6058,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2962 121),Z7253,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z459,(R Z4447 u96 96),Z459,Z459⟩,⟨(R (R Z1442 u84 84) u96 96),Z5373,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u112 (R u76 Z2287 76) 112),Z6494,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3373,Z7636,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4918 u20 20) u78 78) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1759 u100 100),(R (R Z5587 u96 96) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2560,Z6795,Z2560,Z2560⟩,⟨Z3596,Z7843,Z3596,Z3596⟩⟩,⟨⟨Z1072,(R (R Z5082 u20 20) u84 84),Z1072,Z1072⟩,⟨Z1928,(R Z5694 u100 100),Z1928,Z1928⟩,⟨Z2719,Z6946,Z2719,Z2719⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1110,(R (R Z5112 u20 20) u84 84),Z1110,Z1110⟩,⟨Z1971,Z5766,Z1971,Z1971⟩,⟨(R u126 Z2816 126),Z6995,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z270,(R Z4208 u100 100),Z270,Z270⟩,⟨Z1316,(R Z5250 u100 100),Z1316,Z1316⟩,⟨Z2186,Z6154,Z2186,Z2186⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7375,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u76 Z523 76),Z4535,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u126 Z1535 126),(R Z5439 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2380 126),Z6618,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3445,Z7716,Z3445,Z3445⟩⟩,⟨⟨Z884,(R (R Z4985 u78 78) u96 96),Z884,Z884⟩,⟨Z1820,(R Z5613 u96 96),Z1820,Z1820⟩,⟨Z2620,Z6845,Z2620,Z2620⟩,Z3663⟩⟩,⟨⟨⟨Z35,Z3931,Z35,Z35⟩,⟨(R u7 Z1135 7),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z5835,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2888,Z7129,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z317 7),Z4255,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1364,Z5321,Z1364,Z1364⟩,⟨Z2224,Z6354,Z2224,Z2224⟩,⟨(R u126 Z3208 126),Z7532,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4610,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u1 Z1663 1),Z5501,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2441 127),Z6694,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3519,Z7763,Z3519,Z3519⟩⟩,⟨⟨(R Z938 u20 20),(R Z5019 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1836,(R Z5641 u96 96),Z1836,Z1836⟩,⟨(R Z2662 u119 119),Z6876,(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4123 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1198,(R (R Z5163 u20 20) u84 84),Z1198,Z1198⟩,⟨(R u112 Z2064 112),Z6002,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2945 57),Z7168,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4408,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R Z5350 u96 96),Z1393,Z1393⟩,⟨Z2256,Z6430,Z2256,Z2256⟩,⟨Z3322,Z7593,Z3322,Z3322⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4695,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1729,(R Z5528 u100 100),Z1729,Z1729⟩,⟨(R u57 Z2515 57),Z6745,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3568,Z7813,Z3568,Z3568⟩⟩,⟨⟨Z1046,(R (R Z5064 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1903,(R Z5666 u100 100),Z1903,Z1903⟩,⟨(R Z2691 u20 20),Z6897,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4154 u20 20) u84 84),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u121 Z1265 121),Z5206,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2131,Z6078,Z2131,Z2131⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7270,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4455 u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1464,Z5388,Z1464,Z1464⟩,⟨(R (R Z2318 u46 46) u61 61),Z6526,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3384,Z7665,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z814 1),(R Z4933 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,(R (R Z5592 u96 96) u100 100),Z1763,Z1763⟩,⟨(R (R Z2582 u54 54) u58 58),Z6801,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3610⟩,⟨⟨Z1076,(R (R Z5088 u20 20) u84 84),Z1076,Z1076⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5699 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6953,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1116,(R (R (R Z5117 u20 20) u84 84) u96 96),Z1116,Z1116⟩,⟨Z1975,Z5781,Z1975,Z1975⟩,⟨Z2828,Z7009,Z2828,Z2828⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4216,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1336,Z5259,Z1336,Z1336⟩,⟨Z2194,Z6190,Z2194,Z2194⟩,⟨Z3071,Z7388,Z3071,Z3071⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4548,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1554,(R Z5448 u100 100),Z1554,Z1554⟩,⟨(R u126 Z2391 126),Z6638,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3455,Z7741,Z3455,Z3455⟩⟩,⟨⟨Z899,(R (R Z4989 u78 78) u96 96),Z899,Z899⟩,⟨Z1824,(R Z5619 u96 96),Z1824,Z1824⟩,⟨Z2632,Z6852,Z2632,Z2632⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4051 u20 20) u78 78) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z5864,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2916,Z7135,Z2916,Z2916⟩⟩,⟨⟨(R u71 Z329 71),Z4283,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1376,Z5334,Z1376,Z1376⟩,⟨Z2233,Z6370,Z2233,Z2233⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),Z7548,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4627,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u65 Z1692 65),(R Z5510 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 (R u80 Z2484 80) 112),Z6717,(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,⟨Z3527,Z7774,Z3527,Z3527⟩⟩,⟨⟨Z943,(R Z5045 u78 78),Z943,Z943⟩,⟨Z1871,(R Z5647 u96 96),Z1871,Z1871⟩,⟨Z2667,Z6884,Z2667,Z2667⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4128 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1207 u20 20),(R (R Z5169 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2086 57),Z6018,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2949 121),Z7217,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4424 u96 96) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1401,(R Z5355 u100 100),Z1401,Z1401⟩,⟨(R u112 Z2269 112),Z6450,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3341,Z7605,Z3341,Z3341⟩⟩,⟨⟨Z657,Z4715,Z657,Z657⟩,⟨Z1738,Z5540,Z1738,Z1738⟩,⟨(R u121 Z2541 121),Z6759,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,Z7819,Z3579,Z3579⟩⟩,⟨⟨Z1054,(R (R Z5071 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1914,(R Z5674 u100 100),Z1914,Z1914⟩,⟨Z2697,Z6910,Z2697,Z2697⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4170 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1274 121),(R Z5222 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6098 u119 119),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),Z7283,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4472 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1474,Z5406,Z1474,Z1474⟩,⟨Z2323,Z6546,Z2323,Z2323⟩,⟨Z3390,Z7676,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z843 65),(R Z4948 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R (R Z5596 u96 96) u100 100),Z1787,Z1787⟩,⟨Z2589,Z6813,Z2589,Z2589⟩,Z3632⟩,⟨⟨Z1088,(R (R Z5094 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1955,(R Z5705 u100 100),Z1955,Z1955⟩,⟨(R (R Z2767 u119 119) u125 125),(R Z6958 u119 119),(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩,Z3806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32986 ok32986)
