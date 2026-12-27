import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s39511 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244351) (lf 7969885257028256448574) (lf 90117)) (node (lf 11476967587) (lf 116560312827956) (lf 11476967587) (lf 11476967587)) (node (lf 56630151012419) (lf 9150593984532266614870) (lf 56630151012419) (lf 56630151012419)) (node (lf 1892455) (lf 8781325800401094754324) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 3408249) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 126458870415456) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 1103500666028621846) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1071985919098699946) (lf 7305676347593705472022) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14026940553) (lf 837769595577647158) (lf 14026940553) (lf 14026940553)) (node (lf 12148170899) (lf 9150548929844295155764) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530389) (lf 1103509466014089296) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007219) (lf 8191264180520473935898) (lf 2007219) (lf 2007219))) (node (node (lf 118757323341960) (lf 100066027552796) (lf 118757323341960) (lf 118757323341960)) (node (lf 106115691405495) (lf 8855392024062220468288) (lf 106115691405495) (lf 106115691405495)) (node (lf 696397) (lf 7969669056758351577100) (lf 696397) (lf 696397)) (node (lf 3260685) (lf 8560226089090658467876) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204359) (lf 3244363) (lf 8560199085085080240196) (lf 1204359)) (node (lf 125906229436579) (lf 125356540198966) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166964805) (lf 1103466580228128776) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143526567) (lf 7305676346494193844244) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552835717) (lf 864776899690758172) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693858444) (lf 8265006130714777223212) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448519) (lf 134705744511008) (lf 14027448519) (lf 14027448519)) (node (lf 13503521126143666995246) (lf 7305793441184017317910) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14161240211) (lf 918839886428602432) (lf 14161240211) (lf 14161240211)) (node (lf 3691405351) (lf 8412580088802280210486) (lf 3691405351) (lf 3691405351)) (node (lf 122610110881991) (lf 7453250292487068925960) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 909823886718533664) (lf 7986798679) (lf 7986798679))) (node (node (lf 711654513434574986) (lf 810733700873879580) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362592305) (lf 9150639008433912496192) (lf 4362592305) (lf 4362592305)) (node (lf 14967038159) (lf 999876089398689804) (lf 14967038159) (lf 14967038159)) (node (lf 3277079) (lf 7231916403891613597738) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 8560262136579375169606) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 131954281152576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852041) (lf 134699569905676) (lf 48933703852041) (lf 48933703852041)) (node (lf 66528037642343) (lf 7674737328758622568468) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 647215) (lf 12886007872) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 7822239241346715402292) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 1103500667102363686) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943823) (lf 8191291199919214952470) (lf 16040943823) (lf 16040943823))) (node (node (lf 14295474325) (lf 954875280517398604) (lf 14295474325) (lf 14295474325)) (node (lf 1107986125593821334) (lf 8265105215404137693238) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426882133) (lf 7969903241739952013320) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905708437736) (lf 1071964470836232224) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10537304204) (lf 8412580074508629049372) (lf 10537304204) (lf 10537304204)) (node (lf 14161584323) (lf 123151745499208) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 7453277316283856453644) (lf 6913040483) (lf 6913040483)) (node (lf 3260709) (lf 8191264189316566958122) (lf 3260709) (lf 3260709)))) (node (node (node (lf 319495) (lf 3539307) (lf 319495) (lf 319495)) (node (lf 90068884532266470469812234) (lf 136353133035596) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1053955576127045770) (lf 1103473178103300116) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136355549880550) (lf 8191048005539336503318) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 7600842271574581133446) (lf 819749699509993516) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132504104607917) (lf 1008905279020531764) (lf 132504104607917) (lf 132504104607917)) (node (lf 8855446076609906966672) (lf 1103492972534120516) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192074449) (lf 8191102050933888303130) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159251) (lf 123154631229530) (lf 12282159251) (lf 12282159251)) (node (lf 105015911211163) (lf 963875879145504832) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272277) (lf 7231790286609372577804) (lf 15101272277) (lf 15101272277)) (node (lf 3187075) (lf 1044957166320730144) (lf 3187075) (lf 3187075))) (node (node (lf 14966579351) (lf 8855446047466539712540) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 9150593979034708475980) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727339076) (lf 7674755338759085572108) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3522861) (lf 7453376415266868084784) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 8560199081786545356862) (lf 155659)) (node (lf 12013854883) (lf 125356405981236) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 1117018059967332442) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029808136231) (lf 765693303332274196) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 3187075) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 128658162139236) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 1103472078994309146) (lf 1695823) (lf 1695823)) (node (lf 15906726061) (lf 7231916392896497319958) (lf 15906726061) (lf 15906726061))) (node (node (lf 1543675923) (lf 954863185621057590) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 1080962874132348980) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070630109332) (lf 1103512765085892696) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1859795) (lf 8560226083593100328986) (lf 1859795) (lf 1859795))) (node (node (lf 32437673631771) (lf 10469720092) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691372703) (lf 8486466149786613104704) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690034775) (lf 6272586616372495335436) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 7453340380972290916390) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3178833) (lf 8191327254005001420868) (lf 1335435)) (node (lf 125906229436549) (lf 123157785346106) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874311) (lf 1103475376321282056) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143297191) (lf 7231916391796985692180) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046280383705464964) (lf 954848892238331932) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 918828888023990316) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 1103489671851704356) (lf 14966972619) (lf 14966972619)) (node (lf 13503516619794991923246) (lf 8560172038198548529174) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46732801122309) (lf 1008911876090232839) (lf 46732801122309) (lf 46732801122309)) (node (lf 7986405415) (lf 1008906378532159542) (lf 7986405415) (lf 7986405415)) (node (lf 122609976631495) (lf 7453277314084833198088) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130791) (lf 882809985133166624) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 7527091322972686172188) (lf 1286173) (lf 1286173)) (node (lf 12953567408) (lf 1080976068271767624) (lf 12953567408) (lf 12953567408)) (node (lf 53332690018385) (lf 6272631652368769122316) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195163) (lf 7969786166841337839658) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 3391845) (lf 7969930299621600002122) (lf 9463472261)) (node (lf 819750800901554310) (lf 737352) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979623499) (lf 1103489670241091596) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454227529) (lf 7969903248337021779988) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1302673) (lf 14228185172) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 8412535051706494795828) (lf 16040452263) (lf 16040452263)) (node (lf 101553901283135817486237712) (lf 1103490771766001706) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8855513644349823500462) (lf 8781695096670051434518) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 99516339626117) (lf 1035940071326973963) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120623157) (lf 1026920777310224438) (lf 8120623157) (lf 8120623157)) (node (lf 53332287332425) (lf 7969930263337716285448) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007277) (lf 999907975236206624) (lf 2007277) (lf 2007277))) (node (node (lf 4228128799) (lf 1008892084880998428) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 1117015860944044104) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 8781442889593360089100) (lf 15504023779) (lf 15504023779)) (node (lf 3227943) (lf 8560262121186212380714) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 128657088397396) (lf 129204227498147) (lf 129204227498147)) (node (lf 42336231399437) (lf 1103500665894404116) (lf 42336231399437) (lf 42336231399437)) (node (lf 58830516477995) (lf 882787994900365334) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288473613) (lf 1116987274916986924) (lf 3288473613) (lf 3288473613)) (node (lf 1080969475564880044) (lf 918833286070501428) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6107603027) (lf 1103509465208782916) (lf 6107603027) (lf 6107603027)) (node (lf 132507057856689) (lf 7305703371390492999706) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14429905047) (lf 136348770959450) (lf 14429905047) (lf 14429905047)) (node (lf 102816283967642) (lf 1116998268757803072) (lf 102816283967642) (lf 102816283967642)) (node (lf 6376087627) (lf 7969660049559096819724) (lf 6376087627) (lf 6376087627)) (node (lf 3318163) (lf 7674593222366639472676) (lf 3318163) (lf 3318163))) (node (node (lf 35736342732817) (lf 11543314476) (lf 35736342732817) (lf 35736342732817)) (node (lf 117111747289221) (lf 9150548947436481200212) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307766132963) (lf 8781559983183671934988) (lf 130307766132963) (lf 130307766132963)) (node (lf 3260721) (lf 7674755358550294872112) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 8781623061066245931070) (lf 548883)) (node (lf 1351717) (lf 136351522422836) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 9150612004428334268512) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608643271) (lf 936830091722489876) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 81000833945388945089052676) (lf 9060286475) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 136354877866086) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 1103509462390210586) (lf 7449747535) (lf 7449747535)) (node (lf 15906676941) (lf 7969786155846221561878) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 1008906381418037302) (lf 10134659219) (lf 10134659219)) (node (lf 3557072917) (lf 8855464075059188760628) (lf 3557072917) (lf 3557072917)) (node (lf 52232775721031) (lf 7453115184498247565320) (lf 52232775721031) (lf 52232775721031)) (node (lf 2040053) (lf 765703198936973344) (lf 2040053) (lf 2040053))) (node (node (lf 50031738740763) (lf 136349911810076) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911309471) (lf 1053947873035239488) (lf 105015911309471) (lf 105015911309471)) (node (lf 12913153249393756520526) (lf 747674506507845644) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3326223) (lf 7969903258232626429990) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3293521) (lf 8781695121958818873412) (lf 1597603)) (node (lf 1026919682161262724) (lf 112163071557696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259986953) (lf 1103492968507588616) (lf 57729259986953) (lf 57729259986953)) (node (lf 8781695141208057757862) (lf 7969786154746709934100) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 253969) (lf 1026906486276390940) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 954857685043019820) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 1103500666968145956) (lf 16040845519) (lf 16040845519)) (node (lf 16175194343) (lf 7969885235038023893014) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537312403) (lf 112159514787912) (lf 10537312403) (lf 10537312403)) (node (lf 100617327796375) (lf 8265060179407863906358) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 7674728314962298044424) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023639) (lf 972881979022753824) (lf 2023639) (lf 2023639))) (node (node (lf 15944730714125) (lf 8264961085922410414108) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581232) (lf 1008922871206674504) (lf 1581232) (lf 1581232)) (node (lf 53332287299617) (lf 7453232280287582666764) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326235) (lf 8560172049193664806954) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10000375941) (lf 3408231) (lf 8191327257303536304202) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 15704342600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918090) (lf 1103500665357533196) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132506789404901) (lf 8781587009179482718228) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1433739) (lf 15436177510) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681342992) (lf 7896071253637961613364) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132505178595533) (lf 1103509463463952426) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856716849) (lf 891797393312579610) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822230220957683957892) (lf 1008922874092453972) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 171531867521078) (lf 8412724203990356328502) (lf 171531867521078) (lf 171531867521078)) (node (lf 12691900407449987498056) (lf 5534689831825006821388) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577716415) (lf 999910174259494944) (lf 16577716415) (lf 16577716415))) (node (node (lf 6375596059) (lf 9150503880653881835548) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 954875277229064268) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 7674728317161321299980) (lf 15772475619) (lf 15772475619)) (node (lf 3162411) (lf 7674701315354766327856) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205138888510980100) (lf 3441009) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633859947400709554314) (lf 136353804124246) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082829) (lf 1103472078725873686) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411962059) (lf 972859988789952534) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957257) (lf 864790093830291508) (lf 5435957257) (lf 5435957257)) (node (lf 1080969475564863632) (lf 7896161325630509187124) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14295916739) (lf 1103509465343000646) (lf 14295916739) (lf 14295916739)) (node (lf 1085498367919587504) (lf 7969876230037792391194) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7896026205551422750854) (lf 1117015862219309152) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35738356244511) (lf 8486421113790339317824) (lf 35738356244511) (lf 35738356244511)) (node (lf 12765570287405265141786) (lf 5682272791614206427148) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211529) (lf 8560081973902582349860) (lf 3211529) (lf 3211529))) (node (node (lf 10625756967207516225564) (lf 123156845821996) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 954875284410613892) (lf 1080980466318393428) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130307766132901) (lf 8781587004781436207116) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522869) (lf 7969930285327948841008) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 8560181070686570725444) (lf 1138821)) (node (lf 10773348927598900822020) (lf 116560447045686) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035945575395639430) (lf 9150639028225121796196) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805324288199) (lf 8560027921910960783380) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112710479126669) (lf 810733704162213916) (lf 112710479126669) (lf 112710479126669)) (node (lf 792728653582860428) (lf 819749696221659180) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 134703730999328) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 7453340372176197894166) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 864793392365174842) (lf 10403111059) (lf 10403111059)) (node (lf 134152566751380) (lf 7822284278442500816950) (lf 134152566751380) (lf 134152566751380)) (node (lf 65427317907527) (lf 909801896485847048) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023543) (lf 1071950177184858144) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897410068490) (lf 7084360458003596869660) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819292335) (lf 8634085138372831739968) (lf 12819292335) (lf 12819292335)) (node (lf 12913148743045081579550) (lf 891789696731185164) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3293461) (lf 8560226090190170095654) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 7969930297422576746566) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 123158187999296) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745221) (lf 1103509461182251016) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 7305793440084505690132) (lf 1908841) (lf 1908841))) (node (node (lf 385035) (lf 12080734260) (lf 385035) (lf 385035)) (node (lf 11879702699) (lf 1116987273641672748) (lf 11879702699) (lf 11879702699)) (node (lf 62127843434573) (lf 1103489671985922086) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194287) (lf 8191264178321450680342) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108525670547) (lf 126452897726536) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 8265096208204882935862) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 7674737322161552801800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 936856480001851424) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321998758028) (lf 7527136358968959959068) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033746499) (lf 1117009263874179144) (lf 5033746499) (lf 5033746499)) (node (lf 15101313232) (lf 8781415867995595816972) (lf 15101313232) (lf 15101313232)) (node (lf 3277089) (lf 8560181056392919564330) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 8781623070961850581072) (lf 13221666949)) (node (lf 58827831877675) (lf 13690945612) (lf 58827831877675) (lf 58827831877675)) (node (lf 927853687049044106) (lf 1103464382010146836) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1117024664621465828) (lf 6051225692985136201750) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1695879) (lf 16107266160) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 918833285130944564) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178579089) (lf 1103500668712976446) (lf 132505178579089) (lf 132505178579089)) (node (lf 1657386792259289136) (lf 6125057707475405668378) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10256777044238822162438) (lf 117657073041494) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 32439015923739) (lf 8855464076158700388406) (lf 32439015923739) (lf 32439015923739)) (node (lf 136904298930391) (lf 6124985642184786214924) (lf 136904298930391) (lf 136904298930391)) (node (lf 16510599358) (lf 1044949469739221024) (lf 16510599358) (lf 16510599358))) (node (node (lf 10671579287) (lf 9150539909450900865052) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 1008918473160212556) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442787) (lf 7453376395475658784780) (lf 15772442787) (lf 15772442787)) (node (lf 3309867) (lf 7453367408067613327408) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79174032212100) (lf 3391859) (lf 79174032212100) (lf 79174032212100)) (node (lf 1417261) (lf 15704342618) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 1103489670912180246) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071986469458690250) (lf 7674584207470803320854) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 9731940489) (lf 98965106933812) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 9150539922645040398388) (lf 3959873587) (lf 3959873587)) (node (lf 963886882651390098) (lf 1103503968053215306) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1666396739890462770) (lf 7969885237237047148570) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14563844233) (lf 1117019159478976523) (lf 14563844233) (lf 14563844233)) (node (lf 11732417495893935570974) (lf 8265096213702441074752) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 745501) (lf 7231799293808627335180) (lf 745501) (lf 745501)) (node (lf 3326217) (lf 8560181053094384680996) (lf 3326217) (lf 3326217))) (node (node (lf 2617548835) (lf 100067638165556) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276964839556) (lf 9150621005030519259220) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9003074085041039229092) (lf 7231799298206673846292) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440955) (lf 7305793463174249873470) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3277119) (lf 7674755366246876266558) (lf 155653)) (node (lf 12013838499) (lf 117659824472116) (lf 12013838499) (lf 12013838499)) (node (lf 56630687883331) (lf 9150611998930776129622) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616135) (lf 6272586620770541846548) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155211) (lf 3449251) (lf 1155211) (lf 1155211)) (node (lf 1351106279510458404) (lf 131956428636256) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1062963875027697804) (lf 1103509462121775126) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175177963) (lf 7453250300183650320406) (lf 16175177963) (lf 16175177963))) (node (node (lf 14027202705) (lf 864791193073483830) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 1008905279020679220) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 1103512764549021776) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023651) (lf 8560199061995336056858) (lf 2023651) (lf 2023651))) (node (node (lf 14496743560) (lf 105563585773596) (lf 14496743560) (lf 14496743560)) (node (lf 106115691405487) (lf 9150539929242110165056) (lf 106115691405487) (lf 106115691405487)) (node (lf 696349) (lf 8559964867118130970636) (lf 696349) (lf 696349)) (node (lf 3293453) (lf 8560262117887677497380) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335431) (lf 3260747) (lf 7969930296323065118788) (lf 1335431)) (node (lf 99517413499013) (lf 128655075131446) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 134699301470216) (lf 57729259987013) (lf 57729259987013)) (node (lf 127008828350631) (lf 7453250299084138692628) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112711552966797) (lf 85771235688476) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 954857684640268332) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 1103473179177041956) (lf 14966989007) (lf 14966989007)) (node (lf 110620845065368920025317422) (lf 7453367393773962166294) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7748434236364146507923) (lf 954868683179196480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309031) (lf 918834384642572342) (lf 4228309031) (lf 4228309031)) (node (lf 122610110881943) (lf 8560054936911655288840) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 972874282441244704) (lf 7986798647) (lf 7986798647))) (node (node (lf 837756402579759242) (lf 8264952078723155656732) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4362592289) (lf 954875276826345544) (lf 4362592289) (lf 4362592289)) (node (lf 14967038111) (lf 1044912086343483404) (lf 14967038111) (lf 14967038111)) (node (lf 3293463) (lf 7305703380186586021930) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630618117) (lf 3342687) (lf 8781623065464292442182) (lf 4630618117)) (node (lf 127005338427555) (lf 136352327729216) (lf 127005338427555) (lf 127005338427555)) (node (lf 57729796874249) (lf 1103472078054785036) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243913) (lf 7969885233938512265236) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81605370723245044590002182) (lf 12885426187) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 7896026217641687826484) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192777) (lf 1103509463195516966) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 8560226081394077073430) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147925125) (lf 963882479772155980) (lf 12147925125) (lf 12147925125)) (node (lf 1107989974220062870) (lf 8486466144289054965814) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287348809) (lf 8191264170624869285896) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905708437720) (lf 909835981346619424) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1302559) (lf 918820090991411228) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 125351037190216) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 7674638245168773726220) (lf 7181475939) (lf 7181475939)) (node (lf 3309861) (lf 8781559999676346351658) (lf 3309861) (lf 3309861)))) (node (node (node (lf 581639) (lf 3162479) (lf 581639) (lf 581639)) (node (lf 90068884532267569981440010) (lf 14227816532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 1103489670777962516) (lf 1679437) (lf 1679437)) (node (lf 136355549880548) (lf 738672804677025814) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1187857) (lf 864785695783780396) (lf 1187857) (lf 1187857)) (node (lf 132503030833297) (lf 1080962874132201524) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080987069898670224) (lf 1103496271069052996) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192074417) (lf 6494019610548032061466) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14429642899) (lf 125353654517850) (lf 14429642899) (lf 14429642899)) (node (lf 104466155454634) (lf 105559156654144) (lf 104466155454634) (lf 104466155454634)) (node (lf 16711885013) (lf 7305577262904345001996) (lf 16711885013) (lf 16711885013)) (node (lf 3195139) (lf 1071984262045827104) (lf 3195139) (lf 3195139))) (node (node (lf 14966841503) (lf 9150593952646429409308) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 9150611993433217990732) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727339044) (lf 7969903243938975268876) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3178801) (lf 7674737344151785357360) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286731) (lf 3457347) (lf 8781560010671462629438) (lf 286731)) (node (lf 15235080355) (lf 126455917625396) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 1117019159478976602) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798918) (lf 882786895388737556) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 131956697071716) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 1103475377529241626) (lf 5436465227) (lf 5436465227)) (node (lf 16175177957) (lf 7305703369191469744150) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812111379) (lf 954863185889493046) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 1116991671688183860) (lf 12550824083) (lf 12550824083)) (node (lf 1098995421161226388) (lf 1103509466953613406) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1859763) (lf 747687700647411744) (lf 1859763) (lf 1859763))) (node (node (lf 32437539397651) (lf 123155772080156) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953575607) (lf 9150548936441364922432) (lf 12953575607) (lf 12953575607)) (node (lf 53332690034767) (lf 7453178237092054122508) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244303) (lf 7453367402570055188518) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3211601) (lf 8560262135479863541828) (lf 1597579)) (node (lf 810742502000967812) (lf 128655343566906) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453641) (lf 1103486371437723656) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805189808295) (lf 7305703368091958116372) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046286980976582794) (lf 963856091493089308) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449485359) (lf 8412634126500250615852) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 1103490771363348516) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090855) (lf 8781532967083465801750) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10182836931262867980292) (lf 1053947875249963072) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638307581975) (lf 1116992771199664182) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211661586583) (lf 7674638242969750470664) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 891817184522125344) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888236565) (lf 7822239228152575868956) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953567408) (lf 1117004865827602504) (lf 12953567408) (lf 12953567408)) (node (lf 53332690018337) (lf 7453223273088327909388) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244315) (lf 8560081977201117233194) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 3424613) (lf 8191291228506517274698) (lf 10000343173)) (node (lf 1035923583015338118) (lf 15033172040) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979639883) (lf 1103490769752735756) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500738633) (lf 8191264177221939052564) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433745) (lf 1138778) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 864790089333997620) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298487312) (lf 1103492970789290026) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1974385) (lf 747682203089240090) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670533) (lf 1035940073810214988) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120705079) (lf 1053942375477100598) (lf 8120705079) (lf 8120705079)) (node (lf 66526963769429) (lf 8560226073697495678984) (lf 66526963769429) (lf 66526963769429)) (node (lf 1999084) (lf 1071965570347876384) (lf 1999084) (lf 1999084))) (node (node (lf 6375612447) (lf 1116978477548503068) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 1117018059967332424) (lf 14161633475) (lf 14161633475)) (node (lf 15772459235) (lf 7453340366678639755276) (lf 15772459235) (lf 15772459235)) (node (lf 3260711) (lf 8781623050071129653290) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3309935) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 131955623329876) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 1103509461987557396) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545429098538) (lf 891795194289324054) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5435957261) (lf 819754097288069172) (lf 5435957261) (lf 5435957261)) (node (lf 1080961229026328720) (lf 8265060178308352278580) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5704933443) (lf 1103512763743715396) (lf 5704933443) (lf 5704933443)) (node (lf 132507057660081) (lf 7453277323980437848090) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 100615985488019) (lf 1035951066443415563) (lf 100615985488019) (lf 100615985488019)) (node (lf 855786745484361882) (lf 7822338327135587500096) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6376087579) (lf 8191020978444014092300) (lf 6376087579) (lf 6376087579)) (node (lf 3350935) (lf 7453250307880231714852) (lf 3350935) (lf 3350935))) (node (node (lf 53328528777233) (lf 112161729380396) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840311429) (lf 1008922871206723668) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307497681061) (lf 7969930265536739541004) (lf 130307497681061) (lf 130307497681061)) (node (lf 3309873) (lf 7969903263730184568880) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548899) (lf 3211591) (lf 8560289153779092930622) (lf 548899)) (node (lf 55528894341157) (lf 105565330604086) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023109831) (lf 9150639026026098540640) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608643239) (lf 1044916484389994516) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81000834017446539126980612) (lf 10470088732) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 136355146301546) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302214727) (lf 134701180551200) (lf 5302214727) (lf 5302214727)) (node (lf 15906676909) (lf 8560081966206000955414) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 1035927976698888203) (lf 10403094675) (lf 10403094675)) (node (lf 1387137825643986964) (lf 9150639001836842729524) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775720983) (lf 7453151213295266594824) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007269) (lf 909818389160312864) (lf 2007269) (lf 2007269))) (node (node (lf 85231410240267290920763402) (lf 7527046286976412385308) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325111) (lf 1116998268757950528) (lf 12819325111) (lf 12819325111)) (node (lf 105784551419033653416149022) (lf 765688905285763084) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178773) (lf 8191264187117543702566) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 7674755370644922777670) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 116561118134336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 1103496267042521096) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076843046387410583718) (lf 8560081965106489327636) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 385041) (lf 1035913683047514123) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 8265096202707324796972) (lf 4228243495) (lf 4228243495)) (node (lf 8781650092566125297862) (lf 1103503965503078436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192058063) (lf 8781541974282720559126) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12147925139) (lf 116557561364552) (lf 12147925139) (lf 12147925139)) (node (lf 105015642742935) (lf 9150503894947532996662) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 7969876220142187741192) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023607) (lf 1071961172301299744) (lf 2023607) (lf 2023607))) (node (node (lf 18143888187405) (lf 8412535038512355262492) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 1026937269984591944) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 6494019602851450667020) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178785) (lf 7453376411968333201450) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074117765) (lf 3424615) (lf 8781623067663315697738) (lf 11074117765)) (node (lf 1400875) (lf 16107044936) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 1103503963892465676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835916005) (lf 8781623037976501747732) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695883) (lf 15704612970) (lf 1695883) (lf 1695883)) (node (lf 11216124826914795126800) (lf 864790090541957172) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353743) (lf 1103512761998884906) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 909811792090497050) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 1035944469373550603) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 8634085132875273601078) (lf 1531963) (lf 1531963)) (node (lf 123709622509781) (lf 5682263784414951669772) (lf 123709622509781) (lf 123709622509781)) (node (lf 16040845503) (lf 1071967769371164704) (lf 16040845503) (lf 16040845503))) (node (node (lf 4228112407) (lf 954848888949997596) (lf 4228112407) (lf 4228112407)) (node (lf 55530236715075) (lf 8265096220299510841420) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007363) (lf 7969876222341210996748) (lf 15504007363) (lf 15504007363)) (node (lf 3195179) (lf 7969849220534656024624) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205138888510980100) (lf 3457393) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633913991695816810634) (lf 15033172058) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 112713566560397) (lf 1103473178237517846) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411962027) (lf 1071939182068498454) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288604689) (lf 954862086109429812) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 954862083089530932) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1103512763877933126) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367919390896) (lf 8560172040397571784730) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10134659209) (lf 1035953265466703883) (lf 10134659209) (lf 10134659209)) (node (lf 34638576148511) (lf 9150503900445091135552) (lf 34638576148511) (lf 34638576148511)) (node (lf 794715) (lf 675616912067182604) (lf 794715) (lf 794715)) (node (lf 3227913) (lf 7453340379872779288612) (lf 3227913) (lf 3227913))) (node (node (lf 10625756967207516225552) (lf 125355869110316) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1026932878448541828) (lf 1117009263874228308) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108474179749) (lf 8781623033578455236620) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178809) (lf 8781587024572645507120) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 8781541999571487998020) (lf 1204357)) (node (lf 10773348927599370608644) (lf 117659958689846) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1035945575865442438) (lf 1103458883646619656) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805324288167) (lf 7453232284685629177876) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552868493) (lf 819740903148535836) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693907620) (lf 8264961094718503436332) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731143) (lf 134704133701664) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929895) (lf 7674701301061115166742) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013723795) (lf 102263910252602) (lf 12013723795) (lf 12013723795)) (node (lf 1098977826827436180) (lf 7896071254737473241142) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232641372183) (lf 7453223270889304653832) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 855780690384781344) (lf 8121147495) (lf 8121147495))) (node (node (lf 102815008792731) (lf 810733699665920028) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292319) (lf 8855446067257749012544) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 909804095509102604) (lf 15101321431) (lf 15101321431)) (node (lf 3162391) (lf 8560262118987189125158) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 8191291226307494019142) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 125357211287616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 1103512759717183496) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454243941) (lf 7453367392674450538516) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 385031) (lf 12214919222) (lf 385031) (lf 385031)) (node (lf 11879702695) (lf 9150593961442522431532) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412361) (lf 1103490771497566246) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943847) (lf 8560199059796312801302) (lf 16040943847) (lf 16040943847))) (node (node (lf 117110136283283) (lf 126450682888203) (lf 117110136283283) (lf 117110136283283)) (node (lf 855784546461073558) (lf 8412670160794827784246) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777753) (lf 7969885227341442498568) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 972885277557686304) (lf 2039929) (lf 2039929))) (node (node (lf 10537353364) (lf 7822284264148849655836) (lf 10537353364) (lf 10537353364)) (node (lf 97322144410151951708749891) (lf 1008923970718318664) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123709958062288) (lf 7010555458514021908492) (lf 123709958062288) (lf 123709958062288)) (node (lf 3293473) (lf 8781541985277836836906) (lf 3293473) (lf 3293473)))) (node (node (node (lf 13221798021) (lf 3359083) (lf 8560289163674697580624) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 123158993305676) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634004080183119200394) (lf 1103466581033435156) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117024664621465828) (lf 6125012669280108625942) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1433759) (lf 16644104312) (lf 1433759) (lf 1433759)) (node (lf 132503030849709) (lf 954862082686779444) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353681) (lf 1103509464806129726) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107241) (lf 7453223280784909303834) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10256777044239291965446) (lf 1008923970718318603) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1414164371814629418) (lf 954865381221662778) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101272279) (lf 6272559594774731063308) (lf 15101272279) (lf 15101272279)) (node (lf 15973728446) (lf 1071971067906097184) (lf 15973728446) (lf 15973728446))) (node (node (lf 12819095707) (lf 1008892084881145884) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 1080976068271882316) (lf 55531042054213) (lf 55531042054213)) (node (lf 8634112179769926238370) (lf 7674737324360576057356) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375405) (lf 7674728336952530599984) (lf 3375405) (lf 3375405)))) (node (node (node (lf 106507) (lf 3424627) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 16107044954) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 1103490770423824406) (lf 130305886822541) (lf 130305886822541)) (node (lf 1071986469458690218) (lf 8560027923010472411158) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 11879456909) (lf 98965375369268) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 963869282344288308) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 1103509465611436106) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023669) (lf 8781541976481743814682) (lf 2023669) (lf 2023669))) (node (node (lf 10067542152) (lf 1117021359777448042) (lf 10067542152) (lf 10067542152)) (node (lf 11732417495893935505438) (lf 8412670166292385923136) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 794709) (lf 7305586270103599759372) (lf 794709) (lf 794709)) (node (lf 3178765) (lf 7674755351953225105444) (lf 3178765) (lf 3178765))) (node (node (lf 2885984291) (lf 105565196386356) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 9150639019429028773972) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 7305586274501646270484) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473723) (lf 7453367415764194721854) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286725) (lf 3309887) (lf 7969903271426765963326) (lf 286725)) (node (lf 15235063971) (lf 12080332852) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 9150639020528540401750) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616103) (lf 7453178241490100633620) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1269899) (lf 3473785) (lf 1269899) (lf 1269899)) (node (lf 1351104630041640972) (lf 136354475212896) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1062962225558880396) (lf 1103512760656707606) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726117) (lf 8781415873493153955862) (lf 15906726117) (lf 15906726117))) (node (node (lf 936845489248239752) (lf 100064618414134) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282388643) (lf 1026919677798596660) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 1103503968992739416) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023635) (lf 8781559990880253329434) (lf 2023635) (lf 2023635))) (node (node (lf 14496727176) (lf 10469572636) (lf 14496727176) (lf 14496727176)) (node (lf 106115691405471) (lf 963875879414054976) (lf 106115691405471) (lf 106115691405471)) (node (lf 630813) (lf 8781325796003048243212) (lf 630813) (lf 630813)) (node (lf 3326221) (lf 7453250308979743342630) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597575) (lf 3293515) (lf 8560226106682844512324) (lf 1597575)) (node (lf 125906229502117) (lf 131953610063926) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 1103472077786349576) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941383) (lf 8781415872393642328084) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 6346382602072256233604) (lf 918820095219302428) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 7822338316140471222316) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 1103475378200330276) (lf 16040730831) (lf 16040730831)) (node (lf 13503521126143666798638) (lf 7674728322658879438870) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1220629) (lf 105562176700480) (lf 1220629) (lf 1220629)) (node (lf 4228309015) (lf 954863182198407222) (lf 4228309015) (lf 4228309015)) (node (lf 135804250415303) (lf 7231916385199915925512) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 1044931877552914464) (lf 7986667575) (lf 7986667575))) (node (node (lf 837755303000948874) (lf 7084369465202851627036) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 35738356162593) (lf 112156226453576) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008928926440472734) (lf 1071933684510359564) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326231) (lf 7453277332776530870314) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 8781650087062056714310) (lf 2483200005)) (node (lf 127005875298467) (lf 13690830920) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745161) (lf 1103473177566429196) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755017) (lf 8781541973183208931348) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187979) (lf 12886040640) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 819754094268170292) (lf 16040452267) (lf 16040452267)) (node (lf 62127843385361) (lf 1103512761730449446) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040911055) (lf 8781587010278994346006) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408773) (lf 112159514902604) (lf 14295408773) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 9150548930943806783542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 8560199052099731406856) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933528) (lf 936857579513495584) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2214846491) (lf 954848888547246108) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 136347495645256) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 7969786150348663422988) (lf 7181492323) (lf 7181492323)) (node (lf 3162407) (lf 8560226092389193351210) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122439) (lf 3244399) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 123159530176596) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921925) (lf 1103490770289606676) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 747680004065984534) (lf 1925227) (lf 1925227))) (node (node (lf 1140957193) (lf 963864887586111532) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607889) (lf 1116991671688036404) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728595) (lf 1103500669115629636) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 7305676349792728727578) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12282224791) (lf 126450683035659) (lf 12282224791) (lf 12282224791)) (node (lf 104466155454618) (lf 1008911876090298432) (lf 104466155454618) (lf 104466155454618)) (node (lf 16711950553) (lf 7453151215494289850380) (lf 16711950553) (lf 16711950553)) (node (lf 3219847) (lf 7305658340891777351716) (lf 3219847) (lf 3219847))) (node (node (lf 999903581552459926) (lf 98967589650476) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377182403) (lf 9150621000632472748108) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 8191264172823892541452) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211569) (lf 7969885249331675054128) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548875) (lf 3178821) (lf 8781587032269226901566) (lf 548875)) (node (lf 12013887651) (lf 128654940913716) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 1117021358502264922) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798886) (lf 891794094777696276) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 42334217805837) (lf 3416479) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577771) (lf 136354743648356) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465223) (lf 1103489671180615706) (lf 5436465223) (lf 5436465223)) (node (lf 16175177933) (lf 7453277321781414592534) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812127763) (lf 100064618561590) (lf 1812127763) (lf 1812127763)) (node (lf 6863008549520194945170) (lf 8412724202890844700724) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098997070629994644) (lf 1103512766159634536) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1728691) (lf 909817289648668704) (lf 1728691) (lf 1728691))) (node (node (lf 50031738724379) (lf 125354795368476) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575599) (lf 1008911876090445888) (lf 12953575599) (lf 12953575599)) (node (lf 53332690001999) (lf 7674539165976971395084) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260687) (lf 7453376409769309945894) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3244369) (lf 8781623064364780814404) (lf 1335443)) (node (lf 1026919682631049378) (lf 136351925076026) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57730333745223) (lf 1103489669972656136) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266394310) (lf 7453277320681902964756) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7527046286980775231620) (lf 85771235835932) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 8633995055385167888428) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 1103492970386636836) (lf 14966972615) (lf 14966972615)) (node (lf 16175194347) (lf 7453376400973216923670) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182981046450943836164) (lf 1116998269764829248) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642841255) (lf 7822338321638029361206) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068487) (lf 7453340364479616499720) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130743) (lf 909831583300042784) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236557) (lf 7896026204447548293148) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581246) (lf 963886874261880904) (lf 1581246) (lf 1581246)) (node (lf 53332689952801) (lf 8560027917512914272268) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277083) (lf 7453340383171314171946) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074084997) (lf 3457381) (lf 8560226109981379395658) (lf 11074084997)) (node (lf 1035927981061849222) (lf 15301640264) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 1103492968776024076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642313) (lf 8781559987581718446100) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1695889) (lf 15033491552) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 7527136372163099492404) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 1103496269324222506) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856913489) (lf 765696601867157530) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136348821) (lf 1117004867103031372) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705077) (lf 1080963973643976758) (lf 8120705077) (lf 8120705077)) (node (lf 66526426865737) (lf 8560262102494514708488) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577847519) (lf 936859778536783904) (lf 16577847519) (lf 16577847519))) (node (node (lf 2080595991) (lf 918820091930968092) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 1080990361923141704) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 7305793435686459179020) (lf 15369789635) (lf 15369789635)) (node (lf 3309863) (lf 7305766433879904206896) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (node (lf 129205167022243) (lf 136353669906516) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724082885) (lf 1103466581167652886) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630361895557480490) (lf 909809593067241494) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731785) (lf 837768496066019380) (lf 2214731785) (lf 2214731785)) (node (lf 8855301943827497320592) (lf 8486421107193269551156) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107619411) (lf 1103496271203270726) (lf 6107619411) (lf 6107619411)) (node (lf 132506789224625) (lf 7453340374375221149722) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118209782145171) (lf 1035951068926492768) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 918839883140268096) (lf 1564735) (lf 1564735)) (node (lf 6107521051) (lf 8559955859918876213260) (lf 6107521051) (lf 6107521051)) (node (lf 3482023) (lf 8560054952304818077732) (lf 3482023) (lf 3482023))) (node (node (lf 10625612834976808796176) (lf 116559775957036) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377182341) (lf 1026937269984641108) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 8191291194421656813580) (lf 125909316706469) (lf 125909316706469)) (node (lf 3326257) (lf 8191264192615101841456) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 7674737355146901635140) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 12214403126) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 963883583311200390) (lf 9150666047623862812768) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407277777095) (lf 1071938082556870676) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000834017453136196747268) (lf 10470121500) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304007577741) (lf 136355548954736) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989323) (lf 134701583253536) (lf 6375989323) (lf 6375989323)) (node (lf 15906480301) (lf 8781442895090918227990) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 1116992772206690358) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 864791188845625398) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 7453160220494521352200) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007253) (lf 792726996127137824) (lf 2007253) (lf 2007253))) (node (node (lf 85232590831888008332066826) (lf 774704903854850076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325103) (lf 8412724209487914467392) (lf 12819325103) (lf 12819325103)) (node (lf 12913153249393756454942) (lf 792710503452639244) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195157) (lf 8560199068592405823526) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3391829) (lf 7969903275824812474438) (lf 1089541)) (node (lf 1026919682631049348) (lf 117660629778496) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729796874309) (lf 1103500665089097736) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 8781442893991406600212) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 647185) (lf 1116978478823964700) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 9150539918246993887276) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 1103509463061299236) (lf 1712209) (lf 1712209)) (node (lf 132507192058031) (lf 7674755344256643710998) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14295408787) (lf 9328869448) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322663) (lf 7896161326730020814902) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 8560172030501967134728) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 891820483057057824) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214830093) (lf 9150404801462079504412) (lf 2214830093) (lf 2214830093)) (node (lf 4765294659) (lf 1053958868151468104) (lf 4765294659) (lf 4765294659)) (node (lf 123709958062288) (lf 7453250294686092181516) (lf 123709958062288) (lf 123709958062288)) (node (lf 3211553) (lf 7674737340853250474026) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221601413) (lf 3457383) (lf 8191327260602071187536) (lf 13221601413)) (node (lf 32438747504683) (lf 16643981384) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813212455107) (lf 1103509461450686476) (lf 113813212455107) (lf 113813212455107)) (node (lf 136905372803303) (lf 8560289130689348747284) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1302663) (lf 16107044871) (lf 1302663) (lf 1302663)) (node (lf 91882494649641645491191824) (lf 8265006135112823734324) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132506252353741) (lf 1103509463866605616) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792662138960) (lf 936833390257373210) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10256632915856606773254) (lf 1080980468130512980) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576115755) (lf 8855446061760190873654) (lf 34638576115755) (lf 34638576115755)) (node (lf 136903762043093) (lf 666609712812425228) (lf 136903762043093) (lf 136903762043093)) (node (lf 16510730462) (lf 972891874627551264) (lf 16510730462) (lf 16510730462))) (node (node (lf 6375596055) (lf 8265096193911231774748) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021443) (lf 8855392030659290234956) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007331) (lf 8560172032700990390284) (lf 15504007331) (lf 15504007331)) (node (lf 3244331) (lf 8781505959779352690736) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1188989884648439812) (lf 3482023) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8633913990596238000266) (lf 15301640282) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323589) (lf 1103475377260806166) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407411765419) (lf 7305649325995941199894) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436088337) (lf 963869285364187188) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 8265096207105371308084) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 1103496271471706186) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367650955440) (lf 7453376403172240179226) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14563860629) (lf 1053968763756265483) (lf 14563860629) (lf 14563860629)) (node (lf 96111964126363120197550110) (lf 7896161332227578953792) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 745557) (lf 6051207673089068548108) (lf 745557) (lf 745557)) (node (lf 3260681) (lf 7453367401470543560740) (lf 3260681) (lf 3260681))) (node (node (lf 10625756967207516209168) (lf 128654404042796) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1026937276495052932) (lf 9150593983432754987092) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307497435301) (lf 8560289126291302236172) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227961) (lf 8781623053369664536624) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 7674755369545411149892) (lf 1335429)) (node (lf 99517413499043) (lf 12214550582) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489704943750) (lf 1103463281693196296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608413863) (lf 8781397857995132813332) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95118293049477) (lf 819740903416971292) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907596) (lf 864785691287486508) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449862223) (lf 134704670638112) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929871) (lf 7969849206241004863510) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161207443) (lf 1053944576715079738) (lf 14161207443) (lf 14161207443)) (node (lf 134152566636692) (lf 864791190053584950) (lf 134152566636692) (lf 134152566636692)) (node (lf 103367511432038939215151126) (lf 8560027915313891016712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 882802288551657504) (lf 8121147479) (lf 8121147479))) (node (node (lf 102814874558611) (lf 7527082315773431414812) (lf 102814874558611) (lf 102814874558611)) (node (lf 7084410014100092207262) (lf 9150593972437638709312) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321423) (lf 936825693675978764) (lf 15101321423) (lf 15101321423)) (node (lf 3211543) (lf 8781695105466144456742) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630585349) (lf 3162463) (lf 8560226107782356140102) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 126456722931776) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 1103463281961631756) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 8781532965983954173972) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385055) (lf 12214951990) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 819754093060210740) (lf 12819243183) (lf 12819243183)) (node (lf 62127843434569) (lf 1103492970520854566) (lf 62127843434569) (lf 62127843434569)) (node (lf 131407411994831) (lf 8781559988681230073878) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10537312389) (lf 131948912115719) (lf 10537312389) (lf 10537312389)) (node (lf 1107989974220161190) (lf 9150539923744552026166) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287348821) (lf 8560181037701221892104) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121032793) (lf 999906875724562464) (lf 8121032793) (lf 8121032793))) (node (node (lf 10537353356) (lf 864776896402423836) (lf 10537353356) (lf 10537353356)) (node (lf 13356277955) (lf 1035945568885194824) (lf 13356277955) (lf 13356277955)) (node (lf 15101264080) (lf 7231916387398939181068) (lf 15101264080) (lf 15101264080)) (node (lf 3195173) (lf 7674755355251759988778) (lf 3195173) (lf 3195173)))) (node (node (node (lf 73735) (lf 3391851) (lf 8781650092559614853200) (lf 73735)) (node (lf 90068884478223274941366282) (lf 125358016593996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053955576194228362) (lf 134700106776596) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 131957033582820) (lf 6272586621870053474326) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1695903) (lf 16644137080) (lf 1695903) (lf 1695903)) (node (lf 132504104607919) (lf 963869282075738164) (lf 132504104607919) (lf 132504104607919)) (node (lf 1008921229322190992) (lf 1103512763341062206) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507192107217) (lf 6272640667264605274138) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84023517546408279781031942) (lf 1035945568885194763) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911276715) (lf 918839882200711232) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885015) (lf 6493920523659648335884) (lf 16711885015) (lf 16711885015)) (node (lf 135255903944894) (lf 1044953867785797664) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 14966579355) (lf 1026906483659063324) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 1117004865827717196) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 7969885229540465754124) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 7969876242132420296752) (lf 3391789) (lf 3391789)))) (node (node (node (lf 221195) (lf 3473779) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 16643981402) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062963875027697860) (lf 1103492969447112726) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1071986469458493610) (lf 7453232285785140805654) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14026940557) (lf 1035926877187244043) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 8265105214304626065460) (lf 12550840499) (lf 12550840499)) (node (lf 5704818709) (lf 1103500669920936016) (lf 5704818709) (lf 5704818709)) (node (lf 2007267) (lf 7674755346455666966554) (lf 2007267) (lf 2007267))) (node (node (lf 118757323341960) (lf 94568469331996) (lf 118757323341960) (lf 118757323341960)) (node (lf 11732417495893667069982) (lf 8486457142587358347328) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 794701) (lf 7453160222693544607756) (lf 794701) (lf 794701)) (node (lf 3195149) (lf 8191264186018032074788) (lf 3195149) (lf 3195149))) (node (node (lf 2886000675) (lf 12080185396) (lf 2886000675) (lf 2886000675)) (node (lf 56630151028807) (lf 9150666041026793046100) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074083391570215076) (lf 7453160227091591118868) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162431) (lf 7453376422963449479230) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 8191264200311683235902) (lf 548869)) (node (lf 11476983971) (lf 123157382692916) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 1117015860944044122) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 7969687075554907602964) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1400971) (lf 3506553) (lf 1400971) (lf 1400971)) (node (lf 1351106279510409228) (lf 126459138850916) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1062963875027648652) (lf 134700509429786) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 15906726093) (lf 7010555464011580047382) (lf 15906726093) (lf 15906726093))) (node (node (lf 1204243) (lf 100064886849590) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 1053941275965472820) (lf 12282388627) (lf 12282388627)) (node (lf 1098997070630109380) (lf 1103509466550960216) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023603) (lf 7969930273233320935450) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 116558702215196) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 8265105220901695832128) (lf 12953575611) (lf 12953575611)) (node (lf 1826911) (lf 6125012663782550487052) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 7453277330577507614758) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3342667) (lf 8781587035567761784900) (lf 1204363)) (node (lf 125905692565637) (lf 136351656640566) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852103) (lf 1103473177297993736) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726941351) (lf 7010555462912068419604) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7526974222789667537028) (lf 954848891969896476) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719399) (lf 7896125292435443646508) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 1103486373316771876) (lf 13893198023) (lf 13893198023)) (node (lf 13503521126143398363182) (lf 7969876227838769135638) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 46732801187861) (lf 105562445135936) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691307031) (lf 100061598515254) (lf 3691307031) (lf 3691307031)) (node (lf 119311441649815) (lf 7305703361494888349704) (lf 119311441649815) (lf 119311441649815)) (node (lf 2040055) (lf 1071953475719790624) (lf 2040055) (lf 2040055))) (node (node (lf 837756402512576650) (lf 819740898920677404) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362477601) (lf 1008918473160097864) (lf 4362477601) (lf 4362477601)) (node (lf 1843297) (lf 6125057699778824273932) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 7674638261661448142890) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630683653) (lf 3375461) (lf 8781695123058330501190) (lf 4630683653)) (node (lf 127005875364007) (lf 14227767368) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 1103475376589717516) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 7674755343157132083220) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187975) (lf 1138760) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 8264961099116549947444) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 1103489672254357546) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911023) (lf 8781623039076013375510) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295670933) (lf 1008918476045942860) (lf 14295670933) (lf 14295670933)) (node (lf 4362526773) (lf 1008906378532306998) (lf 4362526773) (lf 4362526773)) (node (lf 66526426882121) (lf 8781559980984648679432) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905574121688) (lf 972886377069330464) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 2214846487) (lf 85767947354140) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 1053965465221333064) (lf 14161600707) (lf 14161600707)) (node (lf 6913024067) (lf 8560081960708442816524) (lf 6913024067) (lf 6913024067)) (node (lf 3211559) (lf 8781587021274110623786) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3260783) (lf 1237127) (lf 1237127)) (node (lf 129204361732267) (lf 125358553464916) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921869) (lf 1103496267847827476) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076604459) (lf 792716001010778134) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731789) (lf 1035922479140667403) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 7822338320538517733428) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839167571) (lf 1103503967650562116) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856721) (lf 7453250302382673575962) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429708439) (lf 136348502523994) (lf 14429708439) (lf 14429708439)) (node (lf 104466155389082) (lf 1080969471201968192) (lf 104466155389082) (lf 104466155389082)) (node (lf 1117015867454570708) (lf 7674512144379207122956) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3252619) (lf 7453232293481722200100) (lf 3252619) (lf 3252619))) (node (node (lf 53328528793629) (lf 105564659515436) (lf 53328528793629) (lf 53328528793629)) (node (lf 125908377247941) (lf 8265105231896812109908) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603338648727093284) (lf 8560199054298754662412) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3244337) (lf 8781541988576371720240) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 8560262132181328658494) (lf 286739)) (node (lf 15235113123) (lf 131953475846196) (lf 15235113123) (lf 15235113123)) (node (lf 127007486173379) (lf 1117024657037197402) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214755541699262988326) (lf 909808493555613716) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 131956831289446) (lf 130303739125925) (lf 130303739125925)) (node (lf 6376005711) (lf 1103492969715548186) (lf 6376005711) (lf 6376005711)) (node (lf 16175177901) (lf 7674638250666331865110) (lf 16175177901) (lf 16175177901))) (node (node (lf 5570256915) (lf 100064886997046) (lf 5570256915) (lf 5570256915)) (node (lf 1482805) (lf 9150593965840568942644) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 5460866824533992112136) (lf 1761367) (lf 1761367)) (node (lf 1108019663920054450) (lf 1044925280483049504) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 32437673615379) (lf 128653330300956) (lf 32437673615379) (lf 32437673615379)) (node (lf 12953575583) (lf 1026926274868363328) (lf 12953575583) (lf 12953575583)) (node (lf 53332690001951) (lf 7969687071156861091852) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293455) (lf 7674755353052736733222) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3260753) (lf 8560289157077627813956) (lf 1597587)) (node (lf 1026915284114751620) (lf 12885491776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 1103490769484300296) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266394278) (lf 7674638249566820237332) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 139275) (lf 1008892087766876188) (lf 139275) (lf 139275)) (node (lf 4228243499) (lf 9150503889449974857772) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 1103496268921569316) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090831) (lf 7674737329858134196246) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10182981059645083369476) (lf 112155286896647) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015642841239) (lf 918834385582129206) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976533143) (lf 7305793433487435923464) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023655) (lf 936853181466918944) (lf 2023655) (lf 2023655))) (node (node (lf 2214830107) (lf 819740900128636956) (lf 2214830107) (lf 2214830107)) (node (lf 12953567408) (lf 116554273030216) (lf 12953567408) (lf 12953567408)) (node (lf 6510223393) (lf 6272640659568023879692) (lf 6510223393) (lf 6510223393)) (node (lf 3293467) (lf 7453367404769078444074) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221568645) (lf 3539301) (lf 8781587038866296668234) (lf 13221568645)) (node (lf 1035927981531652230) (lf 15435874376) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 1103496267310956556) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282160193960349040712) (lf 8560226080294565445652) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1302667) (lf 15301959780) (lf 1302667) (lf 1302667)) (node (lf 62126769446957) (lf 7822284277342989189172) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573325) (lf 1103500667370799146) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913457) (lf 882790193923620890) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136283269) (lf 116557561413716) (lf 117110136283269) (lf 117110136283269)) (node (lf 171528109342772) (lf 1116992771199811638) (lf 171528109342772) (lf 171528109342772)) (node (lf 66526963769417) (lf 8781695088973470040072) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577847487) (lf 972888576092618784) (lf 16577847487) (lf 16577847487))) (node (node (lf 4228112411) (lf 8855355975473992138780) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 1117024657037197384) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 7453367388276404027404) (lf 15369789603) (lf 15369789603)) (node (lf 3326247) (lf 7453340386469849055280) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188959098322862084) (lf 3408241) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 6862972516324592599178) (lf 123159664394326) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323595) (lf 134700240994326) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407546245347) (lf 936831191234117654) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 3288473609) (lf 864790093561856052) (lf 3288473609) (lf 3288473609)) (node (lf 1080969475564880016) (lf 9150503893848021368884) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14430150867) (lf 1103500669249847366) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919587536) (lf 7453367395972985421850) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118209782210711) (lf 1117015861950873696) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356244535) (lf 8265060184905422045248) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909840411) (lf 8781316788803793485836) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 7453277329477995986980) (lf 3178761) (lf 3178761))) (node (node (lf 10625756950164884652048) (lf 11543461932) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1026937276964839618) (lf 1053958868151517268) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 130307766132933) (lf 8560226075896518934540) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375413) (lf 8781560002974881234992) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 7969885260326791331908) (lf 1106053)) (node (lf 10773348923200854310916) (lf 112162400469046) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035941177349128326) (lf 9150621013826612281444) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777063) (lf 7453223277486374420500) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95118293082253) (lf 810733703893778460) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 810742496966901804) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 134703328296992) (lf 7449731147) (lf 7449731147)) (node (lf 8855504637150434525356) (lf 7231979443291280621590) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161191059) (lf 1116992772475125814) (lf 14161191059) (lf 14161191059)) (node (lf 134152566751396) (lf 7527136373262611120182) (lf 134152566751396) (lf 134152566751396)) (node (lf 52232641470535) (lf 7453178234893030866952) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007221) (lf 909820588183601184) (lf 2007221) (lf 2007221))) (node (node (lf 85232590957989897477251082) (lf 6715425576528734748700) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819325087) (lf 8486511185782886891584) (lf 12819325087) (lf 12819325087)) (node (lf 12913153249393488019486) (lf 882782497342226444) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227925) (lf 8781559997477323096102) (lf 3227925) (lf 3227925)))) (node (node (node (lf 872488965) (lf 3490135) (lf 8560199086184591867974) (lf 872488965)) (node (lf 1368103) (lf 12885639232) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 1103503963624030216) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870067985174806694) (lf 7453340371076686266388) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253963) (lf 11543863340) (lf 253963) (lf 253963)) (node (lf 7449600047) (lf 9150548925446248644652) (lf 7449600047) (lf 7449600047)) (node (lf 53331750412365) (lf 1103512761596231716) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194319) (lf 7969903249436533407766) (lf 16175194319) (lf 16175194319))) (node (node (lf 99516339626131) (lf 123154631229512) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505322647) (lf 954863182601158710) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 7453376393276635529224) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 909834881834975264) (lf 16577781943) (lf 16577781943))) (node (node (lf 86322065875085) (lf 864776895194464284) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 1080980466318344264) (lf 5033730115) (lf 5033730115)) (node (lf 15101313240) (lf 8560054939110678544396) (lf 15101313240) (lf 15101313240)) (node (lf 3244321) (lf 7969885246033140170794) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074183301) (lf 3228009) (lf 8560262142076933308496) (lf 11074183301)) (node (lf 58826892337187) (lf 116561923440716) (lf 58826892337187) (lf 58826892337187)) (node (lf 129206375243971) (lf 1103512759985618956) (lf 129206375243971) (lf 129206375243971)) (node (lf 136905372803301) (lf 8781695095570539806740) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1433735) (lf 16107044875) (lf 1433735) (lf 1433735)) (node (lf 11216124835161333678096) (lf 8412580087702768582708) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085556881) (lf 1103492972131467326) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657386792662138928) (lf 972862187813208090) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10256777031044682629126) (lf 1117009264881107028) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576050203) (lf 9150593966940080570422) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384981) (lf 6051198665889813790732) (lf 14564384981) (lf 14564384981)) (node (lf 16510730430) (lf 999913472794427424) (lf 16510730430) (lf 16510730430))) (node (node (lf 6375858207) (lf 8412670146501176623132) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 9150539935839179931724) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442819) (lf 8781532961585907662860) (lf 15772442819) (lf 15772442819)) (node (lf 3260715) (lf 7305793455477668479024) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1188989885118226438) (lf 3359091) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 8633913991695749628042) (lf 15435874394) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724033677) (lf 1103478675795738646) (lf 114912724033677) (lf 114912724033677)) (node (lf 129207851638955) (lf 7453223278585886048278) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436219409) (lf 963869285632622644) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 8412670159695316156468) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 1103500669518282826) (lf 14430134419) (lf 14430134419)) (node (lf 1085497268139327664) (lf 7674737332057157451802) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14563860617) (lf 1080990361923141643) (lf 14563860617) (lf 14563860617)) (node (lf 11732417495893935570990) (lf 954868680159297600) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 745549) (lf 6493929530858903093260) (lf 745549) (lf 745549)) (node (lf 3293449) (lf 7453376408669798318116) (lf 3293449) (lf 3293449))) (node (node (lf 1335331) (lf 136350985551916) (lf 1335331) (lf 1335331)) (node (lf 8412670172895966150788) (lf 9150611997831264501844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041039229124) (lf 6493929535256949604372) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277113) (lf 8560289146082511536176) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 7969903274725300846660) (lf 1597573)) (node (lf 125905692565667) (lf 123157516910646) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453701) (lf 1103464381204840456) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526599) (lf 6494019607249497178132) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479093893) (lf 837755301926486044) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 7822284272944942678060) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448523) (lf 134705073340448) (lf 14027448523) (lf 14027448523)) (node (lf 62129856897103) (lf 8781505945485701529622) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013756563) (lf 1116994971498381370) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 8265006136212335362102) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 7453232278088559411208) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 891809487940616224) (lf 8121147447) (lf 8121147447))) (node (node (lf 6862900449933387776138) (lf 7896017197248293535772) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581121) (lf 8855464081656258527296) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 972854491231813644) (lf 15101321375) (lf 15101321375)) (node (lf 3227927) (lf 7010555475006696325162) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409392645) (lf 3277151) (lf 8781587036667273412678) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 128655746220096) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57730333810761) (lf 1103466580496564236) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273498697) (lf 7453376399873705295892) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647199) (lf 12483387450) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 7527091336166825705524) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192783) (lf 1103496269055787046) (lf 62128917192783) (lf 62128917192783)) (node (lf 131407411994799) (lf 7969930271034297679894) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12147990677) (lf 954875280248963148) (lf 12147990677) (lf 12147990677)) (node (lf 1107989974220161174) (lf 963870381855916086) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 48934106603593) (lf 7674755336560062316552) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988264484952) (lf 1044942872669356064) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 86321998758028) (lf 8265006121918684200988) (lf 86321998758028) (lf 86321998758028)) (node (lf 13624713411) (lf 1117010363385823304) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 7305703363693911605260) (lf 1859683) (lf 1859683)) (node (lf 3227941) (lf 7969903260431649685546) (lf 3227941) (lf 3227941)))) (node (node (node (lf 188423) (lf 3457387) (lf 8560289168072744091736) (lf 188423)) (node (lf 90068884532267570048622602) (lf 131955086458956) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1053954476615417994) (lf 1103472078591655956) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136355080093924) (lf 7453178242589612261398) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695919) (lf 810742500255236140) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 98962086887476) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080978823360118928) (lf 1103490773510832196) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507192107185) (lf 7453232287984164061210) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671546515) (lf 1053959969877868630) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276699) (lf 954868679756546112) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930389) (lf 7010429357724455305228) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162371) (lf 1071975465952673824) (lf 3162371) (lf 3162371))) (node (node (lf 12819095703) (lf 1116978477548650524) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 8855446073854818779212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 8781541968785162420236) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457325) (lf 8560172052492199690288) (lf 3457325) (lf 3457325)))) (node (node (node (lf 352267) (lf 3252619) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 125359358771296) (lf 24741897609229) (lf 24741897609229)) (node (lf 936861435992506508) (lf 1103496267982045206) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1062978719843958954) (lf 6494019608349008805910) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 11879456905) (lf 1116991672695062580) (lf 11879456905) (lf 11879456905)) (node (lf 12148170915) (lf 8486466143189543338036) (lf 12148170915) (lf 12148170915)) (node (lf 12544182333624451366932) (lf 1103503968455868496) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007251) (lf 7969903251635556663322) (lf 2007251) (lf 2007251))) (node (node (lf 14496743572) (lf 98966515908636) (lf 14496743572) (lf 14496743572)) (node (lf 11732412989545260630046) (lf 8634031095177303195712) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 794653) (lf 7674521151578461880332) (lf 794653) (lf 794653)) (node (lf 3244301) (lf 8560199067492894195748) (lf 3244301) (lf 3244301))) (node (node (lf 11208532131) (lf 112162266251316) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 1117010363385856086) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041038983332) (lf 7674521155976508391444) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211583) (lf 7674737351848366751806) (lf 3211583) (lf 3211583)))))))
set_option maxRecDepth 524288 in
private def p39511 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x485603482bb01c1484e21b84c6a42301dc8c881f2a41f01748fa520d8b4e1332905c32322294826002806ea40f0cac892520584c6003c0c95203806e024a900d18f0fa947f6245805d077247f28ffc05d23fb10ac20351f7a3ee030a8fdc829099147e607e82a0a3ef1e2c8c78072a3eb001c03847918f22030a8f9c05d02ad47c63338452a12716b484951efa31e20b28f6c3a306f51d9e02e8766a3d71e1c06151e98fc6479e1d382d6a3cb445c11d4879911a21e437c51e381de44928f0c6ed05dd477e02e803b00dd47761ab8374a3b7463c3f3510fa21e01da8ecc3bd0829475e07682a72249475602e803d087a01c28e9c3a505ad47462d684cca39f070c06480db0d4e0df4365839f05dd449602e916b10821f3411c800f000a44928b5c05d0eee1e8c8b55153a2a644528abd157047d200e4348802a39b1bb417551cb84f20b9a8e4c10d039a01fc1ab832b032646dc8e3d15d0f55471642087d8a387073c03e91c2901f21fc407481b900e206a8e1c3750326201442087aea29f453c06147898f12030a849c0c3099a424c3c351c1a32207b28dfc1ff045546ee02e80e5237546f606482e6a377023c03891b9a31e1dfa8dbc10d02a9096e1ab825aa21301a488451b580fe096a8d9d15d0f6d46c643487d6a35f20cc4038784a35b023c8d5c7d910821e0a8d4c0fb05220b9a8d3c61d0835469604180fb052246023b4c7691065468e15d8248a2130aec88451a1a2ba1f523c7c78f018520d64468834a17b1f4485e82d0a33f1294070519d81f21daa886c0c9019e44328cdc25d2267030c89987d2a33322243e85197873e0b5a8cac1fd0c1209028c9c87f0f9146463db918f90fe1dca89ec0612279463602f80c322b205728c5c0f7018546261df8486a2cb1f4c8b282d28efb222c3be5187a2220b4a8c2c5e3223b1be488e8846a30703f48c0c053014945c603f806103fa45c412e87c722ff222c3e95157a2ae1f228bec06122e145ee0e281ad018602448a7c78711121dea3b5c083009202923b4c0c30ed61e423b0c7c50f9a1d843b4876f1032453a8bcc78b01851d9e06187870f161d843b3876f102a453e8a78072a2ef030c203878b22eb21fc40a51738f9a210440c517183fa08ea8a9d1530f9545be1dc851b0819455602f9154a2db017c07780c30f0e1e2c3b087670ede1e7c8b5c06f000605528b4c04d212d45468a880c2a2cf023c168877d22cb222c3f25163821a45528b0c089093e03828afd159018545568aa80c2a2bb21fc3cf515b81e60e9c88951598f3e455e43f878aa2ab1e348a9d0b102a945463c782d585aa1fae3b487eaa29f001c203514d80be0c441a781550fe6452e444879a8ecb017c3b2514980be00ec076914780de443e061910f0edd451643487aca2870e7c0f6514184920c7c0aa5121a2421f1289fc1cd02a944f601c806ea2770e9c168513991121f1289bc88b0f5120464448810a26b030c3d4913391161e22898c761225f1ecc0f7512d80fe0a941d380f3225144ae03083a7047207b43e288890f6544a60f691278186443c3d941a3810a068a3b2c10d01861e1c3c4878b0ec21d943b387b30f521e7c0f781950b12055a3d0c7a110d21f2a892c15500de448e3cd912191121dba88fc88b0f2944764478876846b021c11a50a58112429288dc05f02a944663b487cc90bb223442e51178f9a030c3b4878e846b0b0c139422d845a007411a41a7810a069a88ac1fd0471069e08c81a6a2270b44888c0c30fc6443e4448786a21b0144052510b80d20b1c884c1ff049121ce03482c703fe092a3b6c76d10e5441e00f8031045544160279086a20702140d351018d621d5a3a1c7150aaa1d0a87fc20904161c3a87ec72721f7158c87150f98e2a1d2a87bc169068143d604c8486a1e71c6c322873ea1e304fc877c71705f60c62876c72b0e2215743a150eb827e1c4417e8318a1d305040dd50e78e2a13bc2ab81410a11439638a82fd028e0c62871c7110e8521ee43d86f8a1c31c9c3ab50df823e1c3a32ac7110caa1ca43a050dd86ca0d9c1848270a1b70ebc86cc2e505ba038286bc20f058a09c286ac0990379434e161826ea1a30b0413850cf8d220f9c23e50cd86ca0da4865c08704020b0c13850c9870e0d92863c52f0a52048a847c3c5211d431604484a7078a118218bc717062d430e8618d49085234ea861d0b71a9610b469c50c185a642fe3e290bd91121f8a85dc4ad03c214bc2d250b991121ff285bc43f084e34f285ac06b082e1cd420a50b3902e42c643487a0a15f105c856c6110c321c3a855c2fd062d42a606980d90065080e10182050e1d429e03584a7082942962548460a1471bbc37b82bf214312c4070509f8e521d1241ec88910791d1e3888746a13b1c443938742a137128c271509980ca03fc03c509780ca01e284ac8112127222441450918e4e1cbc32c508f8112129c22c508381120efc841508d8942422e03583bd082d422625084e2a10f01940808078a10b01942508416a10711b424f8458a103128420a507f84520884019507d858a09ca83dc20704dd41e64408849911a212283bc6950e9541d6386870503b2076c19f50738c5241aa838c121034141be27884f3006541b616786d8a0d7081c1608250a0d341941a59067943e151450d5065946a151451c506386962892830c2cf0505) (ReplayFast.packedGroup 6 0x141a285c7150a150c6638b8318863b1c5c18e47418e221d023a2c7110e8941c60429070834302140d0419f810a067a0d2c085034910660358418883701ac20d441580d61052853c717215541ae1e290a68ffb04048b4477380d241aa3b5c2cb233d01de88a80771f123f3c7768fad054e01f40fe8f2d01e61dac6e5827d074e1f923b5cfcf1e5a03cc77681c51f5a07f403e82a700c2020c3b58d2d0f2a38dc0288175200a0e9c3f282790fbe400c07e9267014a1dcc0d4887f0f6e07b23f2d0bd04b91e5607981c5021606ac01c913d0ee21dcc445887f0f2a1edc096857b03dd1dae7e78f2d01e63bb40e28fad03fa01f415380f902e638dc1d381ab03da1ee443487d704ba09e40dd876a8f5f1a443a540778f5e01dc93482a90ffa3b7c6c58ee71da601ec13e81fd0fc91ff60e787fd00c249dc6908db51e2e03bc01b83a5035a454e8e0806e8ffb01f41548f851a3e3c4c6d8835701de06b401b827d22a501de03b92688fe701f408581ab032501de03b927b1f091f7e2d8844124211f4e2eb80328f9b11dc26f47c58d0e1d2a3c3c8750fbd01de15487af222a1e1c03092771a2e3b4c07781c9074a030c70281751dfe0c8c90587cd0f8a210444487770f761fcc03b81f30fa3153c1a847879a3e3b7c78982a901de073c1ab83a500ba01fc3c38263000a01bc3b788890ffa0dea3c3c3a505521f4c445928481870e940e480ef03fa018403f82a9010644f43b78773111221fc3c387d10f6e1f9c061825d03e607b48e9827904f612fc0d48edb23063bf2942c7ff06f54a0e0d59204a4170184905528181de44f293fc4790e951ebe3d792699dd63e1c8eecfa5056601f40fe835704c61f4c44587ff039e0c8c92d91dc8f5f44543d7926924f549f60b981b8a4f73c5c1d283a90646284a934c2a900fe07f493492771b163b4c13e87e584ba1f4c44587e524d949e693c81ad0356359293ccd9b0362383a936c2a924d949a60fe8061055249dc76981c901e60e9419192688f931f2443f926ea4ef07f403f806105520d5c13187d510fe1f24905526d81e60e941685263864649723ecc07f039e0d5c93181928f5f0aa47c28edf00fe073c1ab8f1301e6462c6d8827d035a097c3ec88410f061ebc936518b874a03cc1ab81cf055203e48c582790ed606a4902c7a903d946b62d68f928f5301fc3dc87b510d2222c3eb87a92409462e154835701e60e940e7807f04be1f4c44587b502e607b40d58e1aa2a746b412f5115a31644547c48fcf1f5a3a64776810d039a0a9c030832722a5445688a8eeb1f0e3e94746879f80fa0d5c15981fd04c61f5443f879f236d44569399277222a3b9c7418db501d23c5c1d281ad24d7073c8db91b303d94456154807f03fa49ac88a8e5ea4db023c0018192a4d707f403f806105520cac935832b03fa01fc03082a906ae49b2935cd8b04fa49ac12e527785523e1476f8e7d1b6201fc0e78357021a09f412f87d910821ebc0c99275835a3c4a939c04901f2425a938c2d104f208aa934d26924df01fc07c87b70faa07b412e81a904f21daa88ac35704c61f5443f87c900c20aa492c9114a36f073c030832b236d498676f8e7d00be073c7c2835701f20aa493781a9230249843ea526f9cfa043402f81cf06ae01fc0c987ab24c321fc3cf9259236d462e8c592611dd9499e077806f007a3fec03b808304f202a423184772006491c2158441200e3ff4802806b095a14848ec50cf806200bc11990cf02a14766037803d23b23fea923d247091e16b43c388890f6620a40f982cf09954826010802f082d462e8c58f871f0a347c76f8e7d24b21e6a8c0c07f0106098c12f81fb04f246047b3479b839e03bc02e8357055246dc3cd88890ede017403f916b10821f649048262a317496415992671a2e3bac72f80ef2315499e159806100fa499c1ab81fd24db098c935c7d524d321fc3e49114a4cf499c7d2441d80d61072933c2b3039e3a0c8f18d20a4cb457440052638f5a098a8d8c6ad0eb51eb68d887ac900b2104402525d856601840e791dd24ba4452930cf891f9e34b474c82a701de497e0e69125864e449292ec7c910fe200292dc3a107463c8292cc323064a39f28c5c1d32249209e40388268f4f22243d3513181e602048c585b122621e1a0aac10902a9495e01783f6a4ab00bc00d83f4a29b04248a65253809a4262928c4b12429493e0ff822ea49b1bb407f82bb075a0bba899d13304c541f6043907ca49712b431b52498b4e07ca90fc061243d491e07b848f01851e363c680c2a317122c8c551c980c24722922c0ff2487008c00e8078a483040c91fc4a101c148f6081914f894603828a0d14f012514ce0bb85328f170174061805d0f1621fc3cf9140a4771b44264523980fe463291bc8110edd48d689b8812a34f01a48d3523390f22142918c4cd0afa13228fad1b303e547c61dc91f0902b030c3c5887f102a1e1c444876f085647d48ff522d80ba48b2917c05d00ed48b63b78076a457017403780050471455e8ab80c2a4530ab488a52278b5a07ca912c1032441488e409881f9116207a910c0870572038222ec08908b9487e191824080e70174061878711121dbc039800523c9487617180e0a433017490c5159818645640ab521b81861e1c3c5888910fe1dbc40a921980e2001c20252178ab616f2230c08908c1)) (q (ReplayFast.packedGroup 6 0x3e2c3e681a9014a03f47c7925b245e4a1e3b787750eee21143dc87eb250b07cc25f82d68f9b0e9c02e80f3054a44b40f684890f6e1eec3f582d70d961f34941d18f245d1f36029925b0f9949ee02e80f3054a01fc03791530ede1dd43bb81a9108a1ee43f580a503e60b5c07e84bf1f1d49de152807f05a21f943f3800524e3463c0375269838a06ac01c9152a4cf03f4930c4770151496e220844308563e447ca8f8d248f14142f99241877a0fd23e6cf8f01fa1f32915d1c504b948a60fd803b24030974900806ea4273c4c079927322cf36c40d683a704fa0a9403f9167000a1f928d5c04103f6023c8d5825ca423012484b520b84f2480e0dd919ca3ff09e40d4919ca3e701fc13d81fb0fc947c673e8347227d47ae24784911f261d4c7cb51e59f1647668ec874aa3bb0f0c1e0870ea3b3014c14b847b0151475e0379123227d474e36884910991474614b874aa39f0e741658fcf8e62166c3aa425f854a09ec02280c383f60c4412e82150f7e1f5203bc07704be030c7758fa51f9e07f41578357063e1f463e88262868706c486740c3818601dc1a18ee71f5a36d478b81cf074a06b419d83a9239e348401b9152a39f36d478b83a51dce06b40b981b91305462e153912aa2f744643bb806ea2e7065488ac57701210d0e12f82a7018601dc18f81fd0686362c13e87d104b90d0e0fe82a706861f463ea87c9a32608e23cad19323050d0e131825d06ae09f46e540c384be030c7e791dd1dd5030e1a1825f00ee0c7c0618ee71f5a34840e780ef1e2e0e9443a91a31d06388c02881751f7e1f7c7de80fd0f2a00148a9806f03521ddc3e480a48f2b0a9c11c912b227206a43f1879501491f263f5879584f249b2061c25f054e0d0c0308077063e01fc0618d2d1dda3cb40778875038a1e548c18e991c6e446403387770f1e12240b48175245e4764802842f1ff9030e0fe82a7063e460c3e387cb223245fc3dc87f70eee098c1ab8d171da603bc06183a510ea07247028e5f02ea48bc0f987d11dfd0d0e12f8077063e0d0c7e78eeb1f4a0abc1ab81cf03fa098c3eb880324b60dd21a1c25f00ee0c7c88a83431e2e3eb40798ee7038a0e94153804902e6388c0d5810b225607b40fb800503f21edc3dd8f6b0f2e1fac095830f24e10d0e15381fd06863bb476983a5039203cc3e49182a19f042c3ec434383fa0a9c8c187c722fe098c12e835704f23cb48ce81c5035244aa19dc33b0e0e0d0a3ffd173080d1e6e39e835084bf01dc18f8edf1f123e147c38357055e1e6c6d8827d04be1f5c40183a1234d1e6e76f8f89039e3e1415783571f0e01dc18f80832316347c077879b1cfa019c78983a506ea45ec40087ff1c361fd48bf80510222098c12f81f7001e07ec13c803323863d9c0d49181015a03f4867830f069d47063eb880306e9462e76f8f891f0a3e1c930918b1e251e2e034878aa37703dc9235195893a473a8bdc1c5250544ae079912a8ecb07443b247df80ba1f7a3f2c2a50fc9433e00f90cea2cf01ec8b3514180f645028b8c06123c9455e0309156a2df039c8bd50af80d642ba8a4c0ed24551d860318760a187071c8a447d9855e1f6212dc07f04b542de0789212911f123c8e8488d8552474a445c08123e122260319194910712548b7487f80f646ea43ec639218505560e3815480f301ac03c487b80d6490243bc1c723e521d60e391d690db12348ff486b80f6480a434c2ad22e1218e22090b680df0174037407580ba01d2038c05d00e1064e03e81928473018411c409380f6024a04ac07b0129098603f826084bb01fc12e419580fa06520ccc07d033110260318408880f018c203408f80f6023a227c081089d10160318404881b018c206440b80c6102a0cbc07d032d08f6030823c84830184120423b80c208ea11fc061047d057602f815c82af017c0ab415980be05620adc05f02b51136040844c88a30204228409180f60242131c07f04c5114e040845284bf01fc12f485f910621ea429c88310a5212e441884a8fbb22343ee485790fe215a3fac87f0fe91efe43f87be8f2f21fc3cb4845911247aa3afc8890ebd207644488629013222440e47f190121fc23f0c8090fc120de4228836877721d41dd485b90ea217a42ac87510a9213643a884c8ec7223c3b14859911e216a403c80710d9210e40388429067201c4194841908221aa41fc84110b11f0e42087c2907321a441f480b90d220e23fbc8690fed1ee643487b8802b222c00a47bd91161ef237cc87d0df11d8e43b86f88777202c1dd40158ec600523afc75f0029454e076805d22a5469e1ab81cf055e0dd28d1c05d038a03bc01c81ab22a5460e0309228a27f043402f913e8fe707143f9513d8942469a86bc06923451d0e3958742a1a7021c86b50d1810e434285ec08721a5427e388909ea157016c84b508180d64202844c101211111660448458815b020c05640a9810602a22fcc7130bf10c6e38b831aa0e701a4839424980d2092222dc08908b5117e044845e84a301a4128424d80d20932125c0690495093e034824e84ef021c13b426f810e09ba138c08704e109ce0438272a0f7021c83d4275810e09d2284c7150a11105e035841682e3019c0b840a78106029a052c083014902ae04180aa8bef1c4c2fb45ff8e2617fa2fdc7130bf517f638985fc8a1b1c5428645078e2a) (q (ReplayFast.packedGroup 6 0x38434f82cb1e09393625c8ed29c971f5419387949c2f1b443524d418a5e106a25cc7cd00ee062425c81c52532077c0d780f3074e0a9c030912d03da1edc3dd87b323261fac8be82d70d3e37a416583b123a512e60c487cd00ee48046a08083038a03cc0fe807f054e4a9470b8051251a0e9c3f28279097a031c06580c9019a03f47259197254e38fc25c806f245e00f42158e4d02ea407c8289035077a4b52726ce771d463ab475d92471d6d392e1d38eb50222392c0ba90489c9733d49528f7b01e6392c037922f007a1114217901d209a40cc2f983bd216a490401985030405392e079807f054e01843b787750eee44e442287b90fd645f40f982d70b561a7c8258753209d12f61d3805101e60a9c03080a5015206a489681ed22a612243db87bb007a463c8c987eb245e45f416b83fd0c0212f4725847708f233843a54e4ba03a422c8194e49888216c4917919103dd38fe079807f054e01849424e3b895a105270bd2a5038a03cc0fe807f054e01841d3928d23461f946fe8e1704f2019c0298e3b01fa391c3ef8e490972392c9438e3e897307f4079807f0fca0a9c03091bb0b5a12e40f94e3b874e020c05280a9035244b48a98e4d007a11dc71d4d4181e60e9c8f98d1b00a607f403f87e504f207141538061251a345403381df251206a40d580a5015a344c07e84631a7e46ec6a181751a8216c40f992a10da21d4c6a3529ba536460a944c3a7010603cc1538061225a07b424487b70f76464c3f5917d05ae1a7c6a382cb01c21d4c07e8d43091e34fa900c1890f9a01dc96f92b525c2012407c81c501e607f41538061251205cc13c827b1cee467405483a7225a04fc93781ed0912464c3dd917d0fd6180416b86cb0d3e3af416592010d914b8694687cca5bf06243e681a9233a09e494452dda2ba4b6e193913ea56b03e495a51ab84fe46aa96cc6cb0cb94b5e23580908f9b3b7c3e68f84a5ab14bc20a52d381fa0ab40fe8061006a00f47ec8477015209e412e88690faa45fc300918f0f12423491783fd1fc14b462d881eea56f00e407681c500fa0ab4934806f073e1dbc95b80cb23a54b3e25084dca59b1b9c3a552bba57612340358fe0a56f03c4156806100de1dbc8e9884501ae4aea7d9d2b7091a01ac7d9522b84f248aa942c76f0eea1ddc42291d30f721fac1cf9284a54f1f7c220839f254e48ba965c39f254f474c3b74e3f81c6033491792a7085638fc964c3bd0a421052963c03107e512e60718061054a01fc3d992a1097221128cbc0e30192032c15284430da648bc3b791970eed4b16220922ea587080c11752018d0e4802960c7110e9546ce2d5851303de46cc0ab50c1854e181436790c104754afe8a58792a577123c95d81e31fd94af628d815ca577122424892b981c20b2c7f752b7891e4adc0f18fc0a3f721148fd52b78912124407082cb1f854ad60c487cd03fa012495a827925614a2607981fd25114ad6079928980fe0e9c3f251c788c613222c6c58d0b16055c8e381949c9b1224723848f0922392c72681e325114ace2478d470ea6350a950c0c901960a943dd87b3232f1fac8cb91d2a2cf0c7c8b35293a5420e72900c67f0b96176411947ad877a107212fc279015106263e681fd054a097c07781890f5a366a8e9c1fd227246647a7c23904c60c7c1a9839c8f5b09f401b92008b8f18041d984890802123c6ec8de50b2314bc20e418984be03bc3e681fd054a01dc0c4928d1cda077c2c880cb01fa3d340ba8f4f088248bc3b79139233208e4131831f06a61eb22c8d28d1cda04449528f0d00a6020c07781751e9e171c13c80a923a60c7c8c191190eee01bc917803d088216428e9d2a51e1a014c041928d1cda171c13c80a908c6077c64c81fd23a649fc7a651d381de0a94220922f0ede1de48cc883304c6474c1a98f5305961eb61d8839c8b8f077c03380ef03fa0184152807f10d209748b287d5238a4a4c8c791930f1e48bc11c81d1085e0c7c7a88f430a5e05c22c8cf4d08ee3cda201c50f0c0210721acc1930f5a098a0c4c25f254a3c3402980ef0f9a07f403082a500fe01dc707810b250200e43b787710eee44e48cc883d0ebe447c3f5823922fa097413185c70e4609e41ac8189025a04ac275834710f20b5c42892b101fa3d3436886d31ea6182c2ba857b0ea6123420185911ea14ac60dd80a4831306a40c480a5108a03f4957cf4d255b12442478f530ea63d42955c20304654aa68c78070a3a703bc22091d2a54f03bc940806f007a38ea952c0ef054a09ec91452a38f2a1f52950c2cb0ea90a5e1da840684bf0a5c07b87cd1a323d3412f87fd1e19097e946825f1cda05cc707529f84f249fc054529d88f202a293bd28d24ed4a569468eb4852f1f340fe82a5052e366c68c827d04ba47143c192031b3649e494a8e0ea5371f2c3fb834ea5334a346be5297895e038294ac03f011d0a5e3e682971a32480e0b99290852f0a5c68c5165854a459412e4297a406383c12f8f0d052e32643a5529389121a7c07082cb1ea54a469468e6ca51f31f493f8eb4a51b0c9c945d1830f4244fa944c2cb01c149ee165839ca4ef31f43a55213821a07143bf877b0f0245743d387b92236064c0f6831f06a6459e1cf839c8f9b3c4c07992131a3e459c02e80f3038a0a9403f83a723e63d9c02992691c3649dc13c927b007a) (ReplayFast.packedGroup 6 0x3c4c03b8f89038a03fc0328cbd010601243c38f6703f604bc05980f51f1e09847c98f2102e605e473e8f91021a144c0ab879d22fe4a7c12e4f21997a1e1c7b38e1b008a482c0614261857a078c91e412f997a1e1c7b38083038a03fc0328261025e0ac47cb8eeb1c3605cc0bc8e7d1f2204348d98f209dd707ec08580450622097c3c987990f4e1f0c3f9825504291e1e02482bd01fe0a441758d29015104be1308083057a071407f806503f63bac70d817302f239f47c8810d0f0e46cc244812e9dd70714085825f0f26447c3d387b5032a15cc0f7426181060af40e280ff00ca01f40d481ab233a469470d82791ece05cc0bc81fb1cfa3e440868eeb01820ac47cb82611e433e4c77ec1e31c99098608681c50a2616ac0ab879d0f4a45fc4218261031a164a775c05f04ba1f548bf915d0f12055c2448513025f04bc0704787838a01f402f810d0eca21143c683591f261ecc858835303c607b48b3913e80ef0abc1ab83a300ee36c40d680e71d1901de1d18357055e03fc77580771c3605cc73e9259021a470a03bc04906ae042c3f987870fb21eac7b381f7000a1e5c03b4eeb87460d5c15781a90356460470d87d702e6200c92c91a69d1b071490247cd807e1f32716d2531ecd37061768d298d1a1d2a3c3c1fb055e042c02287d923fe030a097c1e31f2501de0958291061e08aa023c12f1dd601f47d28f87055a018403b80471a524a3474681df1e42071407687871b8200dc0d6806f22a61dbc3b88775073e21143be87b923a6122404881ef0196118c2d384b709ba3fa23c3c0ed038a077c15680830f0e032c07e8fe9256e4a9c71681751fd51e1e04180ed038a077c033807d055a01843c38fe11dfa21143b7806f245e4b4c2158fe88f0f020c07681c500fa0ab40308f6f1fd24b4c3b5806f1fde1dbc3c388449edf03b40e281df00fa0ab403092b7257638b43c78845022244643b79183245e0c7c22081710a4e3faa781c11102e11e1e15680bf093a4b4c7f6806f1a821dbc300913922f91dae0ef80670ed5011e0978f211f0e3e940fe8eeb00fa0ab40308077251a3a3402380e301ce03d46e08fe9009205cc716810b03561e1c7f08f03008a030c12f82790f2602a43af8477076a3f623c3ceeb1e4238b40d5810b1f4a01f425087871e071ff47b7478783fa0ab4030804504be1e4c89c875f22fa0ecc2c8c601082d011e7c38eeb251a3a3479081c503fa01f4156806102e605dc7168feb021606ac1ac8353008e37040dc85910f0e425a2c8c1771fd603340808fe9130a16c4219842703de3f647f087b3077a21142c88414808f077c03281fd055a018404180f91e063f84023884522e21ecc30081ef1a8216ac7f6404783be07f4156806109124aec0708fe905963fbc24e8fed1a8214bc300908122fa0ecc1de87c7002a011c7ec4f0383fa0ab40308efd0f1e21148b891190f6618248c181ed1fde0c7c1cf927a9dfb122424d92b89d7707bc0488eb78efa1ed23e6c27f01851e1e025804d1c5a3dbc0d891aa8b2312342478fe10a5e3fb212fc045062204aa0c4d1dd07e904be3e681891dce01dc78b81c5074e04bc690825f1b6a13ae01b81ad22a5097e15380f3038a0e9c92f8e832346388c2758fbd0d3e097a275c7df02ea3efa12fc0f301fa13ac0d481ed22a61eec01e87eb1f5e0b4423b825e89d703f405280a704f211dc1688faf0fce00f4938412f9e2e3b9c0978ee71e2e03cc15383a709d64b6c74181c5035a07b43db87970f6a1df40d681731c46042c01f81e781221604096412f854e0e9c27592db1d060714079807d00c236d404180f9025e05cc71181ab03da44ac3d981f9108a079c7b5412f9b6a03e404182a7074e13ac96d8e8303be01940e280f300fa01841b6832102e6388c08581ab03da1edc3da87bb0f66464c89b87eb108a1fcc168848906b603843fd82cb0f0e3f0c1428045025d13ae0e280f30f46452c3f587b305a207b413c81a9035a46746da43d58476004c20343bb877a1052194c4ad0b2104be19083290f7a447c03081f90622086411d8015025e17041ea860909d60eec37c4e4d859642826a0c4ad1a811f962e5867e8d3f01f4030803500a2014c02a806f1c463dac7d78771021607e4188911f0f7a005409783d5043112fe047812b0f2e1dfa25ec7a1047d12e6341867e83cf3ecc3fe8fbc83131f340fe81e704fa03a403f81890fca0e9c76941898f9a07f415381e704fa09743eb87b901d206240e281ad074e07b20f3c7cd0972362c0fe807f00ee393407983a723e61f9476d827900a612f405f81c71cbe12fc68b869f1d7603f477e8eb70352079c056846302ea3bfc220922f23de131a75dcc8f014a02a40d48eb724fe3bf275bc1751dfe16c422081f51c7f4644917469f897a072c78081fd01e601fc1d387e504f247cc76d82a71c0a4a043bb87eb05ae1a7c07e8efd0ea61b44782469f80a64ac225fc17300fe482c3f244bd81e60e9c8f98edb00a607f403f87e504f21a7c68b84bf1c0a12f406580c901fa3bf48cb8e3f0fbe3c0c037922f1dfe00f42158eef248e3bd225fc0f3054e018401c928122a61dbc3ba8777035221143dc87eb014a07cc16b80fd097e3bf234fc1fd01e601fc1d387e504f2020c153806100ca03e48ce926f0352464c896912b03da45f424483270f76397c3f581df05ae)))) (q (q (ReplayFast.packedGroup 6 0xc9c3ca87b69a37346c07f82bd055a07f41acc32723060d643e34d1b8352346c6c5839f1da606cc1938e051e2605e477f4d1b855a07f48ce82791c9609723b2c3272305079e15e81e7019203fc07d81031a22346469f81ad038a346c1cf87650f51346e0e282ad00fe01840f687b3108a1d9624892b283cf1d9468c81c5055a4a3468a81df00ce0af40f38d11035a46ac7b78d1b00323e5a0f3c1c5055a07f403f806101063dbc07081e703251d961568f4f01161d9475c91ab03be0af43578f0d038a3df2357c065009a05cc7cb81b901c2263c09782eb0d061abc33e4f7d83be019415e8f931e193ae60458f8c8ecb0ab403f80611dd63e248d58f8503c61d947368e771d7242ac3fe8ea31d6a010c235848f22dd1d96929810d055a01fc7868f7d25b61d942c6914b225d3e167c480651f0a3f8600c90969f0b3bac15e82ad03fa01fc03080e1091221143c487b322fe097413c8f8505ce450c7364fd98b9617da7cbc8950f0e06e27cad28d1ced3e260458f7b24f137f696d8dfc9e9f3d3c7c48d9b038a077c03282bd1f1a3e4e7b78173037222527c8c6831f1f1ab433e4f8d82e649e27c4c06503be0af404180e109120ab47c481c503a23d4472684ad1ea63d0c7c5c60910d245f413c87cf100e1a8c36582ea9f1301940ef82bd01060ab40fe8061068606a47b7920303753d3e7a792989f0b0ab403f806101c2122496e91789e9f020c7758065057a0ab40fe807f00c23d3c9468e6d1ede078c75c8f850f1e1e348e288410f7209740f681ef04f20e7c2d682ed252a1b2c37286a51d793e160f18eb901ba12742478ebd252a1b9494784de9edf0ab403f806101c212243d4839f22513d3e0c9829524ed3bae0e281cd1cd91ea615681fd00fe01848bc878f232647147a7435985ce45fc13c825c8687019403f8083233a03840f3c2790912466a0cbc077055a07f403f8061008e065c07f80fb0206345c6968d191a221e0469f8357035a1ea41ac82631ede07bc001917f0ef61e2425b8090832f01dc15681971dda345c76981c90686362c0f38e5f1dd606cc0b98e0483cf0d0c6c58ed300c20cac7bd8e05007e06cc0aa810903ce1e727bdc04b212d3c4e8c187cb21621ee43fb815b03e615141a843439da60724156834303523bae1d183231cfb07b43dd880506f90d0e15681fd233a09e412e83232545065e03b82ad03fa011c0cb87811a3e0d0c6968d1906ae1f647b787a900061dec73e4343855a46ac1a192531ee50d0e0fe834323923c4a68fc08b055a07f40d692791a323cb41ab82630faa45748db81731cd9162e15f86e305d5065e03b82ad03fa01fc03080471a3e1e047758d2d1a2234641ab91c901061ea41318d1503de1f5c8bf80670b4e45143c481970912162c6a181e12176038469b82bf0936351a775d2111b963bac6cd4f67873e46a2789cf1302e63bac7074f139dd639b268fc077055a07f43c08d1f1a5a34641ab82630fae200c8f64db182e636c276fc32323053a3692c91829b634b6c74c4d1f855a07f49088dcb24f20d5c13187d522ba46dc0b98d7c8f03073c0e28f2c832706a48ce80a51a3201440d58d12825b0d5c0e783232382098a03bc0471dbe3e1403b8d1f032636c401b80e5025a0af493a8f13038a3dec3c082b11f2e3a3406681031f1e3d9c038887f0ede1dc412a87a70efa44540cb4f67888610dc2158f951f163e341de8615082d3a361588f97038a039401b8e8d0ee21dd43be87b91cfb024470dc57d03dd1e060238edf1f0a01dc68f81931b6204b478981c524ea039401b805d00fa46ac7b3878102063e3c70d80710ede1dc43ba88450efa1ee404884b703dd386e072803700ba110c21b842b1f2a3e2c7c6805b0be60ef470d83f30ef6118c0484781808e3b7c03b8d1f032636c4096927501ca3c4c0e2803700ba01f43c0876f0ee21dd4422877d0f72122404881ef08c6169c25b84dd1f1d1e067bd81c524ea0af4072803700ba01f47468f9705ce09e4047877b0f0221143dc849d093607bc7c98f8d0b4e078c85d92131cf93dee0e29275006e0e7c8a94e8d80e20bbc37186e51f2a110c7c741e78efa447c0f34e1b80fa47ac422412d80ee347c0c98db101ca00dc7c28edf008e3e241578357039e3dec8d58f6f0f523d9c3bd876f011e0244038827908c604b470d8f911f1e040c7898e8d03de0e7c2d382e701be13727d9c6eb0e953e4602b843724b63e2a096cf6f0f26042c1a1812b025a07dc18783d70456016c7c54f7b9dbe064c93a8db0997b0a4c3a54193808e03ec04180771a3e3b7c7c28cbd1e2603b47bd8f871f120af40c9803b007a47947b3419381da071402e807d22a601bc1cf876f0eea463c8a587a70f7207bc7c88e7d021a21dc89f8193032a162418f83531f263e960f1839c9f23019c0ef80e1091245e41588f970ed639348d68f8e9f0f3dbc3b7806f000600143ec4f6f86ae0abc3d391991ede003c1314f7b81f606a40d58e1b00a2029414a8cbd0e953dbe1ab81cf03253c8614a874a9dd70abc1ab83a31d1938b607f92108f7f0e14070412f852619fc38582050b960c6411840779dbe3e1478980771b62011c0978e2c8f0f00a444a88d3027e08ac11882930fc904be07381ad038a07ec020827f2356023c775877f0f02386c8ae87bf0f7205cc10a91f103d901de0238edf1f0a) (q (ReplayFast.packedGroup 6 0x3b9c665808301f63c5c2e391df00de3dac01e91d91f5d171e0e2807d00c21dbc3ba918f22961ee496d81ef1d06019c0ef858d091245e415a8fc30ed639347de85ad1f81138677381a909c2171c6da44e19dce332c07d869f1e4202920f3c12f02563b9c03b80471f5a0acc0e7832303ce36d401b806f0ede1dc43d391390efa08e400785c722e5079e159832303163dac8d281a91e2e0e8c8a981ed000a1f243db41978746454a0c5c1f923be448411c412f825601dc02381e7057a348407f80651dce065c6da84e105ce0bbc34785c7053e0134097817302f21e1c78b8eeb1d063efc08692db2366452c7e087b304c2062a097c04d1dce36d42e3812f0372263a2e3c1ad1e2d13867738db5057a03fc1cf8f17038a06b40f687b70f2e457496d8e8303be05cc3578e23031e3daa200c4af082d0ca617d831683cf04ac0238d21032e04ac6da8fad00ee3b9c0f38f17035a0e8c935898324fa3a0a0f3cfad0646073c159839f1e2e06b473e41979c5a34820c7c10b04bd062e9688fbc825701dc023819703ce04ac0c5818f1b1506d608191e0831f00dc15e82ad00de1dbc89c918322fa0c7c30083271cbe077c8e9839f1da6063c0e58f010ea63c143048ef50a5e12b40b8802f0839063e01b81b522a5062e07d812b191e062c0c7876f23be01bc76d803d23b23bba0c7c0fb01060af41569139230645f41938ed31cbe072c2c68f01096212b478286091de9062e07d8083057a062c3b787b323be3b6c8d28ed303523d9c0f6418b855a01fc0309139108a460c24483270b1a397a095c12b03a2071415681fd00fe01840c58eeb1b363d4401b806f0ede44e48cc917d04c618040c7875f0ea60ecc7a9860906523d0a1fec4ad0839062e09580fb010607440e280bf03860af41568eeb1ea2019c2c68e4d04c212b47a98f4d1e861824215876122f904ae1fe82bd055a04ac06481030802062c01b80391b3637846b292a702ea378a1a1c48f1089062e0fe82ad0686098c03f806100de1dbc3ba9139108a474c3dc917d073e4abc27581ed1bc2062c2e3875e88030ab494c8781006e13ac965806e825707f4156834304ba09e415e807f00c213843b78775227221143dc917d0c0233e40ef91d3073e04ac01e80370072373c6cd8d6503e605d46f187df0b5637846f2908d0ea6376424d8de882570af40fe82ad0686097413c84e10ede44e48c1831f04c633e40ef806100fe2114244858d004e05c48e9839f0eea1ee409584eb255a3d3417588d30dca1bac33e412b855a44e48be806100fe21140fe8d9b025607b40f98d65031605d43af8de3080216ac6ec852f1bc933e6156827925321e04275839f05cd1386037922f007a00dc6e79299189a13846f382eb18fb1ba43a544e1886211142218dd91bc637841de852721010ff615e808301f60ab4030807f07fa1dbc42284890b1a07f48cc825d04f2098c1a987750f7244e48a59183063e1e04270812b1bf9138615e808301f612242c68051014a06a40f6839f05da0e740f184e08f03497c736458d80ce077c07044e180a2443405481a90d1a1d2c64c8c7d19f207bc086858c87fb477c07d82bd00de00d41fe829101520bac346874b0e2e1c4c11643fd81060ab40fe807f00c23e54786806703be03847b7848903521e3c91580a483cf065c0f3804700ee0ff47768d8b006e01bc3b784b7a2723b7a1feceed07fa072476943fd9dda3b4c07d82ad03fa0e8c19191830f8e1f2c88c917f0f721ddc12e81ed00de09e40d4803501490d66398859b0eb1079e0cb8077008e079c07d81030f020d646e58f2d200606b4946812b1c923a6471b817520090d663c082ad03fa0d5c1a1826283cf1e040238077032e0ab40fe807f00c2079c1a1826306ae372c01b806f0ede1dc43ba9139108a1df43dc917d09123cb40d6809103de118c2d384b72006138437286ed201618148044343855a01fc03087d522fe463c8c9878900de48bc8be8489007a00dc1fe86011b9e422c6ec41e7808e01dc0cb835903ce0ab403f80611c0a335c1a18f2d025638dc02880a91d723bfc3b79139108a45f43008dc12016127424d90071a823ff26e0c2bf1b813bfe66b806f007a47647fd4eb9808e01dc0cb8e05055a0d0c796812b1c6e014405281a91d7202a40f38f7323be1dbc89c9183068e0b9c17882bf0d1a19f409f8a0c9d730ab403f806103da454c3db87b3007a463c8c988451ff648bc8be848907fa18048458ffc8257042c9348039035601bc3b787712272447c8c18347025539de343867e83cf0e7c0f392631b9613ac79641e7873e0ab47028f2d24d238dc1a181e69c0b0ab40fe807f00c20d5c7c3826303521f548bf91a5231e464c3c491df00de48bc8be8489007a0ff43008f7521163dda1acc2ad03fa381474c83571f0e098c0d487d5231e477c0378e77006e0d62702c2ad24bd0d668d28d7c868709e414892291ee5079e66b8051014a02a40d491530e9600f423d8ffa832f01dc023819703ce345c1ac8e5f1c0a0d0a725c6c10ea9381605f81df01fe019415e82ad1da6072c78081731c96038472684ad1e0a3e2c77a434383be03fc03282bd055a07f40308ed302e638147258f6f035206cc1a18d8a9c97381476980831b1606e40d988949a370c9c88d435986b2071c769435981fe0af415681fd1a360d641cf8ed303da) (ReplayFast.packedGroup 6 0x354a7a6c11f22053d0e02f91589e6f016c0194f2d8ba63c8639b870e9e2f026c14e4f13854a07ec13d825c9e1b126c30184069e0b037c0668f01a486092a77fc6d105ad3bbe0ec811902e13bb62908eeb895a106a711c4a71c453b9e0e3915f02b53b6e0ed836105860e72769c36121793ae615d82ea9d330a54178c0fb01510ba617880cb05d13a361c0830306c53a0e05181c09cfb0ec413085bc9cdb17042f14e5f8b824612726c13f063139260a383189bc71cb46f14e378226067a716c6830e95388e1e284169c3716f42db83b104c20eb2707c6930e950fe6108831687df0fbc00f83f89c0b11cc1fc40fd81fa02a26fec3bf07e11cae39590e29bd30bf41b44de7844a0c6a6d5c2fd0635366e17e83189b1705a44bcc7390a7125de39c833e92eb1c242fc85f700b60f041f8497389de14224b5c2fb063525961f385fc92a71ce40b4833e92931c5c3a549138b9619e247ec73902d2155c29a48e78b9e00ca459c7171b151ebe38987ae90c3052c285483b8b9e1734019428592ca0a1441d885b122625d46cd89730e261d2c34885771291217616d921c8dbb07c43aa4285850a254c2ba89648cdb1ae435b80e109b616e22b8c6b901c10a1642e866d12d615c438a82850eaa16e436e874a850b1c1c38a885d050a22cc3a5868d0b0a2522142c71500f601fc3a5868b0d1e36ac4b988e710c21f841428211042623f44aec14d063524ee0a0850890bb19b44b5857110ba2594489c5770aea25244a9868721f115c603e80810b0e166c4b2895d09da15c242ec9751bfa25244bb893b0e0a1bec38c87330e4e244c4bc89650aea21744a9493b8cda25ac3ac875505961b2425285b890bb24ec6f4888110ba379a6fec57712c924ee326893a9bd31cfc29d83490a12051c47e4de79b361ebc4b94de585c20ec26f1c6570e81373e17083ae8cdb19b42bd8dce9bb31c4c3a54dcfa1f2254a6e5c2fd06c5370617086f29b37020403f8d9a8cdb020403d807f0afa15fc2bd89491166254c34a86870d22239c4ba89730b8619b443087e1050a084410988fd1b77053418e4db18946136c0704dab810201fc345868312e625d46cdc5c30cd9362e344874a9a8f018440c9175223245e4005823a9a87020424b88449a7f006c1154d37a4661832047c1ed1d6e023a696c35706fd348622e918908c1347e3be88129a330ee421887d69a2f0aac15b8dba9a2b3fcc154900c9a27017c28d888321660572688c03f00be039c66b815519f3452c3bd4cd78366023a665c2a9074a0dd264cc7170e2608c2647c03d01de10f403847e58ba219e23efc0e908d2010c04947d9807a10943ebc4070fa748dc03847d1857e1b9425286c88f9b1a5424247c98d9a180c35147998b4a1cc43ab4793864a446a3c3c2bd1a520baa3afc08f1d6e07ba375c0ff0d5f013c84b45d983a60cac88d45c782e2148c0c2456b845a08bc17f831889c303ac021846b01250f4e34287e484bf09ec0fd916483e31bec3a541e98a1e165a0f3c5d90fa504b630f86250e1d04ae3998754815f0f241e3870e808f01fc1578357226501160958045008e34840768f1680ef448411d4047808a04ac0238f1701ea3ef40738db51996038c02481f0808b04ac02280ed1da604ac02280e501da01dc6cd40ab9072165a03bc12b008a03c407680e3008e01dc0288c9903e23d3203bc12b008a01dc02380ab057a020c07880ed03fa02bc05980e300c2383c7a6810b00724a440ef876b10f63d4c7a1860922fa21a43e38279002a0ed479b805524c1030e8ee83f0815704ac02280f1015e02cc0718077008e04b40f3810b0f9200e40fe806103d2014c02a8f731ff60c440618279015606a41e9825e8157335c93f80aa87a71e4c3cc911f0ebe1f0c3b8821907a601d20f4c1e919ae1d2a0f3c1fd09c238da097c4a1082d04b60fe84e12005011609580451a2e04b46c580e71da501160958077008e0114097856b0b8e05cc0f3456b825e04b4618805101c6346407a8d3f03e31d2c0f4c295253904be09785c7057a02c405980e324f21f4408581e703be1abc0f480e71b56063c3c9911f0f4e474c3da8195073e15cc0f841e99b361f3478641e7a532039c948412f857a02c405980e3010604b4689810b03ce346407a8d3f251a345403381df0ed6098443d8d471a8634dc304917d0f8e44dc2b58194825b01240c94045825601dc022812d03d21f7c09785c79a22039c68c41e9808a01dc0fe812b0166171c028819381c6425a097c1fd01660d5c8e482630fae200c0b98e6d24b20e8c8d3412d80ee07f409580b31a3e04bc6cd8dcb03d204b2097c077025602cc02286eb03fa02cc071819304f209743ea915d1b6207f412e87d5232605cc746404580ee07f409580af0166038c023812f0f0e323c3ec8e371e5a042c07a900324a63dcc02481fd00c20114061825f04f21e4c05491390ebe11dc8be83b31ff6180484283b51ff91f660fe83570fb2098c08587d71c1e200c1d18323234d323e3e8810b0fb21f7e6e580e71e591f4670780e71ac91f260fe84e08f0f34b48678d128f034684131412f83fa138409746eb83fa171e69684e186ae0c8c3e841e79a2606ac68c412f9c6e06ac796412b80ee011c0958ee7025e079c27085c71b6a00dc03787710eea1df43dc80911e2e071470d469f8d6e1d522e3c4e1057a))) (q (ReplayFast.packedGroup 6 0x46b6466857b119146ae034806707160cea8d2c01d0491468e3ba881708564862665c1c9199546861539170a3371d8411d519784ee0c0c1b25189876a1084202518583f2460615a823aa2e7131c8b7d2a91059203e4078820a2cf42a420b51658c3a3fea8afc6bd0ba218b28acc2c1040e0a34868868305d5450e1df8458a25307241d19128a2671ccc3ab512fa1fe0922895c44f0d462104412511f87420b5a88ac56f033144060eb82b706fd412e0e6810d02b93e7602f81d50f1d3b861e6870e9cc3031c06283bf00b200ca72ec2ad048137f608e852b02e135c60e9815c92bf1c5c83b4959837a253e0e081132205250e26b85b8923701a4125802901c1245e39390e10db61d12485c6b111f71cbc3aa48ed8e361cfa472c7390e1d22f627883f291570f6c44fc5c30bc12266399838b0eb1212e0de81bb00a202a2394c5f90bee016c6fe4657860204ec18d45e38d2a028c14e45bf8036495a2c4c0450b1216fc02287111c1d16fe42d87270cba1d022c4c04510b6162432d8569121623722c4c04510b623642c480d100520924022885b11da02240418087117a195c1e986890cfe233c14e829f0cfa16fc16682110d321b5c2f485e28caf234406980d111a61b2434d8ec9064e3e722f4c84b10e11626022885b11b216244688643118d1626022885b0b121ca446c85e911b91626022885b11b201142c485e98c8e233c2b4890a8b1318e43a088dc8ad3020c0438693044a0a7a022c0451202246c44f407780ee01c2022c045115a22644b489010af222d2022c899008a25c42b9896889031cbc8804045920201142c4891711f623b42b48743090222aa2b4c569222a22ba2b4c0450b12245c47d88ed21da120606980cf010a25642d28e60808b162447d88ed0e4e15a432b85e921da245c8718089010a021c022856f0ac6020c6b887410b0e00ac00c88e51156257c04683d312860fd434387552096120232bc5e90cae43b44724657922e021c042825921da22ac0c68edd064e39722f4d0ed12b115a639390e30e82161c32b87550bd215a44b0857b129d243e36487548caf1c443a5891701a603440448087010a011433287270eaa1d0487186db0d9217a432986570d2d19be3378d7f08ca35e2337c46708d23a922c4c9010b1113ae0e284ea8bd31c440448083004e00a404281bf0e96412c2808505029a1b6c23f830d0e1e19bc2f486968b131c9c8718563122e143c06980cf0b4a23ec4768085121e22a44a8894f0b1239860c68e61064e3b82825c0d3018a1b84271491781a200a4124490f8af6243a32bc0d3018a0224041802b0032195c1fa847f090a1b9c271465781a6031404480830d22195c825490f8b0622ba47dc8fb121e15cc48848fb9132245c456c7270e57159487145598ab21caa44cc901113222742bc890e9133447c4768901115a22641a4857912c244ac47d489991da22bc1a48899225715840a3817e915b240445685830af2253a867c089010e0f4c041802b0032433a456c8ad1151433e34390ce915b15d44564e078d06381a6b8cd71064e361a88fc083010a06f42bf8573115944562bd88a88f331e643ad4e098d1a3822867c3f5090942862c285791289216e041808705c2216a828c55312e5412624b86a710821e3a704c089010613542414e038b86178a6c9c259010e380c6c981ad036238226c9ce030106021c6ad81ab1b25407e01b806e91db23b44808027019e05c487688b50af225a27c7c0830032021c014874b1d9b326414f485b8d1e0a723fdc85b0ff5380e0418087010a362476681b31c0534662498d189c0f02240438f8e920f191c46c48ed804e033c4768171120e155c4808e070aea22a2703c579120d242e45e83491171241e01380cf11da05c42ad8901115a15fc4b048ed819e009c0b8890120a225cc476894f0b0622b2476c0cf004e05c48288973120223b40688907073a41241ac901e920f033c013817120a225cc48088ed120e15e48678184920f2274485818d1c0e1534483501f913a407c0c68e07810602148508e06a19f0d2444c90bb863a42ae92983b0a1433b5c0d98d8ea0a3033c01381711202413482885790ae622ba828c90f115a0d2447d81470b06253a826c59b0b6d412e2718482a09315e41a588a0a06b00dc03891b910d5407e485854b122124060418085037923b601380cf02e2246c44f901f11da1cac48f48ed9236227c81a813f11da0d2448050359236227c814c083010a06e280fc083010a05d40dc491b8af2246a80ec1b11b3d403616082070495402e21e90098bbe2932803c2bb1ff5401602a80a8a007299c52b83d9148d14d60b484ef0a0e14d429b84ad21150836106820f0e1d3ff603f82a50f1d3fee0ff824a9fdf125c1dc860908193fb6304840a9fd704347a14fc3810212544224fc18566075c8bc4fbf8b52165a7d7cfaf0b5216c479e4fafa05216b479d4fad83b60d840cf4f97895e106a7cac2b904e20bac34186789f271bb425084de9f1b0ae41448f8b840209ba5e6c64b0c8e2f322f2c5c30bc93e267b380e1010a0da27c3c46708ca35823e9c7d308093e16340868708b13df6246842b0fa6102a70ec2a7055638727bbc52107921d5430f84169eeb199c12f4f738856102a7b7c62904a13dae33386a49ecf021c16180e09ea743148478f518d0e19ea7a7c109021a) (q (ReplayFast.packedGroup 6 0x4cbc8e884610e0200bc1b4836303b6068278bc85d1e2e03829b5c7310e1d4d4606580cd26a14cd63228a86974304e4019492d88c2127c2434915a66a2e82430c3e910c1240e1a48b5891d723ac48a892d0692240a04dc26526b61a7c3ac846106ba0e5c1df8f89013613642435369869a2c661a48b1896430d34590536786922c729aec34d171d4d6e012935aa6674d741709333265e00942305365959e2b5e1a58ac095932b2456b5363958e2b529b0c34b15894d7e1e88639113d4d7605180890956118401283bf240a1364070819b03794d6e06c8460a6b30f34230535787264d5a999c0a301120b846e0932f08da1364999819b01c14d5e399875ca6ab1cbc31b5353858a1d6a9a8c277006211829a7d34915e54d36326873ea697076408c81a0958f0d2c56353498ae62bd29a3c10305dd4d161c8833ea68715142a78baca68313dc387533f8e4e1a7a43ec1630a71218e43e8862a67b07c434f497989ee05b44bc533b80b60fd299cc39726614cde07b91faa66b0d34549533183e21d621c2c26501120b849978461004a0efc998838526671d2c243870109b21efc1b2438585c24cbc044809b01c21d2c1c2870106c94cc61b083aea65f134425586f2a5e74bcc0c14915869a0d1c48a532d87fe182a995d2f915f9221e443873e95930d2c564422787d6089c2fe5329868e2d62993cbf5069a2de2992c34d17294c8e1a48b5096a70d245a94ee780be3b9a4e5c5490a96272a990c64911552c861a48b20a63f425c0bd531d840e0b0413b531b8196032413b802d033d34163938758977f15242a5853d177d327e6508d0b0b5a340247fc95706922422477cd050b5216c464f48eb91de23fc1a588ea9a0b32742d68d04a5f315242a58ae4957b2af41a58ae4a2e703c48b9512b892e44aa7bbc5251eed1d7e073875e8b8f07842e34047839e011a977c42525f13aee0738eba9d9b1d2476651a381e2468a88fc2a9223d3bfe07b8efe9f8301847e04fbf891e3efa7bec0f11ef914d62ab8534a27703cc89d4d1383aa344a696c2af1a591f2624d87c8a3c70a9c8f15275896a4bba00ac061002948ce2189232a02f49d480b511583a244527f6c49b1fd92f3631e8bcca5af03ac96b4f9382063e4a8e6c1032399335e01f8cd68f27074c3c9425b855e096a447c0f5111d2236079888c9117124c445488985622222441c063110521fe01b887ea5c7016c971531983ba0682940c03f25013ae607f8eb89edf0b247b7415580be055203cc0ff00f121ae072886a92271a14489531783ba4aea956c6132559434e33990d2a0f70b0483d531580b60fca989c60923354b2625692c8a6231c1c1b1530f86060cf2986c65323e14c2e1c59132a6130aec1275307805a006c1185305a436000400687d2a60707fc1265301864e407297fc7d704794bf63858632a5f7172c34285f89f0b3e1433d52f9876a00f419380750ede204489c8407018208fa8bdd17b047d24161938904a5ef448c03852f58e1a0d028dfc04d237d4bce7818184a4db09ec93652f189560b1433a86c8a3371f5c8cd501d83f208e272ec1fd1cb93b5e02b8150939b15d42c185811399363e6c7901d1dad4bbe2159014a5db1cdc2e4862ca4af29543208a4e90fb495c43e526b86d20a248664863a4ae352c4318d4ca4af49ac92b52eb949a19345464bf987ba0f6c5224be597f20f745f252e98bd21b5a973c7a102b54b960fc82b304714b8e14485f3040208ba970c0eb0922450296fc5d500654b761de9080a5a7185420050d1840e4342965c2b30646455a95dc12122054ae6076806e825704ac1ce52b78d0e175c22b867892fb25f44c6821312fd4ad6173868f05dd4ace173926105dd065e0e48196a56318c431683390e6a05c2957d2af16f215045ce52af8a7a15145c152ad8e061bf438490ff254f0aec12552a58f7a1f1a951c05501494a8600f8414a30318248c04ebb807e3aea94fc1f923414a762d985a4a533071c0798f42a52b46d48e28ffca52306cc047c0e7011d4a3e859840ca51b143c43b4d8f836606ac6c7528983aa406628d8156a02b405421b843d2079405680a844320314a1e035925919e24a1621e8cdea50306cc940401580fe07f400a528181ce024275dc1b31d7549fe2fb927d8e12142a919c429246549ee19588748ed31da4265527981de0a9c4228f430ede000c0375277885a10e46975017a4ee405c2229018a4ef10ec21e9040a4eb1094218842f205549be676843719bd49ae217842b0862415a934c1fd22e145f6156917c8a6b1ce429a52639a7a108469a52618d1e1d2a92fcc35085a30ba92dc1c703e5496601280170e2a1c4c1fa5257a4ae11042219040a4af40e4222903ca48f205c8ba90b122f200240ab5233884634c2915c5c90bf148a638487030a6d487633186610b9217f290cc5c10bc118d615992068c6318d43818630a423071c6a84ecb838e3b2a905c32b05663b9a902c6950146121a8e4c72f2391480e30486a69fd707347f551e18e624782900c2130bcd47fe346868308b51f5e00980050fad47c63938740a3db118c1fb51eb8d1617da8f2c6bb0c6d1f661da87d8a3c301ac03384ef0a6d46b68d6909ca3b309043d0815ca3a71cb43a051c980d601a43588634a3870e1c1d751c18d2225228ddc06900ce0bec1a051ad8ac646b28d9c5c90c65) (ReplayFast.packedGroup 6 0x504c97c9398a8272b842a68af4a823153c5af540f96721534594540d8af64d0e2ba8b8c944f289c1a38a4297cf0d341a48a12977f0d34519454397ce2efc9a1854297e315cc5f85407a0ae3d742d6905ea7ff0f3c1b14be797ce501c9ff540b8ae62fcaa04c1bb1dde05fa5f3cbe717ea151c5d854078a8215345dd5405882a18c2a01c06700ca0602a00c08500524eaa9ffcbc90a7e30022a1cbe90a862ee222fc1410ac6117c28453fd8a8a2b729dec727070e4fb487084b10b4a033c9de53f7895212ac9c553f5a6c62c3a1a2c34505fa4fbe0a68318868b1ebc1a28ad6a7d315cc56f4ad796de2b5a9c0ca0f0c9a27f25b7c57d0ae62ba21b3c36506ce021c1e745ef810a021c1b343458bde0d141f3814116de0e1c0e083af01f640122f7c3450e264e043a585ef23e14f561e78033273b06749d55381868a0f9c1a693c6974303342d243cf86120c2c0194345a1ce4fdc9c08727235a0d149f493d50a16052c09c80d3095212b48548ba1079d0d163d793f7068a4e749f7838727e94e069c093bea1bb0d9c1b280870e0e43729c0c7af27ee0d149ce93ef070e4eec1a6834727014fde9fb93bea7f70e1c1d653f9898641b29fbc345273a1c149f687af27eb4eec9e6c34726ad4e065a7857716654d5e2be8573165d24b64968484868b1c4c18183930e664f341b1819b068a09c49c0820c868b0e4c1818363068a037c162935727de16942918506a73b4e749df53f3857209c29eac5a512024ef60ee93d4a73b4e749f7838727024ef29ced3bf0e0a4fb49ce93bda77a09946e053ef89de4fca86ec38721ba0d9c9eec2c50ead2d0638e871f16814ef687393dd277d0d1618183930e664ef41a253dda7de4e049f9838727b94fce386870506ca07742d284b10ead4e06386870507264e029f7d3ef277d4fc61b190d30e1d4fbe38293ed27ba4e761c9939ca7db0e1c3ac53eb877e116a9f4c7130612173c387516380be458a9f3c14103814f961a48b4ca7c70d1c5a3530f87024c3a5d0c7090b9e17345d0850aa7c30e041d653df9b824f761a4834d163d4f6e12293d98c6618bc9ebc4af08294f5606d81e321b94f4e1a38b36a7a32d1c2bb8b30a79f0c0c9c042658ac609929c6c3811d1a1ce49c653cd86060e4c1b253cb86060e4c1b153c986060e4c3999380a7530c0c396938097df15ec2b98beea6e348042f4c5e920d9117e38290fa84cb0504286409b8136117c9a482649567084c4f8445f8136117c9d48ab288bf117c9b893c7a78e15dc2b98be0a78f301c2be8bdca7034e341b1532f8e6e17543874c09981215cc6084dc1a7022e72581d32f17252bae5758c070af2278a575c5730afe277a56bcaeb0aee2c0a22fd37108ba026c56b809b1b824dc422f83cb077e4efc55853bda1a20d8a9d5c36906ca0b0c1384b05960a15cc58649a3a756268c2bc8b02a75715cc2bf89a09b83026c9de934908ba127c2558dc127554f161a493c396a215cc5a453c1869228829dfc1410a154ef69b8845d01362b5c9b8834d16df4eec5b7857717194eee2b9857d16d94ede83c873e93df084c4f75395937a15cc4df537181364d2638a8d289c37158470d533f8d16172432885f6828b05140194ad7893e2ace2b085b495632ac4575858513452ac62be857f1339026e558868d2582026a558c09b04cb4cfc22e409b95ae026c9b8934927264cf434682652726026c3a586fb272a0d241c2cb370ae62ce214dcab10ae62aca132c68d04ca0e1414d426585c21a341325349a6e2026c579939326914dc656b809b08ba117c06f849f095600c46e08271276e127c746937106924ee65968577166d4dc657985b9269137063478dc095af026c56b937526e22c645c1537195ae026c9ba937093ab4ee42b9857913a94ee65f5857f13a52dae2bb8b6aa76f2fcc9adc57717ad4cf65f9857317e90dae181836a95af026c57c8acf01362b5a573caf30aee2b9a56bd37515ad2d2e1a38b4aa67315d460653318d1a4b0204dc09b275216e2988c4e717fd3e263458dd89e2f18e48f846dd8426279a04dcbd901363c5c9ad846100620efc36e86b904e2276c346874b26221c0499c8f8909b243d278bc68d2679276e2c189da81371a349ad80890e964cf499893390df60e5404d8f16a7570e1c3ad931109561ae49d584608dbb1a3436e53b5849218da4edc5750af6276a9d4c49f2751178e2ba85e2a76715d46044a9b86922a6a999c349168d178e2c08ae884cb178c1329332a76315ec2ba8c06a75f16045ee53ad8aea15ec5814bd98aea16042bd8bd8a75700c413853a989aa11729d3c34d14754e9637d86fd0c594e8e2c089d0a74320fc40c539f803a435a9cec7050eb126d61a689b48c17221442a860a8e470bd4391876291cf17fc2fc83eb11cd4e6e1a48b38a733153c56d53978e6e0d029cace8d07024e329c9c4d50b714e4686c83b0a71f1354377538da1a24c3a455c64b11554e2e3938754a71316044dc4ee187963b82993d32715e927664ec858517ad4e1e5b5858513754e169b48af927074db45c15369a6d24d929c0c34716ad4dfe1a68a84a6fb0d344bf537b868e2cca9bcc34d147d2dc61a68b70a6ef172432885f8a6eb0e4c39987589e5b0c0c7965373878a129c22d5371868e4dbe1a68b3ca6db0d1c59e532f868e2d3a988d3110eb10a6e170829b053a))))) (q (q (q (ReplayFast.packedGroup 6 0x99458e94010e224ea4393942b004a17a41c3830b0046005c5648575124624241a386f911e52b26492890d068e43ac47c430b8e221c9c2f4839506161c3a1cbc39703360d9254dc3db1755176e1ca86b90ead1556550936c8617066c388940104ca0f3418585db003a0fd42aa49718b3a1d6a336c66d0ea925be1ca935306c50c2e132819b061217549ea809f0b7216749ac81c100b20c2a426c4e909da2fa21e6d1dd079a0c2a3ccc14906311be611783168bd34fc43ab455586164fdc230402583361c1427c802523ba0f2c1858345872a4f741b1430b861211fc04c85b90b3a0382184c4d7099e0382132c309068a0c2c1328c110aaa0d141848265061630442f48b0d069a0d245ca93e116a117a69f785e88aab0bf4181932316190c2e57a830305fa0c2c1848345278a2c1227ecb2115910c2e1848265068a3022184c4fd0df21c1c18490e715350c2618485550df20c0c13293de86131be417e855506120c0c9fd9362861309942aa86f90e1a13f44b7897106160c2442693c68aab1e6487385548f331be43838a9b0f321be418182fd157715cc56948618da6461a3ccc2650df21e64386830b0612218254dc38721ba4fb4a11875690c315cc9e3896912ce2136430803307c24efa37ccb9115ea1be45cc826518262f4c5a946f98bd2439c37c8af50bd22e645c88bd31536084c1a4884d0c8e2d549a493d0909b2d042f2853b0e4b0504a0446f98bd2439c5c88af504ca2aec10985e9180e3004276884d16ae1c9437c484d97a62e6237cc5c305ea1be49e3884d2692380c60a864917912e665c88af504ca4f249ef4b978ba64b7a57ecafd0a8e2b825c8d3fb0bd22bd413293ef27924fd25c7c3e10a152e1e02d83f3170300c41174af58ae64fec9e48af51c9a2b4a57ac573170243241c38af506c52e069e48e4d170209945814b8184ca2c2a50eca37069628725beca330696286257ac36107592b5656a8b72953f1ce487b45e9868a13f43cc85e9283e2c3454f834917a62d4254fc4fd068a17a43cc941f264a2c322f4c34509fa17a23ccc4fd04ca0d14608857b17ed13f627e855516fa2a7c57a8799271a15d499993ac95eb1554a0f8a9f16fa4d0c1a693ac953f2df427e8555153e1e6457a938d27351e661c390dd03361e6254fc55516fa2de4a0f8a9e96ff191c14dc29b20c12df62aa826527622fd25a6cdc1161d15562bd855495a72b4c1a6936095a74d9c5694b198d62242c37882610ddd2b569bd8aee959f2c0c5854ac1981e34a45ee455589fa099456a941f15824e34a1d83490aa92b065678731279e2b02567c39315832b3c1a5936f15812b3e58c8ace96970a9494a4b1f81ee1b44155918695ab0994a054ac78d1a1212550c393279d1d8e2ba8b4689fb4feca0f876304ca4c9c55084fd069a4f24132941f0ec64c9c5508ac709fb09946098abb18022c3c10984fd27922d5a27ec2f50e4a13f2550d327173a2a845cc8b8715aa084c957871d0bca18f43238b97173612041c98b1f05ea13f254fc34d15e91d8e2bd87628fdf1adc2d2476384ca507c3b1940b27920d349b2476397062dd45678a9f16fe4abc38e82130bca18f43238b7d170212041c98b188bcb1cfc83c8e0284cb43b49de826489fb170c2738763108e1fbc2f284fd06252c76016939c84cb43f41324b078ec6211c7014a5b94b615dc5394a979a0a50dc2d2426584ca4ea48758a97275a15d49bb4a97952e2bd254cc09f03812a5e59c834716f11d0e108831a8aab15ec1c2429b9c061f8442742658e220d142aa874b0d1a099486e8387033643849de94310d321d0ca1d829b0dab15ec5f8429b853617a62bd943c8537139426186490daa21bc2bd829b1092084c7018bee89cb15ec2b98bae84cb1554388874b0d1a4ea41a290eb0bd213941329329173d09961328573068e2d32272c3450e224ea42aa874b21d617a42728a97068e4f0a54bc573171d139613284e50ae60d1c54c44e584260b3c2b9935f098619245a586d884cb15ec2b98b91163a2ddc2e182f521ce05042b18265170a1424423872509ca1d8a2f4c68d0bd215cc58445e9960a50e42f48573152d17a678b857b0ae62bcc56f8b07098617a41324b4b90de21247018b4aa87715eca1d543d8ae62fb2a1dc57315e550e62b98ad2a86f43842588d04a86b12a42d253cd89563b84230529780d64a5a48bc03109f115561a293cd070e4ef45e887110aaa1d2c48b8696a8630e1c3cc53cd8ae615f49d49431279a2db2a19c63f1cd950c62b9857d285f43ac574535f868e2c9a132c56304ca4d7c3a3542ba7560da4016942aa85b02bc20e542b806213e41065429868e28e2a13c0dd09b9372e1ff904089eb13d483f47999b961e6413894258402429a3ccc0df058a1e62a11c19b09621692a10c4f526d5507e17e8e4ca83b13d438753e3859e1b5a9d4c39327510d161a287af17a14dde9f18b8c97c34ddc5f050dd870e43729bbc57b0afa2f5a5f0cbf50b022f829a7c4a908b54c3e2e485fa97b31a2c9bb4bd197b22f42746c5e3269d2fae00e803107e12f4e74690d10e664c3a5e8cbd30afa15cc5e84bd397a615dc5f54f218e261724790541b974615f45d8541987c617f24fcc9f9069627eaa0bc349164950565ab85491655504e1a48a18a8230d2450f5399a8222de297cd2f915ca2c3c2a48af8a5f3) (ReplayFast.packedGroup 6 0x50562e984110c65503e1c583aca81b12a422c540ba0de141aa02c3890751500602d8ff6a47703dc91d51f780ba47da9fbc61d21154fd61158d9b21794fc60ff8248a29f040403281e3229d4fbe1e290c51ea6174420e53e1810e0b0407053df89260ee4202420f84e609bc1078678a7bb046498c53d3839a055a95ec1d525794f169408cf902a92c4e08085b3162524962e5867a91371ab43784897912e46b49e24897912e4f4c466834d0692226c2b98924a7ab1ab433d489ba3564ef444d53d3a35a019c032856703054ef603380652779225e466806700ca4ebc2bf93bd112d4f3e0778070a79315fc44953c5919a15cc4b353c3893607e49c653bd828205ea453c57b0afe229a486c3491219464607681ed232201c29ddc4252049226e2bf889aa75f23342bd88f2a3771ccc8dd53ad8d324e2a9d4c51b0fa54e7632e868525814e6e162820d232d4e663148b0aa5bf43bc1184eff85563bfa696c1cf1a59478e19391e293b71a0c96f49d593b62752113c695044d2596348896499af039c66b472b8e5a1caa8cac2b72329482e030920aa0930204824524780be491a972c32325c9447e154878f0fd6447a9c6c6090ffe46029c1c437007a01c28d1c7cb0eea01bc002823a8fa7468c21590b110ee004400187d2a6ff01f47f5537b89aa1aac22d537785be0b6407046c78e5e1b1c3ab536f86b23f3c1c7838d094a038408183b0a6db0ea43e8875aa6d3242c35884810ca209843785367963212029b2c12502f54d8e3a985b8a6c308442f346b78ac214222b8c6b70ae14d7e1c7838d01c14d6e1c68757057e0eba9acc5610b6d4d4e33d907b0c6d4d0e041808909092fd680b8d3317ea35329a0cb1d16a92aee55d9332a6731c14383812281f303e40544f318b9a0f942fb4aa195423f4c1d38f3096d72dac5b6858116ed4cce9ef9362a65b1c2c381833ea65344dc3b85327837206140bd855b1ddd4c9601f81c9011d2e9e313870e9573506c2bd8581174d07960f28ab895eb0fb457a46b5a63a18bc35586b504ed0d9e019819d06cd4c8e39c941c96df4eec1a68b6e826f08a409b5321845607fc54f531197362bca982c25905051e663cc85410a9a2d825b5c57516d54ba61f284f10a154b7e355867a9e2f080478b52d7810a021c1b44ff781123fda957c13f03814a560f183648e4b1c94a02512b81be44aa93cc2b904dd499e0649426a37b036c8de512b819a0b9a875c04325ad404e0ed91029a7f00b469f4ff7877e00ca78bc0df04dd37060ab8009108936c608481569a7712bc29c4d2b8cce0972690c3cb08b130560a6850b18271c3418c4c11828223962b0850c83cb503c2a781e489eb1c4c472871316aa13d254ec27b1539303e0b48a9f12ee3036163824a981712b420b4c098a363faa603d10303753006a068a3291cb0bec4724bff9a563f6c2128fe297eb108c69d4bf189ee048a426c84d26222fca2a5c57b149507965928b290a962caa0cdc19b072205940f24137a0fe2d0409b4bef8e6e2c743874b9d942a0d2c52a4b83973a2e0a5f3c66722552f4e517834d13f9216642c866a973b15ec5ce4b9b8af62e4a5cccb0314692e4e5df8a00972304743874137826e0c625aac73926812d4e4f2834d13cd2d0617f830100652bd61f28af4963b0c1458e4b2180aa499a58ec30700652c4e25184dc96170b241254b09836e0612583c06124f12c0e1a68a0295eb053432b831b05fe00ca579c96f140d2b9e39c84f7060e1c3a567cff720260e947b04ac9827e0c72560cd8b0acd2ae6a0a8b3c8a932ae45b48b830a922e7255cd3990a9a152c5b24aa187420e8c7914a9b861a1c3a513c063260927e618e8914822b045408b870e92df4dfc51c493f83fa011a491c0e1012e256248ac7bf144e28423dfcbe713f10e0e1c187be88ab120c690845521491e665af854716e91c9639a862e802f1e6400b93c921ce1c92484c915162521c610989f690a71c1c871479984ca158400b46f9877a106236bc64b0c8e294a00bd3fb002d18ee2ba8581165d005e36b863b06060bf433680168daf005c31d82fd06064da231dc0170c764f24726866d8aea2b4a31dd3c9002e39349b4460d8aea2c222aac7370c5d13a627484e717090f761ee8a9a872b166c4854017802e0e542aa45e98ab641322f1c575161515569fd830305fa15549c1857516051556585857515f10f362f18ae6872b0994383872a86431a6c9964017802e0c841ca830a86430c8400b43958ab20992190d40104ca166c1cb896f0ab20c8499c82652802166c1cb896f06b20e1c9ba855906420e542ba8ace872b09941ac8559070e3f3c34c84630e2e15d45608b9315722f1416793210c924ba2190c957061216e2012c5c304260bd45834017802e0094185c30b0aea4d6a185d3af17e500961cb940125821a5c0128387075e1b7c870402584ca1c9c96086970bb600942ba8577127e19b46d885650b7900969d480250b022db45978347285d00969d48b7727a643ac5794017802e4fec012857517060c843998b3d068e0c2a190cb830aaa0c2e7268af8804b118c5c98c0d17e62ae45ff85c309ce009437d87190e661cbc5608b4f18160b3c31d869b0dae21bc438887910a60c84306402592ce0e5c1328b1d28022a845818b0b0e2e1e64a1580250bd21c3c1ca83cd27aa080c09f831a802f)) (q (ReplayFast.packedGroup 6 0x49cc6498caf18e2013c6218ca908d64f122d0c533024a1c442d094d3024e191c0e08a71156305a44bed27302f5191e38889908b4314cc1a3839f0e221c5438b8b45270a485c2bd8b568a671c4438b853316021c5c3889217161e1c5438887170af62be2299c5330b421c5c1d88b028b431c4c38b8a090a661d2438b85a10c72192c32386f715c516861d881250e261c443a48717122a05a40bd94c124e6533465a81c1054231544be8ca08a6714cc1a5839f024a1c4c37d87010e221c5438b8a03122a2e4c50490f702d20aec0bd80ff24e6425c4fe82e7009e0f6c13c8c79192e344462445338e2e168455894a113f60eb409287170a66076c0dd9273035625fa299c3ad057a03fc03286fb0dfe2bec75b80e10eaa34ec257853295f7019438086ff1b16425c00e8019181e104c0704ab18b4216e409287110e2a06140bd85670e2e149c55889fd0e261c5c568c64b14112ac62dc871715a22b845588c9e95a323dc558c6fb11ea1d5247bcc39298a340247ac7130e2231ea2d0c12511ea16840c288f18a4605ea2d0c7010e221c5c2d083ad12a624522d0c0ff00ca1c5c15e81e311ee23c42d080e091ef03fc0328ab102d223da558c0ff024a1d2438b817f0ab649cc84b81c1009e121c558499f864e47d247bc3870b42531c9af48f5824a1c5c56883ad11ee05fc47a817a91ef1c5c09288f70376267c2bc8afa91ef0e2c77748f583c60af438b88f511ee1c4438a80ff01c216742b354d78b722b02a6ac5ad039607ca5c1c715170546e68dc886aa9a71c4438a8a6ca9a31c4452a54bb887a110c2188ce3297633b2a67c66d2709533638986fb0e021c443a48717122a197c33190f70c2e1bcaa65c42b195553263f1881d0d4d34ee06c86fb0dfe3bf469d54c78e923e3c02254c5885633c2a61c7110e2a159aa5aca71069a28d2581cb0315a1528638b8a0298f71b8c3314ab3956631ec63c80f10fb1504e31b865ea6571bec3ab52f98e221c54536871528261c5438b8a009d6f1c0401480870032020c96b8ecd008931de38887150e2e4cac5784ab398fe1bb463b4a7f83f208f24f1c7110e2e245227dc53b024a13ec0c249cb956629fa4e4c291045913ee09284fb0a7605fc38887150e2e52d475b854325f205a40f2834914d913eea50853b024a13ec93981c1139216f48828c9719d213ec29d81250e261c443a4871724e6530433181c1139216f488286ed1952530c624497d836625f24e4c7110e2a1c5c97c81271396278c2a689c8a98706cc150897ca9831c5c389804d04620804116874924e6494c14e54bf8dda198aa5ec71514c944769bb83ae8bc344742f054bb80b652b24e4cbb1024e2722a5cc76f00dd52d638887150e2e4e140b494b517d12036408880ca96f03c49c154b58e2a1e6438b94b5069a153457854b58e2a1c5c3cc834d15b952ce2d0869ea963136c2de54af8e261bf438a8749010e0064015808301120314069867f07ea24b426e54ad8e261c5492054ab81ba1d2425190a2a94f03840ee81baa94b059c0be54a18a765284a53854d294a528438b94a993fa049c4c254a78e2214eca5087171422049c4c894a5824a528e0e092730309528638987110e2a299c536864b148d444607b9110a93f1a242e8867aa93b09ac136822ea9371aec33d54978c6e525c196870e8537096414d510b858e442c1248209062d5266290906aa92f0b1c897549587961182a49c115006552461068270a91f1aec31652c7803a4b1a056c0510159523634982252455522e1f38506a6834d0401953698d62194434593690ddd168e39885a30eb1522625884a90fc94a560ee92948c871cbc35d862e8643190c19051dba3b6477aa43c4ef0e7205a429b538ba7160984870480f876e113c40783de81f3012407c5485851a0ba247ec4ef11f922ae455854d276d520e828855300b2141a4edc5d113b5520637192f08bff1a442ff547f89aa11f2a3ec6ab0fc951ee1919479856608faa3bc1ff066651d61638248a627126c9895473858a09daa38c4a1083551be9af8758987f181c3048e56835706ac64381b3187d06ae0d881ab18813adea078eb6a8db0404a35d081271b007c84b504d89364132940cd611ab2358c24d81f9209b0ed4210938c950f2a1c3244eb78b7a040475b8bcd8036425a438ca8d10e22842543cbcd151619045434eb78b6e078482681708c9329545468649152907d607381b325023adc0fa5469807601c2a33c02b07e5347601b80411a395196342874aa8c7083413754618952450aa2fc6170495517610690bca3b7476c16854598e9611d4a2c545b8f7207caa2ccfb30206137aa2bc0c901ba137aa2ac11d02e14fae24f93eaa8a700bc00d86870d0a0fcaa28c3330751513e248849b1bb5444615591111dfd51366ae8d5723e6356a3cfcd5f1aa2354c6ac879f1ab5512e07f83b0a3eb071c8fa911aa89301fc152827b2225511e15282d6a88b07e411d5443809a08c411586930bed4b4607a92d0a883081c1608248a87f03fc15d82eea87b129c1e2841ca8770bec02b8318a86f040c84b54319a8e101ca17c00d002645c2492c68512494dbe24e86a8959b0b241274abf959a2c5c1a68abe959b0d2c1a48acc8b37166c9b785baa85705a40c15415a82a2c7454f542789161322a11c05b04655076122822aa8372d0401981330631) (q (ReplayFast.packedGroup 6 0xcfc238808305160a441308cd1196a3284685807f0562127486145df8942149c0b28415005621ea238c19b087a315407282e10e2e278c18f809b1a02109467884a1250e00f403687130df61c0417182db0d1e254419f8471053e2efc4b19081129621ea238d22103b6475c648419b81361bf437d870105c21a3c0cd8d011872278c37294c124e61e5c316829f19e240342108d0702ee0d020cdc7110e2e0b8448a84390846026c37e86fb0e021a3c0cd8ced185e33bc37294c124e605dc3168341201a0a7a0cdc31f0872228c04d86fd0e221c5438b82db0d1e1e5c6198c350dca21ec250847102ca252c8358567082a19e42d98031005e007c5df827703364d940a88c1c88e330ec38986fd05160a44614867b184a177c2388c310cce2a22238c47126e5316604d893324e60a441458cc7195230b46718ce900fe1b942228ceb19ca0ac4293852115ee339c24e90c3192d2efe018801f1d9900de01b80e50e261c545c6c3ef08c621ac938877e95ef31e4a56805926ca31624c6c31f1229255685887750f2e026c222898d12aa0a444998ca9007601bc0768c96931b42c44b6c77512c3039480f49558dfa1bec17182db0d1e09e46248c4f18a24234a5686e50c5e016c4a2829e9297070c287879712a2056c4a58c55087a306a4a8cc1f087a320a4a5c0430f2e1c4c38887150e2e0b8413c879d0efa252c1eb83d917ee2efc57b494b812621ac0738c22928f1e8c420879d0efa037434782790d96118c2438485012621ac3728e23078a02cc05a8c3b0c021a8c3328460928b510418f820703864d944a2850f0ab64b3c231894b295a016460e8c3d128e31624a5cc49185a31e44a3c86b19f2056a4a2c4a10dfa1c4438a871725ba41ac2b3841518c619e42d9802f003e09dc0cd81508f2f026c37e86fb05c60b6c3478279298249cc84b804b053e006400f804f0f2e338c6248c630dca21ec097908102ce18bc63c9441063e344464b479784f20b6c04d82e3212e012c347927329820a7c00c801f1256007437d87010e221c5c17084390f2e1bbc67e9399128305dc49bc34112291e5e84b801f0032012c93986fd0df61b9443d812f2102070c0b3862f28820c7c04a8c5118d232046888c9c812b425c00f90810a1e00d400d804b24e6530438986fb0e02156c19f81c1259e3eb4231809518be30f462e8c5b0bbe06b44c640958e2e06ac3cb877f012a310c188897e8f2f1e5c8ae8db118e2063c636492ba4e61bf437d8d0118aa31ac372887b025e42040b3862f1906510418f8d111941026e171868f096a1bbc04d8435083e10dc6788c39212e012c00f8c6b024e143c9eb409b813649cc495893319d2110c616493380aa52b2495c4b511ee10a42218c2e81371a3c25a86ef0e261c0438a871705c60b6c49583ef11b2120c14f867524b20efc255922107ea007404d82768d6b19d437e86fb0e021c5c03584af077a52b40708401003a1ad404dd295013524ae38b8ce91892110c61694c1212e32a40258c970382318c18881b312fd2366389871507de016c46c4927896a121c6248cdf26e621ac2338ce092430ac47b5491d9e86491c008840492330da40ed8362920f047c0cf46dd93f61b7451d48e38856107c69a48d987ea0efc24148cb8e520fba45cc34d1171228e45188cb25fa228c46c8639120e238c2e486b10e5e48d431648e391c62e3432288cb0aee252a483c94511c72e3432288a311b2232c31c8e0911c615cc4b648e38d6249f246ccb8d119e192c45192fd119522be0a690289147241c45788a312aa15d446548af9146232c5c6864d128d228e45789011142428445148af971a193446c44498892238a454c9330af624da44ac083010a06e444a88b71b264be2450c69112c11126450892b124e248448c808d84b202240418087010a02346da8d890892063448e48a5914a160c2c2857f128238244a848a5915216042bd88a51c1222ba97ec5770ae624c47048936a5f3234c4e488ce92c30f9c9a149478aea24ca4a2c961128e15cc4a249618aee15f44b04963803200a411848b192c615e44584907919e241c5c6527d8e261a2c3778fb30de148d6069802b0d623f3c20a48598e0e1c2c31647dba60a096442c87daa02b18e42189014a1ef1c1c97e4fe19aae177c6b04de9818a3f826c5c30325ad34ee0d681ee8a0b14141fa4c9fa2ea101a5c6c63923e223725c5c087010a37a25c2c883246a44525c1c72f0ba2523a473c69111cd2de6018802f06192d5e34885f6966b0f9c93e89649607192c38e8b0293772de42bf89ba96074edc44f4b018c9622aa57dd3950afe15e45c649c9810e02241e948f181f6029a10fc5cf043e25922d0d0a71b36015ca4e45338a8a13ea093c533062216841a4834d1392049c57d871516ea503c59a46478c6e41ac33c4127939214cc2d0834d06920c4427d81270c8e23c42ba8b8491e313ec29983110b420d244e481270c8e503c2ba8b3e8c8f049490b8647130223c450f49c98a6616841a681250e2a0ec45df8a35024e2ac40e089828b431c442d089c907622e2c90b8b8295631c4438b8ab11229272629983110e221c544e48be915f7191c97c49c98a66049c18884fb024a1c4453892170e22264454288f1838227246498cb1195e16b4659927311e1272638987171391191e18f812502d205ec07f94c1212e) (ReplayFast.packedGroup 6 0x117401883b31956276c125848d080e181c651411184f20b8416d815f08e200f41e8868f0d96121c0888c4f188610dc1448bbf00e21de4419888f18a616fc258879708b231323cbc465284d16fe37e8c570cf612449a784c908ca3132088c09b0e261c4413c86cb022200dc21b84250cbe1b8c6578d0319da18041448ccd13b60ac49b985bf19e9044601e8797022232ba3cbc03d0e2a1c5c038887f0ee206a40d9877d1dae13846334471807a324c64d91a9086e3104088c11109c1057e37686e50dfa1bec347815f0c5e18b403484a10336033c9b3415f8dda00dc37282db02be401c1258cb5196e00c40978cab0c06293a0afc15f0dda00dc37282db05c211c48d48289177e04bc3cb8ce913c634346618cd119e20c7c1da849b111218243ff47978f2e293a2dfc3b708d22f9a238ccb5196e328c3028a4e82bf1c4c38a815f07dd066e389871705c61a3c42e92210106258c14f415f8dda00dc347827908c611dc2388289206a310a088d2a90efd026e0cd82db005a1bec380815f02220b8438b8711122a0d041258601063e044c04d8713260e00bc00d87150d1e1b2c4aa887d0b7e00ec4a383f5151210dc5604a89991a475c63c45bf8e261c546388c89195e32ac89f848d08561f643d28ca91066471c2df495585c21bb401b89478e2e2f4ca68419b82be044417087170e22245418f811301361c4c98380f101da31bc6438c9b192644fc376803b216200dc3ba807482bf026c036819b02be05ea43ed3990c3a1bba0cdc7170e220b844a387170e264c1c04d895505b60084013885d10fa2a24017801b0d96066c65784890e261bec38887150dfe0fd4654843727061de441984c9099a11942d38cad0ace12a4253853883371c0437f812305c2041c389809b12aa0b6c010802710ba21f45448489005e006c01686fb0e221c54171868f0d9600ec57b83f5156600dc0cd86ef00e212bc3bc8539106648342b34ab389121c4c38882cd0dc6197c5598c5918b71dbc8ef4c598e221c4c32f860109121bec8a5881d18b2316c63584ad0d3d31ae30086fd0df61b2c9da831f223602f43534c5b8c0233ac66287d90c3a33ca62cd1392296176453f918522fa0c7c66e8edb19a52ace3008c8518f22acc9c1861d0ede31cc89c918495ef026c4aa82db0042009c42e887d151200bc00d8c7f15ee1dbc244805d0e261c4438a83f519c6402c68086e30cbe340c30087d919da129c256861d19ea33fc65f81d5056a3f0a57bd1df01352b062128cec951303c40768c9a90fb008401386fb0e221c5437f887b247a134c43e856692ab026c03682e112a92a16388871509a6150a4aac7170e22251c0c049518b622bca04dc01b05c6425c04d45458e221514a5e85411509151638887150a7a151453649378df61c043888717126d252e388871719fa23bc579494782c224523cbc7970c0a181c6794797998a180c65d409b813630cc37680370f2d25164a38c1a8f2f1bb461c87170e264c1c612801b005e1c541fa86b5a01230b204dc2e10036278c0b08c1f063e1c5c3899307184a041c01787110e2a308c35a809b07ea197c37181c7223630b43008c3b0f46107c88c8c2f0c3a309c15a81f904811ad661180f505c2278c18f82e3020e0b6c36587970222044c0988c1f1842073488d87a510661ad461b8131128a044407a8021004e1bec38087110e2e132424480e103c60cfc48a4945805e006c389871508c60fdc0538c2d08d6306a3cbcc2301ea12d438b8713260e309417082e3003600bc01080270e2a0b6c34786cb0f2e066c3718c3b0922251441584c908c60fdc616846508d630c460d84a9294e029a4a2cc3b183a00bc37e827922fe1df466b8c1b051619ec61482b103f6097433390a518611e5e61184b50b7230dc2d687110e2e2bca35ac48f005e006c3898715111e132423180a707ee31042358c968337008401387010dfe428c0f081dd024505bea548a46806f0b8c04d819b006e05bc6808ce319da10c43578c3282df0b840cd803713c61bf437d87010d1e1b94316816f19d2337c216843119ca30b4939817707220d020b7c03705c2278c389871505c60b6c92c83ef220a134426a816e88e31c4c38a829f177e4cea1c8d00d200e0a7a0b7c39108e205bc92f4471987233c42178d0687231c0438887150dfe159c56094af04c2254a0b7c6fb0e021c4438a86ff1146111421880e119de05945608261067d00de388871705c205bc01b891482df0e4445187970336026c389871505c60b6c34786ef1866338ca5d83ef12660a7c35a8482806f0e440cd87130dfa1c4434786e5006e0a2c4998c590cf6331c675906b19c2199c544864b152500de16d8391114621ec372879703361bf437d82e30d1e09e401b8c2d295a423496e816900b60164317829f128a529201bc2db0722228c43d831f033605bc96e8c49006e11c20b7c39103860c7c3cb819b0a1e05bc57b895502b500de1c882db114621ec250879703360b8c13c858d03b62bdc4aa8037227e3232238c6e526550e463cb819b01361c4c37e871505b60b84347827919d2340461c89e307de52b449986e500ba118c236801d003200d402d8c551a1a33ec33c887b053e039424b8277038645041c882b719b5066e0cd843d013634043728d0d084a33c417089e3250e10ec683806d0df61c0416d85df12a2)))) (q (q (ReplayFast.packedGroup 6 0x25401b80690df61c0417182db0d1e0cfc84b801d0092092c43e829f0a72078c0cd948907264c7229cc7110e2a1bfca6b4533809a049a04ac51d024a00e416d82e104f205dc4f181750666307461583a30392025461291a9024e306c01a9290812b1c5c18889fa806f147409280390dfa1bec16d82e10dda1b9401b80950c5a093c0bb8333187230ec6178c2b0c0604461d18a3c812b177c4f140378a3a049429980690942066c171803722d216fc093403780d212840cd81c3019e1bb401b84b500720b8c16d868f04f214e400e801f049216fc882804902f2070414f892b012a04422dfc01f2102143c01a81c300720b8c60f817b0ab6056c0288059128a4b3a29cc713286e52b461c86b5184914ce37680370dca049403480390dfa1bec38086ff05c60b6c347862d0722092c1278083003a0cfc1308539212e30e461d8c1f185e30dc301851b1779147609282e30a3a16fc29985450fe61b94376806901361bf416d82e113c6341c0b288a3033621ec9588f048b7f16f4092806905c216fc3f989e306661e9a3f9c7110e2a07940b485428f4f16f428e82e10d96278c66c8cfd129605940e480f50336122425684b1095233bc3758d0919ee018c67282b70102119420f91fa8b7f147429ec2e30a673dec0bf451d8a3a060a27dd081003e50da093c7130e2e07fc1184125824a0b8401c8c27024e330437d87010e221c5c48a834102e61514630833d89f62bca093c6fb0e021c4438b8940824b1c4c37e86fb0e021c4417182e1024a019c09389e302ca05a40cd80d30a3a0cf4a6184d30b7252ac2568efd2825147603382e10072278c0b2819b02d21c4438b8c350a8a2a144a88c32824f049403387110e2e0b840b981770a8a049c634891515e605940b485b103362a146334127824a1a3c17082e302ee151403381530e221c5c48a8af302ca05a40cd84fb0a3a049ca5a86ed006e2b7228ec0d30df61c5438b853317261c74273869f0b0e52ac28e8639106e221a299c0d30e261bf437d87110e2a15c434f8d09094612a425686eb08fa33bc9aa8ce50c122f9460b44fb8e221c5427d85330a7a29b22a2c0670b7a16dc26981e1033511c60e3851502b5085624685b1084e13320cbc01f082d04ae0849154824b0b8449b40e58b3a1a7a01cc12b01ca020c37d87010e221c5c17182e1122a251c01b86ed0b7a16e401c8175067e0d040f1859d242900e609582e1128e00dc37685b90e2e1c4448a803900da05ec633806702ca10ac0cd84ad18c900e609580e5051600e403687130dfa1c4438a871705c21a3c09281850ab6251c1888037141228445008a030c721b8c38e867b11562832095c0e500da026c38887150e2e0b840958151030a2ac42b3412b85c21c5c3888915063e00e4072828b007601b413c81a9014604ac0cb817b036e11c40fd8215190e31bc89f91d7216203c43ba8c9b00ea1bb401b421580761c4438a92b90ee21ef410a85bf18da07142a245bf8e221c540e38545a2a60d345f04471991631d464a80ed23ad065e388871502d2159a095c1a905c21c5c3888af300722454072828b010600ec036870105b62c240c1836900ce05940b4819b08e232746678545032e33f466c86e5247a04aa2a2c31f0df603c4477806f096212b43b791390eae0ccc6608d09111233ba238c7110a8a52d463b43f7893a21120b7d3a71411039607282e1128d039601c803b0e261c4438a8279006e1bb4371865f0c020fdc6278d0301ca05bc65f861d19da10945c68ce282df03940b7445da272316a1fbc7110e2600dc32f86e3007203c421583f723be10ac21b87130e2a09e43b8877d10d6118c23383ef19c2423c66f43f78c02315c625861d188a05be8ef91212309057e907886c82230444631415180a20542088c7150e2e05ba050c4650f2e199c415881f089d00e616d82e1007203b40728c932352310201cc7130e221a3c0af80a1007200dc371865f02220a446548caf1266532a088c05d0e261c5413c8111195232bc65b83ef088210ac2318483196232aca4c861d248232cc65182b5188600d497081cb1925044637e82790512236433d8ce3090e331c675842b0562337c493861d26e61dec65c8ce1233207f469540398142057c389871505b60b8413c8039195e338c8d4828900b6313c5df91ed206900e6050815f01361c5438b82790222117401c8c97189221fc0d481b31dae318a01cc289177e1c4c38a868f04f2016c1fb8463090600e481a8c4080731c4c38b805b046207fc0fb80230e2a0a245df83f708c6026c13c86cb08e23b5c81a8c47188a30f4156803900e21dbc3bc9199106609744478665214a314a238c7130e2a2efc1fb846304f206a40de887f08e24a0c41644718d96223c2648c53091207740cd445d8e2a1c5c6498ca9188621fc0d481b318be01640a8411181421c4c38a82911952015470280a1052232a402a809b0e261c5438b86cb195a0444038803918be054405183ee8223122c38987150ef220cc264846307dd02860af82db05c209e436583d1007a11c40888291195e10dc038918f0ef220b405087971959028614880710ede1e9c657828b194a026c38a871705b61a3c365881b1066223c65984a908ba118c90280a10992054498c849118be322465b87f30ea60d5c653445d8dfa11742df867b0dc632d22dfc459211e) (q (ReplayFast.packedGroup 6 0x317604081cb01da01847e1878f0ede44648a447a9894a0b2c18f808901c2040c6ae82a711b218043038d6d0dc24bc43648d5b0cca22643d44c598932126c6158d6a988b05a461e8c591ace31146af832f066e316c6b1849b10ae0b2c6b74c5b815e420262cc169091a122c62bcd6318a741ac6b24c45988a31360808184988b31140c24c47847244849174c459aaa05a40b0816500ce0c7c05f8489074651ac6b184930932126c6b28d6b1ade022407082c9058a0afc6ac8d5b1aba07f48c5925d0352310e98c8d5298830f148404c3ba3ba3cda611c069187a477c0378d57006a07fc01e803323ba3582261c0630916020407a8c23083e109c6b08d690dd6357460f8c33108a1ecc3f18be70986479a619c1c702ee3542611c0f500c6122c0408c331aba307c6119179186f071c0e28d511aa607049a54c3586663562619c4b5088e1bac23f8f871489308e8ba93df18462f965f28d6a9847122c1dc9175080e4f7c2878c230392071c0e28d5f1aa2354c77783331ab230c63048c2b8ea635ba613c5a70b49308e031808109160b341d39111145e35bc3a983a898431d4c6af4c1d810210a46b6841f1ac21bac6ae8c1f1aaa03d424680630396211460e4c1f85460a9415382ab1ab635646b7820728bd30766aa85ad0396107c6b086eb1aba03d460b4c1b854e123403180f7096212ac6b58d65010235540e585ad108a305e3d98be7874e07ca5f2c51b0a2235445f0c1771ad12efe6ae80f705561b4480682d3177b09ec6ad45398a7213325c6c1711aa12c260ff8d571582490a57bcd5b1aae357414c827b13e52b0661e801d0062082c1048ac1040e0844066810101fe357414c82071ab609ec6b48d671aaa16c40188c3d082a04942dd89f09583054420a8ab3819a425a42bc49910ae35aa558cd5f07420df2544d18907212a168418d649423003c11c4a03a42a4a024c6c0f100e1258e18f815892ab03dc36984cc8b7f09ec169458f8742511a29cc42b093621b48fe840b0a7235942c785bf1ad525468d290969297180c6b08fe108463c349d0864e928f4e7c84b494582ee343a4a0c31f07120e046aa92bb038e3d3c88d493780c21e448b888270026114a477c92b1ab6021c4778d0f073e0e9c6ae82bd01fe24dc6a9807d22ae45c419381f91aa2355c2c68289225524de07f82bd1256356c032808503b6038476d831f0e66455c0408d6509521a7c177492b80fe49a2477c06111de249c46c807f00fa0e7c18f8d5b1db6354a16dc1c30396071c6b582db1aa1249e8d187b9224a07b46a881a911b20c8c6af88ef00fe01f46ad8d5302323eb2477c84522e21dbc00292b891b308fc8ab9139000252e2443c53d0ffa359a29ec6d101ee126c443853d0c12126c8ba9193080e22ae0099180910f21fc68782b50c12109c6b481771aaa35441d383271dfe42fc11f487f81ee0ad443ec42b262521ae23693ea84e703cc0e5827290cb09ec4344857892612346b28d670112453a41bc46d1ac11a86302917d0f9e201c35086650cce1ffe8628d648d431b3c30282a70d4109ce3678605054e1ffc03f807d0016356c6a990c104760d8416182790f9e09cc40386650d451ffe153806122e21e3c8c381f703fa210413c8d5b0d463b4c85e866506ba4eaa3f9c841106101de000800b00ed1f26040848b00e51e9e8f18d508dff481c6a846b59aa607049ee45df987a1d2a2dfc48d0b7e219440e91751052101c91d83b508c651846b045bf85561b4424686a68a73003415586d101ee1234031879123f620cc29c45458c0610a436880f7091a151420391750a79151636880f7085212342a2853d905a14f22a2c3b51ac2004c00386d1055603dc2a282d304f2180c214848d231e464c42b80710476193c6878d590bba013c9278d5704f6356c86886650f922074414853c8a8b180c15586d1091a532229ed23b0a7315f4266453385ae14761d38d54867b0cf468781771ad2109c2108d67072344146b0433d83be10bc2158d691ace0b6e29184a325390a2e15b8491082a105c287852f0a4e18046b58d6903ae1a9c7df883910cd06de45186cd0d9e359c6ae82bd10f506ae30483b5093610320cdd1050cc61a4c90e4097812e07020c7c0e10ae21a7c25186f282a3149428f870e824b14a429690fe813732bc654846b18850256298870e8083010472384691acd010623584651ac900e6078916f0f2d00de01c8041006e308a024c65f0ddd0106388871705c2245402080370e221c5c1708049012a151462e833d1939025629e8049863e010401b809b0df61c04347817718de0d0419f853324e6324c62e829f03823eb464381ab227e4afc0c7404185c63dea01bc7110e2e0b844c68095009205ec17080390092025460f80371866278c092806901361bec38082e305b61a3c19f804103360e4412581510062122420b419b848a21f2020c6fb0e02025417080390092278c19f8c1f006e30cc092806901360b8c3478c2f091a05441c882450082015c64c4041824a0b8401c804913c61a3c1c88c1b006e30cc07a8095183e147403482db04f2309414f80410a72078c0cd84a9291230c498e846706c2024c61081ad242505460e380f50e2a1c5c041828b02a206dc61481a9184201fc086913f22aa457415887b7187607bc77e85ad186d012617087110e2e245409285330a3a) (ReplayFast.packedGroup 6 0xdb410881c702a60f44509896b265a33f49268d5d07520aa44fd85fd0d261a144f390d1177927ee6ae89fb1186084403186dd1476084c14c915b201a126c30b8d6e99fb0f441088d6d0bf6108c8044a13928e0ea45094cf9864a354267bd1691aad33d69c6908499d740746ab44bd897a056a673ce231ac9338621e8cdf882e0ef46b0428b906e137a07bcd6f0da2124407b86010546037c287828b1aa2017c0e98cdb1ab20b043118d5b1ffa337642086a30cce3d4c6b24cdb83a6017c1958cd922f246348c9800f04813366004800b23b1334e163853d1ab10a2e208828a999b01fc0fe91a0998b45a46874cc185460aec15e8d591abe07f41958cbf84821e848254cbb8da24cda432cd6f01be126c24b8d631aca104486285d11f09035e6a881cd1aa6180428781fd197e357c15e8d5d059635bc39a80df01ae034461e8537082232ec8628d650cce21946ab82030066047c85786a11ad932fe15181d306564b9c1204cbb8c02094c06b80d1187a199435f85d1293e2194492870f1aae2d049554cb98c0235a4151804f00b6343c6ab80f1088251a43b791391972356c16094451ab132e66ab860104a6328c6ac82bb1aba32de14c827b13d132ce36586d109c6359a656c1c7039220fe6a8864f8666357a22dc07f0c52358c03186171ada038c06680c90196031422d8d0f020231dc6b38d551aba123436982a504f6461c16987ed106630cc10a8d6888b707ec10886291ac6185c6b6860101c6033401d843100e234643b787710eee35948cc864f0f7a1fac6ae82a504f63c4c10b82d30cca3f8436983bf1ace11b422d464f8206359c327848d0922358c3148d6e8c9f35540818d6701c6032401d860100fe30f43278d631efa143c41f82af0562357c6b786210c4e2e446a88ca78a3632963a98d6a97230ccc0b8811b172120fe02e90c3108a35440e281c91aa6357c1998eee8c9f35540818d6701c6033401d805d00fe18a430e8d6f1ada0ac422190c3108a26346a881cb19261804108876f0eee44e441f8ca31ab218a430e8d6f1ada110c366864f07763f82651c1fb055a08ea64ec1031ace122c246848f092235946b18d6b1ade0f1429793d6993303fc6878d550206359c07180cb1932356464e8c9b0495327607180ff1a1e355464c8d590196328c6b18c9d0495328e6aa80ff1a1e071c03f805d0206359c071842b0fa6146ca348d6b0ede463c4228c61056230ac6af4c9d8062033420b4c9b987a122c246848f1aca358c6b58125287932660e382ad22492e36287851b1719325e0e58d5492f30b1c61e802d023e25e43878b550e6a09424bcc02f005a0b1c310825108021d4c4bc4c95a0e61dcc6b186010c2e102c2188d6c992714bc6b54c8d891e424a645c4911acd14b61b0931700d6078c2568f6701c630f42968d5d01fe343c64591251ab1322ea20900d0e6e0cb4311870e8a5b0d8498b84ad03c63d9c61e8c8b1aca41ac9a8852d220619dc86f4c8b99160d8498b84ad03c63d9c07182c300be30f4040848b0f22209c6468d69259214846b08f87082a0edc22780311923199413b4c8d81c6017c24580810f1a1ee41b080870b6244c40f981a9073e3eb498d8edb003600bc2e88bee9917017c7118c0b1dda35940178d691f5a06a48984c8988662912643c50f056a321c3fe93011aad321e3e590b1064e056a642c82d105245746e04c818c3a3c1420b4c7f818a425a63bc06501fe03821bcc31f06a60e4c6af83a306f131d6215842f1ace16cc6b447a98f5235ac6aa81cb2272317418f805d01c631d46af83331ab248bc3ba87790f7220cc63b8c79908a002c11c4c778396038c06680c9018e317c6b385ad03de16142634c75839642e462e8161063e017407180c9074631cc6358d5d0206359c2d68e3f03e531ce03e80b90002354c1ba919106a62d860d4819e8f5335ac5b085111ad2355489c8c5d00ba038c21583ff1ace040c6ae83a70f52357c1d488c318d52d866b58c5d00ba038c63a8b610856359c0818d5518e635740e58d6501023f0c63582a7186a357a63acd6b107a169c6aa81cb0b2d31ce5b08425085635848418d6696c305a462e8d550396038c06680c9018e289c6398d670206317c6ae8d59074e51445b04c738b5a2eea638c0e3245d31be036817b18ba05a40818d6701c6033463683bb1ac647f42158c6498db040c6b38d5501c603340648d611f0e4e0c21b87791066131c2d385ad0b4a35aa3d4c31f06661ea46ac8e1d047d31ae0e482a9108931a66ae806d020a061407180cb2572477c01a80051aae0b6c2f991a11ab207fc96f824898cf10c42038c65a46e48ba631c3331abe0b24198833918ba05840b28067063e30f404484ab01c2038c6aa8c631ab619d49e64c638746072403f82af0f1a44a440181a9234e0dd46a98353033d318603f82af22f131766228185188a343c05a80c1091205a418f8c5d1ace123424584911ac635946b783bb287a35843008629270635643b79139047d31766228d0f016a0304244816902ca315c6b18499253a35aa62bc31f187a0eeca3884151ac2180439b80af007a0cc48bd8d58988b05dc62247a98666356419b832f02d2059403381770ea635546878d6b0f52126424a8c568f5335ac0e580ed094a317c18f8c3d11b231743008d65285a1ea46b14c5f854e0ab46ae92251ab5))) (q (ReplayFast.packedGroup 6 0x5ac6ac863901ba388c85a860110ee358401e843d00e21dbc89c917d1ab6232c8625093841a09da465c5d10cea18ba43bd06b1c460f1406e80c908da499c26f937320a247fc2e888ca8dff037406480b50dfe35bc31a8d6b093212546b18d65078a21dc21e8e231ac211b4933937b09bd21de37f8d6f016a18d46b584991ac621dc916463582d635640e181e103c6354431a8d5e8dff02d4060816b1ab2070c24e8d6b03c2078c37f8d5e90ef44e48a580c102d63564849860122fa08ec11f8d5b001e43046a8832b1abe078c6aa8d6b10ee12542878c52a18303740f08d6b092a35941e290a18cea1182849d14b016a05ac6ac81c32126357c80c8d6b03c218d46a8509383be076c0f18d551aa23d3c6b58877092a143ca1e8d64a03312546734feb887a10c46b08d630c524232780c0f31aa91e4e36584e2872307840ee8d511e9e1e4a1bac1c303be076c0f18d511e9e40646b5425b854a09ec89d41af9ac242346b140ef81de0e8415491db06ea09e413d8d5b06a641ea0b5c1af02d6343c0b28fea82d705ac0d78d5501da01740f08d6b03b2354c0ef8d5f0386032406d806f0ede1ddc8c791990fd60e44124944103ee07fc6ad8d5724da318412d8d5d093a123c13c82eb1ade1b946b3439182ca06ba0b5c1af01b603540678c3d007600f46ab8d6103fe092c1248737066205ac61d41afa1420e440d78f011ac506be6b68feb063e35540d78d6f1aa2070c58487451aba03cc15586cf21260e9c0ad82d70fd61e8a780c3911fd60c7c6aa81af1ade35440e1849b1e021d146ae80f30556424c7c24f018192490a1c8cfeb035e35bc6a880c901b643046b183910c023c02860c0db1612428e30e824a835f06bc064801d212e428679b8d50a13700ec6ab50938a1e03248398d630a3635ac0f18d5f210b16bc67b507381ba032495090969fd7032406d895092831e9440d840a8723126c06486af1ac20c7c6aa8feb1ace1ff46ab89410722357a7f5c49b076a03d420f8feb080e357c40b81db03c642c47a792bd1ad506be06d824b0c2e4e640d78d62837342cc0ad41af81b609240b28d5120e6146c6b581dd1aa606e46aa8f370e8a3574a0283a7035e260a839c0db049205946a88d6d063e092c30081c302b61e94858881b0eea41cc687843100ea001c204507381b609240b28d6d01921d146aa8d5d280a0e9c3578a2f0846358281ac5971072205a80fc49b093a125c6b18d6b29323592805c51b081540261928d5e9fd7070c15b849b1f0a146c6b581dd1aa63d3c7d6c07d22a93e169238ee700fe00346ad840d0c0240327bec28905d53dae5aa84149e6f054c0bd4edb87763582766c05d056a1814723d1711c7f211400294b88d4301ac45180e11ece0b1c15e8d5b1ab21a846ae4e1d856a12243534e05a12e343a6dac2071ab607fc6ab850f006200a401182b11ade36d477e8d6b0a36358c3148dc1895e10726dac2b11ade0a946ae845b193136c60ef81708e7b228c6c98d5b018202cc15186390206485443d84a5093e358c6b78d650c060ee439e8c671a1d1cf610394410e7a1d126c9c2a5056235746b78103094a48523a2c0ff0576092c84b8d6d009a013c987804f1ac201347f0801f0c0235446aa8cad0576228c18f8c3d02fe293421a84231ace358c314887b2102188c6b7850f0a4205440ad8d6b065a1e8c6af88051082465239ed105057635b419c8745049650dc0268fe1261e474c546873d17c11d166b6820b03fe3f842fd81771ad21d1439e8a8c93cf0ccc4f3924d1acd279e3758d611aaa0ccc6af83a3195a0c7c6c9861d13ce107c6b14d938576491412549e78c02187430b8d631ade12341da82b7080e279c40b40f1891a00ec221898d0ef220cc0788d931ade1b349184d93891a12c46b5803b088626343ba87b901e235540e585ad03de16148b9444d832a16142264d8981e25352685c3a7244d342603483310e1e477408e906f09f1252e6b083b51295340e2d78d5f091a23bc6ac82c70c023c0430088ef1ab2355407a81c700c603fc6ae83a7289240346ad48ef9aaa03d403288ef0c0218243038d6f1ada130c6b28d0901fe357415383a7203a340c3e54d09895602241658efd01c235ac0ed851b1aa601f49458feb1ab60a9ca408d5c91df07e46aa80f5038e019411e87cb2162340c0ad911b11de0e9c28d8f4f056a35746b580851ade03fc77e4a138b5e357c6aa81c700ca04044a08d59036a1f2c3e790b1100e056c88d851b1e9e35ac0ee87530b66128c84d8d6f18be1b2c90141b583f204040329181203a460c11e8d6f05460a9c6ad8607094a35746b68f67071e06d24a0c2c7020235540e38de9220a425c8a78d61003a35ac1da824b0a361804947815a90bb4ab419a8c3d065a1c3c3758d61076a0c7c163885701fe35546f481c700ca130c20f8d65080e205c858815b2236250428d8f4f287e0b9c6b581dd095221722d7ca131ace018c6aa81c7091a03d467f8d59064a0e8c6818d0922ba1edc2d74d099aaa071c031815b2236146c0048f4f1ad61e3404281dd05520adc6ae8d6f01fe4942681cd5501ea071c3dc85af8b5e07ca67fc32503f20acc11c8cfd8f96464c8589179177b002488d4a13864a35541d181c7072235640fc82b304721f2c4f3c80306f90e464f3839093f707cc2bf81ec93cf04041928d550746) (q (ReplayFast.packedGroup 6 0x3546b3839100e635540da8d6b03c2078c0ee8d511abe354c7a782b3065601f48aa84bb017106d606a8d671aaa16b4247839102d6356403081c3036a35440ef81d91abe354c159807d0f1a1ee43e941b581aa359c24783511a1e35541c881b51ac605ac6ac80dd047a076c6af82b306561e6c300841b1c46143c6b280811dcd08f60b58d5906a2343c3fa82a71aba494c6ab81f91aa603546b38d550b5a123c0da8d630386037419392db0f461e9488c8843047a180420d8e230a1e35942b785928feb354c03e8f4f01aa359c247839102d635640e1832722a90d4603980d51ace0e440da8d6302d6356406e8441086e110c6b48d611ada422c1dd92c90c02185428785271ad635bc6a88877056a336c9bf8d5f03b6354a039c0d51ace01cc2458d65091e35ac0da8d6306a252646b4435182d6356406a8d6700e6123c6b581e31abe07846a8832b1aaa07747a783910b6202e61d191f480e703546b3839106a235540398d0f0172357c0ef8d5103c635ac2d681db1e9e354c0b58d59064e4b6c8fa87a3074e44646ae925314fe355a05cc0d51ace0e441a880731a1e02e46aa816b1ab201840e182b30f1a1ee43cd8d5103c235ac2d687d3874607ca3cdc16b1ab203546b38391056606d46b18cdb0a1e41ca05cc0d51ace0e440da8d6302d6356406e808100fa02e46b28d53078a07640ed8d511abe336c2ecc50f082901ce06a8d67072205ac6ac807300fa00040048d5303b2076c6a88d5f25ee1762039c0d51ace0e441a8816b1ab2070c03982b31abe077c0ed8d511aa648bc3b7914b25b51bfe2938d50872303d46aa43518c0235540da8d6301aa359c0b58d5901ba105c20d8e23077a143c6b2847f01023e1c0b38d512416357c0ed81e31aa635ac2b78ba4836b05ac6ac81b51aa2077c6af82b301aa359c6aa80f506a2343c215848d233603546b381b51aa2355407a81d91aa601f40e1816b1ab201840ef8d5f056607846b583511a1e10ac64686cb0c02181c6b68d050cc10d460da8d5102ee03546b381b51aa235540f08d6b0b5a35a42dd84270a22059c5dd41b581aa359c246816b1ab2070c6aa80f5036a146c6b581e303ba357c6a98f4f05660cac7d641b581aa359c6aa80f5091a06d46af81db1aa64dfc0b58d59054e35740da8d5f01aa359c6aa848d01ea1f4c687816b1ab2494c6ab832711dd06d606a8d671aaa123407a87d31a1e032484240d587220d446ae80d51a1e05ac6ac81b51aa2077c6af92e50c83494c6ab41b5836a18d60a9817e836b0e441a88d5d01aa343c0b58d5901ba03249298d5725ca07e46af81df1aa20c9c11c823d036a0ad43008d631ade106c37283f78ab6138a1c8cd5502d635640e187cb2162200c1c88d5125b60c9c6a981db1abe0acc1d1837c8723077c6af83f7072235a21fbc0d512890e463e587f707ee35b46aa816b1ab20c8c1d1879a86a3355407983f71ada05ac6ac81c301ba032431a84e30b4e0e4437f88cb1abe0e940f987b70fea0c8ca3d864106a1232e2d38d5501e605ac6ac81df03b635447a783a7133d1bfe6aa80f303861f2c3dc8be68c6b1b2c1c8c0d51a1e3554079816b1ab20a9c0e183a705ae1f9c3f4915d23261ee40f983911ad616ac6b481771aa20c9c508911a8723078c1c88d5e87ef35540b58d59187a18d46ae82a701e60fda31ac0c901b61bb4175907728ad0fde0b58d59119635ac43b863500fa00246a981d903b635446af83f706561bfa465c8cb03c23542465c1dd1aa6078c6af816b1ab20cac8db86ff8f421bfa43bc49910ee358a37fc16b1ab2035468787fd19d518d606a8d0f0ffa355c0b58d5900c2070c3c6878f2162446437f86351aa11bfe0b58d5903be357c191901c8c6b035468787fd1aae05ac6ac806103860fdc7a781db19fe357a1fbc16b1ab2070c68d40d582d635641fb8d5f03be076c6a88d5301aa42c496d40d581aa35b41fb8d5f03c635ac0ed8d5501da1bfc6b188771aa601f40b58d5900c2070c3ba91df1aae18d43c64877893a12546b788771ac918d60b58d5901b60ab415386348dff0fdc6af81db1aa601f46aa80ed03c635ac0ef8d511e9e03546b6816b1ab2070c06d84990a364a245838c092162357415687751ab6477c30f8d5687ef03546b6816b1ab2070c06e80c905661bfc6a881d903c2354c6b58d5500fa03b41fb8d5d0dda0e8c46587b303e6169c27148cb82d6356403081c31f8621146b2849d093235bc6b18877878a4b4a1fbc6ff1aa2355407681d91aa601f40f08d6b01aa35b40e180dd01920e9443b81f30b4e138c0b58d59056601840e186cb0dc222346b783f70fc521de37f8d511aaa03b40ec8d5300fa07846b5816b1ab20acc03081c30f661ee442291a30932180480c8d628dff05ac6ac82b30386355407691248c6b356c6ae861f8512473206ac0d50a2703b46aa43758dca138a06ac6ff02d635640e180d51ac6181c21894310566357c1ba9123245d035643b8d65010205ac6ac86351ad61bfc0e180dd01aa033c61e8ecd1ade144c6b488cb23aa477c0378d611aae00d400283bb077a423439a851f0c02187c387917123420f3c1568d5d1f1a356a465c08102d635643b7918f22963f046af81df03b6354496d8d528a2705ac6ac86351ad61114917876f231e452c7e08d5f03be076c6a88d530a263d3c9e94877878a) (ReplayFast.packedGroup 6 0x358c6b2808910f5267e15f857101c20bbc2588898928b35540718d5d00da04140e3831f059201cc1d3916b100a0de44a2911b21621dd491791df1fd6355c6b686171ff525160e3810700063d3c5b0915291df0abc6ad48cb8afe07ca40ac391187a4e0c6b091dd00e210ac22184411ac635b46b492ad0c3a054420c47f589220adc8bc47d580c20e441919183232631843e9c1c91aa91e6e9628d688c3f0ae430f419b895e01cc15f8c77003201e20c9cd5903f2358c8c087cf2326446440d819317ca35646b181f923021f2c858919309360ad40308d550222359c1c8819b1ad205dc6198d5122f20c9c5de419b872235646b181f923021f3c4198d552502085436886eb1ab9064e24d82b50c1201846aa81ab081a102c6b0800d009e064c6b581111ace0e44213878f186635a20c9cd550396064c8bc40ab9aaa040c0888d6b039601cc0328de90f2635bc24e9097003e1bac6b087fd1aae1bb4300819b1ab207e415a879b1ac6128484484150b4e143c11d80ab0f951e6e0888d6b209a46046b487cf02ee206c6a8851b0355066e0398065020637a43c98d6f022235ac24e9097003e1ff46ab86ed1d72186c4a38c8103360c7c4f38d6321c6284c6a84793857e467a36dcc611ab512f63e7913910361dbc203800700e9057e64b842b0722126c03182b100fe21143b7815f0db618246ac900709791b6e03f82b10936018c1c8881482bf018c1c88791103621143b7842b0c02057a31ac39f072235540e591271b1114b615d82eb091a12a40238d6523fa2064420852d1ab60ac433386a88a5b12a46b291fd10361de42158391051212f6a348d568977356c0fb825d856234aa023c39100e6180411e8d0f0856011c6ac82bb200e403448d824b05d6355c6ad84b1095207dc13c803b1ade3594158866704ba4aa43ea4047847a343c300848d0722018c03986091ade12c415f86c90ea619946af842d244203846ad808503fa011c6a9442d8566019c1e3cd5103a6449211ec0731aaa37a42618d650952485463b8d59057e08f20dacd5509863594254808900e606d46ae80ff242a1b8c6ac823d8c1235ba0dacc1f0d9635546198601091a0e4403181b51aae45a406581771ff60e9c6a88d5905ae0c9c3f387e3232631e20dacc1f059a1b2c3008d5509863594246839100c6019461e8211036a096c6ad823d1ade18248068d58847b032c25486db0cea52543a6820d054209c20dac4a9011212341c8806300e603840da8d590c1235bc77e82c51abe356c1d29448836b01cc9f082c91ab635bc03f827b163d04460b58d631aaa128c08081b51ad230cc2d984e3022235543768d5d01e61b846b782ab09361ff46ab86cb0202018c0328073047a35649f08d5b04b701fc13d9186847b1bb46ae86e11ade0aac3fe8d57020208f2088c4a3020206d46b485b309c605ac6b18d5500ca01cc6b688a301c2096c6b78603078e357490a826105ba18c40888d5e878f35b412d84a3020206d46b485b309c62c4c34682cd0de1096e03284a3020201cc45181b51ad216cc2b884e2836b0404251816b1ac635540328073036a35b4451842d01c2096c6ae80f3078e1d4c16482c51abe35646ad81c9074a181c8be87cb23261ee43f381f3288e169c3c943c79aba35b40808d631ade1b3c88291691295096e03284a3020201cc6b688a301c2358c90a82bf1ab230fc3188a4e836b0404251816b1ac6019403987fd1aae06d46ae86eb1bd235840709215076a108415f8d59278635ba0dad105036908f66aa83a703f203cc032807323021f2c8c987b90fce096c16b8d5b19663d9c2d38d5f039207ca0dac2cd0ffa355c08084a302d6358c6aa806500e6358421081b51aca022407083a7047a35bc94082c7075228ba11ecd55074e0b346ab8753058a0ea46ad82991539070e9238404836b05ac6b18d610842307c6aa80f3059a1ff46ab81010946019403981b527c232dc6ad41b59ac6124c04080631aaa35649408d6f0ea6357c0e4911725c905ae0b583bd078a070c6b68351020206d411e817e86a3007c03c8d5d183e355407983c51aca02041de8d61078e00bc0398c3d1ace11fc020848b06a235a42d88433098e24bc414884518d6071c0e28d5f1aa2354c6a0852f02e23cb48094351983e35540798eed1866185430e8d6f1ab21b44030884523d1070e0b583c5077a35840e18d6708fe010421a8a44838704040e18d51047b14bca3541c382d60ef41e28635036b16cc5898ac7211105ae2568d551816105428785210a5e35a46a8816b1ab218a430e8d6f1ada228c0f081b50386359a0dac4910369078603982a3055607820e1cd6d114601940398101220a45a49f09215261e3f8457b41b5838e017c1c885b10d9a10fc64284cc82d712b420a852f1aa214a42878c0b0c0201cc61e816b1ace070c1c881b51ada18548578d6f056a4dfc66d8d531abe0d7c7a641b5838605ac6b384ad1aaa01cc45181b505460a9c0f0cc771ab906d66058601095a1054287852f1aa2071c0da8d5f072224ac9bf8d5b0a5a354a0e1cd55095a10542978d51038e143c605860101820c9c25e41b586564b9ca3c416b9aaa12b420a852f1aa2071c2878c0b0c0201940398101017235bc96987531ada357c451832b01c2056c16287a31ab6035688c8e5c817335546a881c7190d01ce0e1816b1ab2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12346b387e9092635923f4c86709b21ab49a747898a5e37022cac19507fa04646a981cf102a3564030807d023a046c059802f187a1e343c48d6b0b2a12342458d631aca14bc096943c8b2b00bc08d811d032a04646a981cf00fa02cc40a8d5900c20ff43c68027004201cc24487891ad61fa43e5836d005a30f46b3923d1aaa35741d282d70d9616546b184931aca219c300917d1ab619d458f48678d9219c633888238e9a1c3a2cacc3d0b291e2661e84991ac61656096840087fb0084013807301c60e4407084a51acd065608c8d53039e0db440a8d59023602cc0838021004e00b40398d6f07fa038c1c880e11ace1284251849f1ac635ac6b286090ade0654433882326de222c0f5c665163e356a0cac3911ace128c6b5849f1aca15bc05a9145107206542ca81eb1aa90ff66b781191aa6073c40a8d5900c201f4059878916aa1e3c3c69179223220e48ba83fd0a1e25e46b18609081a004c90f49798a1e04646a981cf005e14bc2938d6b1ad23efc0978d6687fb04646a9807d0166073c40a8d5900c22d543c78841005e0ff46b589790c1210646b1497981664dbc332897887fb20546ac81191aa601f40e78b55005e0ff45b0cd630c124b2a5aac11b0232127424d84971ad6358c6b290c728791e26397878892f304646a9836d102a356408d802d163e356c19189788f1335bc08c8d53039e0db440a8d5900c2047408d80b3005e00b461e870f0ba22c7c6ad81fd06ae1e2413186671aca42943ae47ff82360464017849d0922126c6b58d671ac6431c840478980fa02cc8bf87890936125c3ff8d62963f0d9413b49799cba1f2c4018d2c902b058458f479d8c4618ac387459388a60dae1a98c90816702cc6b7836b0d76164c15182af805a092a059c36b0b260a8c0168699056e0ac41558d5f1ab635740598249049608ce3f286830d1252141c0826e8167164c151802d04920dac1588d5b0cee0aac6ae82b71abe1a641198d630b26030405e80b30546041c016831f06660cd46a8824b0c0218b41578d0f015621746b342af8fb2446c6b090b121064b8c3ba8d671aae10aca34423386d6164c61e82331aca1e741578d6e8f3b00bc0168f6f0c5219c4183879c855f0a8c2c9802d049208cc6b284a706d60ac46ad8677005e30f41838f6a84670dac2c982a3005a111c5c28307055e357c1998233102a35bc1588d5b217a1a243f2824a902b00bc3148dc109ee25e409142af860e0dac2c9802f187a0adc1578d6f1ab618a4339879d96aa3702119c353170a0c7c2c980bd020e0ccc6a882331a1e446c3ce9137102a12bc2568d6f1ad60ac488a8d5b06c2354a40ac593005e009c0f08d6f0c52105a135c021004e040491f4233970a164c1998307005e009c03982331ace2d842508d5b06c2048c27b8414846702f45c285930666354418f8107223642c43ba8d9b066a0c1c223802f046635bc314840084670dac2c9801b005a1a6415882ab1226356c6ae826b102a08cc84d4b858b260a8c58fc02d04910dae2c9836b1ade0ac46ad82ab1aba23be868828d0bbd0f3e58f815c86d7164c1518107005a0dac25284af096212ac6b38d631ad635941e78251063e116c4778d510a364af458fd0b327bd23be016859305460f3c1288c3d0232047419c83331abe4e6c477445b8856307468743cf8d8a0dae2c980c101660a8c017801b0042009c0168073187a03841b582771ab60a941578d5d1abe31dc687824b0c02185c310862908b635b46b18d5722120c7c5f7833318ce04846a8800723ae354a1b5c027054600842c9802f003600b461e83cf06d6092c3d8c621174d0dae01780270042006c1e783530b260a8c083802d023a04846a884611aa635941b586010c52358c1b28b8519490dae1288393232e0daa2c9c0b30546041c017801b0042009c0398d59056a0acc15382ad1ade357c6ae8d5b178e31dc6878b1f06a60f3c1b08d530b2649ac6ab87531ad611846b291df265244522c9cd590566357c15a8d6f194a35641568d5b056a35bc33a8d650cca0acc6af8b1f06c2354c1a980211aaa2ef46b380c1017a041c01785ad0ade44543d888271086114c2c983b90a1e4f5c6b14b1f9ab20a9c6ae8073004e0a8c5e38c771a1e0acc6af80211aaa03845de8d67055a356c15a8d6f018202cc017802d187a09dc85e867305be0e741838b550ea62c7c35d8d6b023a37046a893a91ac52f1e6ac82b51ade12ac6b284b11ad600845de8d67055a356c1598d5f018202f41518107005a1b0413b835306c2354c2b791150f62210c2ca85ad1aa92ef615a8d6f00e6129462f4b619b260ab46ac4b1f8e9e19cc3874b138eaa1c0c33c4b0789562b1e338846082a32b1c61e81251ad6082410581511ad2081c018801d082e35bc6ad80cd094e359434086671c0a2bde2d484411f9e2f1a563c0310831117630282b504761f3c4038e1c841b1804016801d00e630f41c88ac71aa205c46fe8735041a080c87f8d5b1aae356403c8d0f08ba328a563c49107221754300869900be2a745638d59040e18746ad8d6d00fe0ac43668cdd0f1d2b1e54e839103ee00a403982b5158e01fc0408d5b1aca0ae410084a71aae31dc687845d04752b1e15a805f09220e440fb917923260c9c1204a9d838e355253fc2b50a36182465f4a1380be018461a8d509423124424d84971ace) (ReplayFast.packedGroup 6 0x105c1648489005e219420a411d891202546a88107005e00b403981190c5235bc2488d6704d6355420a928d1a1d0466128841d063e143c82540f38f56464c0fe832b047102560598107005e30f408c811b023a354c03e80f3039e058c6b782bf05960b141648d5d1abe356c6ac8f0106ae0184096816d1ac61e246b580951aca445424a913482db03cc0b18d6f059235641658d5f058a356c76f80f302c635bc1648d5900c204646a982cb1abe0b146ad835703fa0afc6ae8f01039e037c03e80b3005e1f1c8c9917f22f2098c2498665067904b607981631ade0b246ac82c51ab60afc6ae8f010596357c06f81191aa6047408d8c3d0c0204b43f48d6282c703cc0b18d5d057a0ae415d8d5f1ab635640b687c7032a18041918e5c832b05b43e380f302c6357415d8d59057a357c15c8d5b032a358c1918888832b03cc06f920882db04646a980f302c6357415e8d5f0572356c1ab82bb1ab207f406f80b3005e45fc13186650cce0cf20b1c0f301be047408d802f005a30f40b18d59032a358c3ce841d02da09320cac1191aa603cc0b18d59058e357c1608d5b06ae073c780807d01660654687805d09361e3440183a106f5065607980cb1799058e78081cf01e6037c08c8d5300fa02cc01781951ad612740b18d0f06d6358c2c88f011256356c16192cb1abd0dae7808609253e221c6ab4163839e018408c8d5300fa02cc3c7911902c6358c71f918082c703cc06f816283d711146b441b7807a337a0b1c02f02c610520cac02f036e124424d8d67032a358a0dbc0611e02073c07981191aa601f408e811b016600bc3c79119036e357c0e781191aa601f407980df005e4b545b041b781be032c1618d5b03fa46040db8d62839f04642b68d52836f01cc61e86a10a5e35b4856841c81e735540e78d6f0ffe03ca0cac52f210103ce08c8d53038a03cc1b58d63005e164440a8d5900c204646a9807d0166009c010807301e60384071878f10820dac6b181eb1aca073c6b781951abe047408d802f187a24ac6ad84610cca19dc351870f036e14c46b6861908390dae0f58d65039e35bc013802100e603cc07080e3102a356403081191aa601f4059802f0c12126c6aa81c50f1e210423086650d5107ae0e78d6f004e008403980f301c2038c0ca8d5f102a356403081191aa601f40598107005a125c2268d630c1235540e2878d0f1e07ac4959145108235ac6ad911506d61aa2226c0f3005e10540e78d6f092e009c010807301e6038407188151ab2018408c8d5300fa046c059850f218e35ac0e8856f0f1a20e42cc433d88c235920f5c33d2861073e013802100e603cc07080e3032a357c40a8d5900c204646a9807d023a046c0598107005e00b461e874f0ea61c3c6b581d1158e359424a8fc30ade1e343c787910fc6451441c9119104e44542cc83530a1e073c13b8d5b1256460c300831f0d920e74365839f21b20b5c6ae41cf8cca17442298dc10772358a079c8151ab203cc0e78d5b0232354c2268d63095a129c2578d6b1aca35bc0e8856f0cce07ac53c444d8ce6359c40a8d5901e6073c6ad848900c204646a9807d0166041c2c98d6f096212ac6b58d6503a215bc1dc878d0f224514413844c8b2707f424481191aa602cc8c086090f9e24ac40d81d10b2635ac1dc84a91ac919ce07981cf1ab6122406681951abe20546ac81191aa602cc01384a10ed6128c6b18d6f1ad618240e8892a81e7205408c83fd01e616562898d0e81e7354c1c88d67093e35942518d6b0ade12846b78d5501e635742ca80ab0c6116566ac83911ace12846b1860914ed073e08c8d53039e15b60e28d54839f122440a8d5900c204646a9807d01661e343c791790f22451488c9175104e073c6b7856d094e127c6b18d670c1222ac2c9c489080e21b42138be11a1d15b608c8d5300fa02cc24488151ab201843c691450f22209c0e78d6f22f245d40ca8d5f020e00b46b281eb04ee0d4c88a8d6b095a358c30483b9067a101a0f5cd651ade122403e80b300c21e44413917922ea1e3c4208665122607ac2b78d6b095a128c6b18d670c120ee435184070982113a0f5c489005e006c2298451076e118c1f98d60839f1224083802d095e12c42558d631ad635942b791150772164a0cac8151ab2018408c8d5300fa046c0598107005a0db40e7819507fa16548a2856d091212bc25884ab0f22358c6b58d65104e15bc88a83b906ae07ac229456d832a0ff408c8d53039e0db440a8d5900fa047408d80b3005a30f42b68601025a358c3f48d5b163e19cc33286751ad6359424c856f126d1fa60e780b3005e07f41ab892b22fa124c3e38d6522fe118433282628ce72c7c33988228adb009c010807301c206541fe81191aa620546ac811d023600bc3f489790ada359449f90a48adb00bc0ca897907fa04646a981cf102a356408d811d004e008403980e10fd216548a2836d020e00b44338b1f1ab60d5c2b6819890cf018461e86650e9a1c3c339886692f306541fe81191aa601f405981cf102a3564030802f02360474013802100e603843f48791104e16548a2836d020e00b461e8d6b12f235942b7911506ae356c58f86730cca1c3c22983b91ac614c46e049799aa6118449fc0610cca19d4433c93f1ab51fa661e87e91ad6126424a8d631aca02566e08b0701291fa661e87891ac6)) (q (ReplayFast.packedGroup 6 0x75405a8d630a3602cc0838f011aaa0c946b78f43005a01fc0408d5b1aca090433a9472864b3c0404a8d5103aa02d46b1851b016609ae3048122848303cc6a980b51ac602546a8810706a60d846af832b257a499466541eb89564282091cd47285e1032079c1eb01e635bc0918d59012a35440e680b3004e01cc15f83fd048231dc8928d0e848303cc6b780951aa2073403e80b51ac6017c0598489095612c425287911aca35ac6b3881b0772146c22d840483d702546a881231ab20c9c6ae81eb0246356405a8d63012a35441208d5f04d6215c68788751aa909ae6ae82411abe3c040798d6f012a35440e6807d016a358c0598107194e4632120c1eb1e02048c6ac8241016a358c04a8d510042009c0398489091a03846b381011a1e49ec6aa41eb9e0203cc6b781231ab202546a880b51ac600bc06f82cb1abe0cac12084931aca1b0c23040f38246356404a8d51039a02d46b180b30c12126c0f583251aba3c04135832b01e6357a192c1eb01be02d46b181231ab2182404a8d5100e60ae415e8d5b1abe07f4660832b14fe143c28a826b1ad635a41c8929d1acd07ae05a8d630246356430480951aa207ac193818683d702546a881231ab20c9c1354187816a358c04a8d51020e0084013807301c60e440708d670946127c6b58d131ac9048e0168123030e3c049538d5c830f048c0c380951aa20c9416381eb1abd0c9609182ae830f02d46b180951aa20084013802d00e6122424d8499091a35bc6b58d67059248f412880e1020225146874123816a358c0168123058e061c124831f18b20902183c31f22a9061e30080b51ac602546a881070042009c016807301c60e4478080e11ace3574251849f21ae35ac6b2831f1a25048e04a8187267200b40918f011aba435c183833e8247357c0918d6d0c2e35bc08e826b816a358c24d8241812a354403e81cd020e02cc8aa41239abe061c05a8d63012a3544010802700e618e409182c90482122424680e11ace040479b4241812a02d40c3863902460b241fe8d5103d7073403e805f0166041c3c690b1023a446a091d33910b218b4384812282b312846b34119812a0c9c6a840b5823202546a880b5025903ce15e82c31aba356c780892a816b02d40ac8119063e02546a8805f005a18a430e90d7288209246b78d6d1aba356c16386cf1e02357c0e980f31ffa0dbc3f59446816b046404a8d51201202d4687848902b200bc010802700e607ac0708f67059621946b79081191507ae080816b1ace123c6b540b5848202d405f848902b2180404a8d510166041c017922f082a143c0ab90b123463564314861d1ade35b480f81ea848300bc2448107017e02546a8876f229617640ab41cf812a3544010802700e6073a0acc02f02b2105a0e7c2610206357c90a832b1ab106663688c2a82b3046418f80951aa200b406f8251025b0c9c6ac4119823212b46b580951aa212240ea84a11ace0e4408380b3094e359404091548233006c0968d670232421c687411982323574017841509ee143c20b80951aa2041c0ac85211ad607540ae90b11e02180404a8d51016630f48d18d590f3a18a408f8d6f1aa612749bf415982323574780802f082e180420a80b31ad2056485887752346356430e8d6d088a48ba08cc12d1ace00bc20b84150042009c0398119020621ec3c9922110c904b601784170c0210540598391033235ac2908d6902d6343c0e78159088235743d190b1025a44643ba8d5900e2001412041cf805e10540cc8d6b0a4235a40ac90b108821dd40ca4199872200bc20b8601082a13dc28780951aa202cc0838c3d03aa123c8c6807d19b2354c6ac811f0f390656780922e825b00b40398119057604b20b6c071000a08e20acc0951aa2041c287815880ef01dc8ab4119812a3544083802f02320aec15e82b91ab2357c6ad8415082e143c3008d7102c71e8472e4119812a35440598107005e00840138073187a038443d8c7701c6359c6878d55038e446c8aa90b100fa00043ba8d5300e2047c0908443215e35b2079c07f012a35440598107005a01cc0e980f31aba04646ac82bb023a4554096ca111ade18a4125411d812a33e208cc0951aa2074c03f805f01660cac08c8489095a12bc3c68d6b1ade200c8804119812a354419581d30166041c017811881e702546a881d300be02cc083802f01e63564195811d02330464400837e823b122425684af1ffa35ac0968d6e81e703cc6a98121023e02546a881d300be00b461e879d023a037c24484ad095e09447fe8d6b1ade0c7c096c8052201047661e80f31aa6047c090879d241104668ae919302ba100c72e40f3812a35440e9836d04a6041c0c380f30332047408c812d1aca4314332879e825b041c04a8d5103a603cc0cc80b300fe047408c8d59065607f4017812d083a143c8c6904b08961e02096c6011cba1f2c4018ccb1aa9047625684a71ad615bc6b2411980fe02cc04a8d5103a6017c1298187023a1e348588ffd108200bc01681191ade04b430086230c3a3d4c6b68d650d9e199c351412d812a35440e980b3020e00bc20e850f064a463208cc2c90c52046208ec095005e00b4244811d1ede18a41838bf1083904762448d6f093a125c6b58d6527de3d4c38590c681e702546a881d304a601fc02f80b3005e1eac8a2915d0f1a12240798d59023a) (q (ReplayFast.packedGroup 6 0x42346b040b98172356208ec5cb0bf903be0908d5d1ada1b84252811d018a031c06581011aaa343c0778d59023e058c6ad815d039e072c0e48c211ad5073e1d38f01039e358401e92b922a61dd43dc88ca839f0a9c780831f0316355c100805d074e008402d8ff7006635941de80811ac6124c889878f04f220141bc826e82bb35746aa8d0f1ab205746a882a700ba0e9c780802100e6171c0b88d6b0aba21dc0e589270c0219820b1c1211aba35b408e8d550202343c25286e101de35640ae8d51023e0a9c02e83a71e020084039807f02c60c7c2e381711ad6157443b81cb2892451c4938d57007a18046b085f30cb1058e0908d5d074e3c048c187cb0f720b6c4fd415d864e21d208fcc4d023903be6ae8d55074e032c78086171ff61b246ab866523be51343b7877321720c7c656894501de20fa08ecd5d0dc21294039811f1ad2058ca0180e1010e356c0ae8d590c2e1b2484e811c82bb35a40b186e1094a073c28e815c839f45f48c1860106460c9c3648d5f1aa2427408e858c82bb0a9c780815c82c73c0415182cb058a0b246af8d5b1ab20c8c1d0918302bb464c89c87e70ede0b4413d8d570ffa343c917843b085e35846b183bd25a5047e37084a509c6137c6ae8f0100e616cc6b58d5510ee072c0b18d5900c2057430081cf023e0b2c1628d5f1ab60c8c3ca8c60823f1b2408f80e0839f019403381878f4e343a0b1c0730592185c48d415d874e3c040398061054e33344938d5b1a1e021c162806501c104866b686e1094a30f408181210c0202ac30b86151a1e35646b184df09c605746b485b31ad6355443b80ed0fb251646b0415d885e05746b0846d1aca124c1dc8407097a206c8be87791ab601d430f909a82bb00f41da807325de01d46a8876f00ce204404a8027080d04866b684a502061f443708c3d0f8a137a08fc9c9219e157c32c411d9392196208cc31f0dda0ccc9a38d5f073e0df2079d1990d3201cc16381191ab6199c0798d630c3a45946ab8f131aba092c014815110f6359a08cc2c7092e1a64223820702323574a20900d046623ba08cc207058e02041668f0102323fec3b983331426354442281cd1aa60d8476982770d120a8208cc811010201cc61e86010c3a184c30d8d6300c60ee420688450a1e2e4454e8d5081e70ee440484971116199c2bb844e81ab440c6a940b588623c32059c07300d24f846ad876f103a228c0709215059235746b786cf092e248204ac1030f25009e0108029003200ac04488a31aca35b42498d630c2a459a010cc3d005e02d46b180f31aa6047c09080210912126c24c84931ade35ac6b2867108c1008606a81191ad600846b781eb023a009c04a8d510166041c6aa81c71e85008605a8d630042356430481191ad6035408e8027012a35440598a9d0245035601380211ab202d46b180951aa202cc06a81871ade182466d8d5f057a0b0c6ae8d5b19a645f46b387cf10363fbc0d5816281ab037c01380211ab204646b580b51ac602546a8810701620e447808d671aba073c15f82b902ba35bc6ad87a30c1203520c3c0270042356404a8d510166041c16582c51abe356c0e9832b2471009e08c8d6b016a358c04a8d5100e6143c28a8d69004e0e4408e8d6701be4a72013c0951aa22a7404a8d510042356419380951aa202cc08380271ade07ac8aa4027812a3544059810722aa02d46b180211ab2182434c81191ad600bc03f8081050a356c6b284a908c219dc9aa4021823235ac01082c11ab601fc05982bb1aba3c0404a8d5100be0b1c6af81d3108a1ecc06f810700e635541d28f4303a6143c92485a4804304646b580f31aa6048408f80951aa202cc083802d187a047401380211ade1ec40f58251063e46340e98c208043009c0c380b51ac602546a88107005a0084687842b055e180420588172162258c1244027830e04646b5811d01e6354c090811f012a35440598107005a30f41208d0f1aaa071c0108d6f0f6207ac1838250804303cc6a98121016a358c04a802f00360084013802d187a09241258bef0c2635b43a285451ab9090604a8d510a1e061c08c8d6b023a02cc083802d04822a743c54241816a358c21581191ad600bc03980810002359403884a908b21de42d284631066169c2634187823235ac08e80b51ac602546a88021004e01cc6b384a31aaa03840e381011a1e061c2878515253a35a20c3c0b51ac602546a880b3020e3d0c5138081084a058e6b290831ac10476010802700e6038c1c880e10946359a08cc0f31aa6161c08e8163063e00b408c8d59058e094461e8121023e1ec447d41638232356408e82c7012a35440ea80b51ac6146c0798d530242047c0598107005a30f495e87a51036058c8c6807f010200346ad8d65081a0d84300931d04a219dc19a870e82c700b40c3411d823235640168d5f023a058c7808d5d0576061e0c386010495058e6af80b51ac6041c04a8d51023a4af43d2881b22ba04646ac81d50a3603cc6a9811f00be02cc016918d18c200346ad840d058218041288733067d046608c82411aba02d46b183251ade18240b180951aa2075428d80b3020e061c66c918c82c702d46b180951aa2041c15c82bd1ab6357c195816325790c961208d5d012a35440ea80b51ac6146c0598107057e0ff47a181eb805e01fc0408d5b03d63592120c0951aa2) (ReplayFast.packedGroup 6 0x35ac0e5812d1abe055c6ae8f010d9e02e4446415782d635ac6aa81cb093a00446b688a303c2019403980ff2442356c8be892b0f961f3c1c88839100e359c353936f0d96199c2718d650b4e07a4620412d893a00446b688a31aaa01cc1398d5d057a31da05cc061002235b4451806500421f9c3f191931a8608ec8c28d6503ee355c1e2804d006502ae780853280f30a9c24684290c0e2554416917523260f52008c0ab1ace0e446aa80791aa2071c02f80b91aba307c0d58d6f0022358c30a92d31c460d446b28d6b1f8616b460b401180f2354401080110a3635ac096807d1aa6070498c412d8172357460f80791aa2017c6aa81c70156359c1c8848d108a1ecc008851b1ad6143c0d58d6f098635942558073184e2f9a008cd5500f235440558d67072202e46ae8c1f091a071c9238157123a4a64773841f00220c7c6b0840d0d5e1804065824f0259055e05c8d5d183e01e46a880ab1ace12346aa81c70722491c0e18d69035635bc2618d65095601fc004800d1ab6055c20682c50cea457430086c90f6e06d46858d6a838712340e384270a2a070c006891c835702e46ae8c1f0156359c1c88d5500f235440e3805f09221b440d58d63047a35a410a8515190908f66b180ab1ace0a140b683068387109c0e141ab8156359c05c8d5d1aaa01e46a881c7074e05ac6b585ad06de1eec0c9c7eb1dfd02e66aa8de90156359c1c880791aa2071c02f80ff017235bc2489253212e355c00f817f0326358c6408d59064e0ad467e901c832702ac6b383fb050a064a05cc0ab1ace3554039819b06d6358c2618d64815702e46ae8de900ca18e407780ab0dda4e2c33040b9835618e40778d6f00f2040484b801f2102320405c41ab983e3c0431c80ef1ade01e46a88d55022235ac24e81c71ac6421c28d801d009e491c6b081ab076a356420686011f0a0c7c126407997c218e419e8d6701de35bc11e81111ad612741ab850f1aaa16ac1bc80791aba0dbc3d9883d0b2d01e625080ab032e01e21bccd55047a0cf46b381111ad616ac31c80ef1ade12741ab850f1ac6421c0278d612312108440b87b910160dbc2a88d5d0e7602ac376866086df3c045f343579aaa072c0888d6a867b355461b823d00e60cf46ae86eb01fe37a41ab836b06de35bc6b58523095214bc6b48a030c810d5e11e8d551aca130c6b1852706ae35a21b7c587067a35743758d6106aa12d411e836f0a4e35a42dd843314950dbe247833d1aba1bac6b08355047a143c6b1841f076a40d4202436b89560afc63b423d82ee35a41b5836f1ac6359c1aa8427047a35ac2dd8511177508f6010807302e20dbc6b3836b1ac635542618d6506f20cf46ae89e71ab21bac6b080ff01120e44622823d09520a5c63b82a31a8d0de66aa81cb038a1ad46b5436f86d6358c010807302e231140bb8d691aaa04446b581cb0b5614441b78d5d1e020e9c0f987b722ea2a221b7c63901de35bc3fe8d570dd6279c940436b82ee35a46aa816b20d635ac0e5835728da359a1abcd65096a0cf46ae86eb1ac211fc7c38c88867b0d5460f82cd1aaa0e4425a802100e60cf46b183a702ee05ac0f98d6b0b761ecc247835720d605c46b28fc314260ea449443579aaa0e9c0f987b3107a05ac0f48d6a867b0cf42138be086ab35542d88be08387071c28a81c2867b35541d382cd076228ba142c3fb02ee35441429175067a35741aa8d61052e1804782830686ab1abc0668306852f123420f8296867b123437580ff24a6251c6b08d57063e107c1da8d03080d0a160bb8d511aaa130c6b2808900c601cc142833d1aba31dc07f9253128e3c146ab86010b5e21746af433d8f6e35540bb8d51038e1234031839100420aac1d38be722f207b42d6807d0352310c6b543079ac615146b68d550986359404486d1055601942468063072201cc18387eb02ee35440e383a70f1e235c9c888c2864b355424684ab096235946b584c3183a16b44aa8d6c82db358c6ac816d1aae07e460d8d6f2302464c3f383079aaa0e9c77f416d854e018c1c88489019a0084039853d1ade12ac2588d651ad602041dc845b192e1e3c422917922321dbc8ba8405171a0c7c0b68cc484b735bc2558d65096235ac22d83b9010207dc031839109120084039823703fe081c6ab8d5b054a09ec64b825b0f1e45e45a586d3238a45d47898405080e19a45c685190a2e146c69b8d5106aa193a157cd5d0da63c0425784a71ade359412581ff040e355c7ba8d5a848307540eb883e846706546b5848f072230f48038d57007608cc25784a71ade35941208d6d08861b3403880390ede1de46b0914b10660ef426685a91ad2106428785270a3e14946a890ff03aa094418f815a848305448514233835e01cc48d419580e612b40ca82bb035e246a0caceed1ad211042568c3d1aba08cc20e850f0a5e04946a881950ede452c120428587220b1c16082c91abe356c6b781d300fe1fd2120c24d04960c7c163815b03a6357a119ceed1ad211041c8803107660ef41e28d611aca122c8068b0b1ab635bc36880a083d701cc90a81af835e4c220e7c5c71ad506be8038d57007635540818d6700ba038c0658cad00de463c125900d1936356c6308c99107d0666780928282c70ef47808955099a35b436892d31add05766b0803d0882066401c8ce6824310bc21d81ae823f)))) (q (q (ReplayFast.packedGroup 6 0x354203cc0791ade228c31c80111a1e01cc055812d1ab218c4088922101c2356c2ca82bd00fe45f46af919322721dbc91780111a1e10f42228d611ad24b2480f8fc11ad504b605580791ade228c31c80111a1e01cc90a8489025a358c42c843102d6359c24f84a30e7a35946b583b9016a206c3bc819b2212355c01d807483370044687808108620904289876682d7004468784311146008461e839102d6355c88481ff0e6e30ec6b08297007a206c3bc898c825b0aec451802100e621ec256840f1ace35ac096803521520914106412d8022343c15d88a300e621ec6b384430d9a26343bc8833111e3552055c8a30022343c039812d1ab207ac15d90071aae02ac0b58d6310f608cc6b3416b8022343c01d8d191aca127c078c0f11acd04b603c8d6f0022343c03982b5022248846ad859522fa44e43b7812d1ac6126c05c412d8022343c67080111a1e06dc0384111856a228c0088d0f00e6037c24480ab0172358c43d84ad094e359c6b58d650d9a110c3e4845d03a2075c0fe8d531abe356c1b08f8d03f2355a05cc431233502ae008859480f3228c0088d0f00e6025415f8d6700f20382030cd6523fa206c3bc806080f312ac6b284af1ac647f440d877908860e44030c011245e343a008c07300ca00446b688a3017235bc055860100f201846ae82bf02221acc0704061815618040308d63002235b40b5812d1acd05ae03c80ab0c0201846b180b91ade00446b688a300ca01cc24684290da6066c16480e109560c946b2882d0772327a03cc0ab017235bc03c8d590c4e18840088d6d01fe35740808d670da601846b18429091a18046aa8073187a05ac6a8835512aa20b441891750fd6102c446850f03572e446af416b80f235640088d6d01fe35740808d670da601846b18429091a038c055860100c635540328021038e05ac4aa882d106220a48ba87eb080e0a5c205888d001a0ee46b08d5f108a35940278db51fed05ae05580b91ade04046b380ff1aba038c30080611ac600446b68d550b5a35ac0b582a9184105ae0e38429091a018c0b58811108a0034203416b8da647a203cc0611ac600446b681011ace10a424680ff1aba038c05586011aaa0a9c0d58078815701846b180111ada35540558d590c0e05ac07180ff020235746b38079054e123421481ab86aa4844a18416b80c2358c0088d6d0156356430380b91ade228c6aa806500e605ac0cd8d5d012a0afc1b58d6701c23594246842909620ee46b58407212a223a0cdcd5900c202e46b780111ada228c032807303360384252816d1acd066e0088d6d00c2358c30380b91ade355416282cb1ab6357c8be90bf111905ae0308d63002235b40558d590c0e02e46b788a31aaa019403986cb022235743698d67094a03841658d5f074a0ea451e411180c2358c05c8d6f002235b44518d5500ca01cc04a82bf06d60bbc6b380e11aca0e7c1c8848d085212c41dc8d6b080e072c2d6945b102d02ae05c8d6f1aaa0b24566900d16163fec6568d5b003a355c84b807f00c2358c03180111ada038c07f81011aba359c152827b091a2182030c0b91ade018408880ab1aae05ac6ac8ac1161505ae0088d6d017235bc0cd8d5d00c204046b386d30156355c6aa816b10621fac4468d5f105a464c08880cb1e0212bc0398c3d054e07e42df82d705a608e46ad839f04f20c7c869839d0836105c1ae9420815704440088d6d017235bc0cd8d5d00c204046b386d301963fec6ac82a702d620c43f580aa82d704440088d6d017235bc0cd8d5d00c204046b386d31e0212bc0b58416832f324c6a84111802235b405c8d6f0336357403081011ace1b4c78088a300ca008430086291ab20a9c08887e70fda464c419823b03ee07e46ab804d006605ae1de83c51ac2359421a8796822302e46b7819b1aba00446b686291ab20a9c03081011ace1b4c0554061817235bc0cd8d5d095e00446b688a31aaa019403980e105460b2416282cb1ab2356c6af81fd00c2180411d91930fce49b467b40619aaa02e46b782cb1abe07241628d5b00fe066c6ae80111ada0b246ac806105463c040888d670da622343f387e3232621148c1848b091e0cac6b28d6b1aa20f143c440b9802235b405c86010c0a180c6ac8d6302d6355c7fd80cb02ad05ae0088d6d0172180c6b186051ab218040b580cb1582092a0b5c0111ada02e430086031ac618146ac8157a12e3c140cb4111820233d205cc1111ace00446b680b91ac604b68828d610846441408080111ada45a47f08a4d261e293a088c0b91ac600446b685451aba03fc36692530d5e252a05cc0b9022235746aa84ad1ad612846b385ad025a16e4540412d894e35942508d67019a00446b692530d5e3f8423f8f87261e2972088c0b9094e35940408d55095a35ac0e584a11ace16b40088d6d0d9a0e4424480cd0d320b3415586f511aa1da43578f86817300446b688a300e602e46ac81111aba03fc90a4111817235645848d55025a35ac0ab8d5f03920e940888d67092200446b686cf059a1a646b386f511ae23548884157802235b436782cd0d32228c6aa82c7229e09246b386f5195a284c2488156825b00446b686cf059a228c0f086991aaa0194039849d039604b46af82c701c209240808a131ace1bd40abc8d7074e4442096c49d2992223205cc0111ada228c0f08d5502d6) (q (ReplayFast.packedGroup 6 0xac4518d6d0c3a04ba01cc0031ace01a40398447007235ac25193e101c2356c45180ef1ade199c03084a30022343c2718c75118d018645180ef1ada1b9c33e88d28073000c6b380230022343c01c843101de35bc64b82ab0772124c0408f010022343c02e802100e645e43c79175100a0184441840d1aa22e34199831f156101861558f010022343c02e8d430ede18047fd91df1aad00e624980810006359c03480231e02004468780391ada03bc6b782ab00c21d9c8fb860100763fec6ab40618022343c0eb8d5f01e648b201cc3b900463c040088d0f00e6228c07084a51ade319405a400380d2008c78082cd0022343c02e8073007235b445186d3088603842448061055e358c2a28d6f04b612c425582511ad6359418f82410102000c6a88333223e357a001c51b079e4f7c001881b0ef202aa030c0111a1e35b422180230da612d416680611ac618a437a8a5280c318040088d0f0886008c78085451ade12ac0304039804600e46b180790c02185c6b782ab006b1b4406c8f010022343c0558035000e00f401d886d1ac2355c40c85f303fe1fac117827905a50366368848d0022343c2158f010ede1de440888330a7101e601c8d6300460b340088d0f00e63fec6ab803b01561ddc3f58bbf0496096c48d4047854a16fa01cc0231e020044687805d0c3a45940ca8d571ad600ec24780391ade054415582510482388c6b28081228d00e630e8073095e03c2011c0111a1e357403c8d6d004603646b380391ab20aec30e8232807303646b38d5d004601ac02380730232355c01c8d5b22fa1f1c8bf812d02be359404480e1057e0af46b78d5f09221f520afc1191aae00e46ad8d5d008e45f43e3917f025a03646b3802300d601e46b68073088e122c3ea8d5f057a038446886110c2a1a046b7866711a504b60fe82ad00fe03646b38d5d00460044687805d01be122425684a7095e35ac6b28d6f04ba18d48e5403981b2359c6ae802300d601e46b680111a1e01cc910812d25c6129c3658d611aca00f421b8038823303646b38d5d004601ac023807302321dbc89c8ca3230a356c6b784af244104660088d0f0722477a06ccd5d00f235b401184a101de35bc039806b2442356c1588f9308c6011c2ef846f08ea35946b084970cce0edc227882510821aa2011c04700f235b461e8d6301b2008c07786ed1ade137c08c815f05d6118c24d80111a1e0ae46ad85df08de11d46b28d610cce10942279223080d057e1dc83b50516359208cd07709bd044623684de8047358c0238d67004635940088d0f23fa206c3bc842b072248ba011cd631ace12340088d0f08560e4406c804700e6022490a8d590232008c088815f1ab5044615c82ee804703640398089242a35646b18391008e004468781111ade0afc070802302d6356c33a8277070e10b46af416b891a0044687842b0722057e156919a825b0ae47be411981b201cc04492151ab2359c6b180791ada1b8c6b78111856a0044687839110f9036603c80471ac635b40088d0f187a03646b381110b1612ac6b291fd10361de4055803b197a355a088c4891ac60044687804701b2359c1c8842b0ec21f5c61e8d6f230235640888d65095235ac0af8d5b22b21d2a088c4891ac6011c0088d0f01b2359c21583910fae1d846b791811ab201e46b68c3d088e12cc63e852c81b301e402380df01b2034c6b680111a1e01cc07786ed247a127c6b782eb1ad63594088803d007635846ab85f305264b04331411184f21bb408c8d590222355c30f8d5b0cce21a208cc12d0ede466485c881102d6220c08c8d5082234614952811082d7435ca2084ba8233090408c8333056e357a096c0111a1e4ae46aa411184f246140fc87c7042e45fc2ee866304ba4b041468d5a815710ac4c64041896a10dc0208039076e263434d876f1012113a023c0ab1ab2180403c8d6d008e04446b786091ac6388c0968d670dda3e4c84687cd05d104b60238c3d025a0ae4959412d872201e46b68047022235bc0558d590c12358c3008e231aca125c04082b50022343c6ad81fd0cce02846b083bd2116106460580df225635ac95a82790cfa097457b91c51ad23e7437f40a18cce12d424b803d086e01041db880f0142177496c41118dc60afc17740478156356430080791ada011c37186ed05ba35bc6b382b50c12358c0398a110022343c02e80f11c4612b46b28d6b010218d2023c60100f235b4023858b05d60af48708660808f01e40558d5905b204446b382790c0235b40088d0f00ba19742ee812d1ac610ac24680471ad605ac6ab82891ab601fc156863482d707e401d898d042e05663e18776825b01e46b686010cc201cc07884ad275a12bc6b740f180d603c407041118c0201cc0778d6f0c12358c250887b01e300ac20b40ab8c0201e46b682bb200e40340558d670dda0bac14f86930cb902ae30080791ada40346ad8073015635bc15d891b0222358c0088d0f255a10ac0af8d6b008e12a425c8d650cce2942055c2bb1236034c9848069133d01e60088d0f00e6228c03c86010156356403481eb200e355c0888d630c0635bc04a80f082230aec0088d0f04660562055c079114601cc30286071ade358c15f929680f301e40088d0f00d6358c218893900f201ac03480670c7243dc9cb807900d601a40088d0f1ac610c46ac8067120a) (ReplayFast.packedGroup 6 0x18420b8f6701c210546af82c501ed01860038d63094e359404080610832180403c40618a1e008c0018d59054e3c040088d0f00ba009c0038d63094e35940408791100e210c01a8d67095e35bc368918704f212b46b580df0072356c61e8fbf0d4a35a4332851f0a4a524201cc0351ace009c0038d630046000c6ac82a70022343c780805d00fe24ac7fe91790c0221048c794b71ac20ef471184011aca35bc3338e16806b009c0038d6300d6008c0018d59054e00446878f0100ba01cc250803501de228c07082c51ab601fc01c91791256463c3008c8f023d00e601a80071ac601ac250807301de228c07082cb007100d60038d630022343c0118f01016618048468d61007a00d49388820806b001c6b184a10166180420b83b3006a35946b7807300d6028401c8f671ab6199c0308d6d004e30f42278463259a137a059c0351aca35bc0038d63094201cc03580a100723d9c6ad8667000635640fe802700460a9c010917d0f8e1f3c8bf881f100e098c35183530d96137c231845103220352050c0351aca020403c8023000635641538f01006a359404080111a1e017401380071ac618048468d61007a451a03cc0270046000c6ac82a70022343c780805d1c8d018601a8d651ade001c6b184a10046000c6ac82a70022343c780805d00e61b3c30286a1209200e63e98d5e806b001c6b18e230c02000c0038d63004600d46af83c50942009c6ac82a71e0241ac85a850f19b63544297875c806b001c6b183c50942009c03580111a1e008c0018d591e0201cc7b38d5b2102388c300806122fa33346b09139007a1dbc9e7843b1ad2149ca4c8d5103aa35aa013c0071ac600d46b3802700f235bc24b8ce6806b00e46b58023000635641538f010022343c01a83c71abe001c6b1806b0922122c6b78d6501123bf203cc073000e358c03580271ade125c6b291610912008c0018d59054e3c040088d0f006a0f1c6af8f6710ca41aa013c0391ad6008c0018d59054e3c040088d0f006a0f1c6af80071ac601ac0138efc8073008c0018d59054e3c040088d0f006a0f1c6af80071ac601ac039848f093a12546b38d6f1aca0b2c8b04035800e358c03580111a1e008c0018d591e0200840398c5d02e2149c2978d691ad6123c24e84951ace35bc6b280ef004e4584222922f0ed60b143b78d5f096e356a003c02100e600d405f8039000e143c62e817080e3325c6b540358006356401a8d67008e00446878023054e01c4780919b085e35a416d8d5480e3000c6ac80351ace011c01182a70022343c780802100e600e4003850f02e20c7c46c40478c12011a003c03900ce01c424984991aca001c6b54071806a359c01180031ab20a9c780812304d6011e30380ef1add001e01a8d6709460044687807322c2001c2128c75106e1372003c0351ace008c0018d59054e00446878f01262635bc07782c50c0e356c8be87cf2272206c3b78409000e4f3a01cc023000635640088186806b0fec01180031ab20a9c0088d0f1e0201cc43f816d085612346b780351ab6021c16280e100ce354402388910071011e0e980711abd00d60018d590022343c011887f1ade0fec0b680351abe0b2c02380711aa216340428d5303a23292038c1d51949011e0018d5900fe12340088d0f0856008c1538f01007301748874035800635640fe80111a1e10ac01180031ab20a9c7808c4700060c8c6ac40038046000c15182c91ade00e46b380791ac6011c3008034808f004468780231e02000c15182c91ade0b046ad82c71abe00e46b380791ac610ac0238d570a8a35b405a8d61007a00440388d0e80f300e46b380030582356c1648d6f01be008c78080111a1e01e49fb861d1ac2388c0508d6480f3000c1648d6f004600e46b386d1059a00446878d6d0dea110c529407181561ddc1d08192806b151401a8d6c808f01fc02e803b04f607ec038876f0eee46643f58f13236a011c16883710d3a211201cc0030582356c1648d6f00463c040088d0f007235b436780791aae097c02386650cce1f9c6b2918f10d6323c6b040798046000c1648d6f007235b436780111a1e0b1c6af82c11ab601a401081ff00f250046b0843d0166294c4ed8e23149e180c6b140b38022343c780886b1ac2323c3bb87eb0b1d01e60ff80230022343c00182c11ab60b246b780df01a201a40108d650cce02cc6478d6100b600cc1de83c31ac61a042188a508073000c1608d5b00fe0b1c6af82c91ade0a8c01180111a1e30f401c8d630c3a44f40978e230792359424b866700f24c0c18f9323066235440e9916c80f3356c7808d57074247ca01cc079150a000c1608d5b059235bc333807900720b1c6af80231e020b3405a944d074a355205ac1ff00b617cc96f930280f300446878d61084a00e400182c11ab6008c1668079260632dc6ab40798022343c6b0842500060b241638d5f00460e849858a2e8073000c1648d6f09360b041638d5f0546037c068806900463c040088d0f0c02186c3098247048600e46b280610fb23582030c11113b621aa01ccd6f0936356c03f82cd0022343c22386670d02288c52884251ac200e46ab829904f627d201ccf010022343c02e8021187a016c2f98c3b046208bc17e827914560e841b99112800701a403980031ace45846b280610072358a030c0031ace01a403984a101c2))) (q (ReplayFast.packedGroup 6 0x5154781850883ef39f41d641eb828206120f4c5611275078620c904083af24249bc8a0c83a312941ba40b38166506a0e7c0590a09072e17b8312836f1a2c2fc41b590a60c5a0d7c0f902f506ae17d84f4823b1a1408e419b82d2441c0508b1d264106661088ac8832f43bc1948143249d06561e88b02832738647878dad1cf63dfc7c084672789064601893d883171b7c3a541878e5e1674362875482bf19bc751415d82ba057c52e4171815e10520b6c2c71f4905ae016803117d6239c1fa416388d611a47f4415fa00605741eb8a4c82bb2fe480141518932146c206412da5261d62091cf0b1b2209fc78841219b0e3b7413f8ed8823f127c22c4051837a01440dd41198a8e0ffc30590f2822319ac3fd835a820b20ec112803481ef044c0d040a780a2029a079d333169903c65b48b2b068e2b92077c6fb20ed0366011864b276d035e018826f04ea0b1495b40d586c24c5a063c02d003608ba03cc14900f102fe3568756817305941819344816f2d0418d40b587d2142a059d43b065102ae17d81430635028602b804d0301021617d8a9e80ff1a541504079844636aa03bc581175d01ce2c189c68017002c6e38dad04f636da038c1dd286901860ee910280bb1c4c70740478d1e1a5426f404181ca52c4070400380d2000a01ec4ef291500e62ab8972806b1a4c2fe402787a24d82011c64b0bcd0086111814f0635004e019906f171d00469d8933c801b1a6c2e287da8017002c7d5827f1ee1002e140827d1ed9001e07a8342800300046a880111e6d00160658248800707fc61d4001800a05a400080050006004468780071ab206bc39a800c800f0014008800b000e204400180011aaa040c6b380050a1e038c0088d0f004210ac2468fed27be102c6b78d650c02181c6b694811ab60ab451381cb039d00360038811000600040818d67000a143c06580111a1e30f40d78601225e14ac6b18c9d1ee5002e0c285271ac5001e3b780030002040c6b3800501c6004468792c51ad2149c6b1842b245d000600280011ac6149c6b48d5d000e356415380111a1e000c071800d0882359c00581210f7218048d1400d8022343c6ae81990f6e002e00280011ac614bc6b585271ad235746aa81cb0b560dba000cd5d000e356415380050a1e00043b788112272002c00680470476004c204400d80220414001400b80021dbc6ae80071ab20a9c002850f0022343c215842f1ace35a40238523001635aa000c0111a1e35740038d59000a143c00180e3000235ac2918d69085e48ba000c2a70932325c00180e30022343c02e8123008e359c215921b000202aa003c0050006032c61e8169000e358c2958531225d001e00281690006038c06580111a1e001c3b791df27e2355a003c811000a05a46ae850f0022343c0038d6b0932003415582a51ade32546ad400d8006032c0058601049d002e24c88110006038c0088d0f00ba10340068c971089001e00880210b8d001600180e30196031c06280111a1e00840398c3d02e231740028d63000e35740058d5906660ce41988d5f05520e84611876f0eee42e43f582d10046355c0ff8c3b1ac21f643008ffa804709e41d082a9063e000c065827b1ab6081c137835306ed002e00380051ac6000c008800b008e0412005c0071aba0a9c0088d0f000a358c010807302e2317418f800301c61f6411f88d90172358489c80b71ada1dbc6348d54800f00146b1802100e605c462e831f0006038c0088d0f0206359c21580071abe0ccc6ac922f0ede44e43d48c3125fd001e0018d550206359c0028d63004201cc0b88c5d063e038c0088d0f00ba07240038d590566062c6ab800b0c0218243038d6f1ada1b8c0118d6118da4e0c6b2918f25e21b6a011c5f30cb9002e00180e30022343c1598d550392040c6b3842b00ed001e0018d55039200146b180111a1e040c6b3842b004201cc0b8831f01c601740d78601074631bc6b28c7118c61dbc8c78d6f217231cc3fa4005804201cc0b88c5d000603340088d0f077600140828c6d18a50016010807302e2000c07180cd018e00446878c3d0206315c6ae908128e2317c15485d30e6e06ac6ac4003800e358c0058003095a01c2001c0071ac6000c6ac800b000a35440e98d5f00e601ac7b38d5b007a1dbc89c8764800b00e401a8d67004e001c6b1806b0046000c6ac82a70022343c010807302e20c7c01e876f2272460c11c823f1ab600143008087287a1eb40708d651ac20b140208d6e807b00e401a8d67000e358c0088d0f296e3b6a01cc0351ace001c6b1806b0022343c01180031ab23c0403980391abe3d9c6ad803d0c0245f489c876f00c2149c3cd40618022343c0018d59006a359c03980071ac601ac01c8d5f1ece356c01e860122fa44e43b794b71ac2002c6a881cd03aa354c6b580850a5214840708cb901ad00f601c8d5f001600d46b380071ac600446878023007a35440ea8d6b0a4235a4845815c807b00d46b38027000e358c0118f010022343c293852f1ad235ac22085a91c4606646b2882d098e058c7c340398016001c6b181d303ae065a005c0351ace009c0038d6300d6008c0018d59054e00446878f0100e600e46ad80611ac200f421b94b723ee1dbc040800b2272359411c84a71ece0c8c6af4061800e358c1de80391ab6021c01a8d67000e358c035802300e6) (q (ReplayFast.packedGroup 6 0x109c81383b30be602cc118408f9fe63c9c237842706e501a601f8065009a425c0658ffb018a07fc002837f017602f439b8601063e040492981270556023c28a8289084e10847ed85f300d1023e155803f00ca013484b80cb1ff603140ff800506fe02ec14782790c261cdc18f925324e6049c047832d056e1004044819e856f013484b80c503fe01940658ffb000a0dfc05d86130e6e049ca4b828f02020334929927302f24b7c2f984871a42067e1c9829c811f0aac15b8d171e363f4c68881791c4d00fe13c80bd24a6023c15b82ab033e00fca3b81771fa500fe026909701963fec03280c503fe00141bf86130e6e494c93981271d223a1c7338d7702f20cb4a4b92df1bee100c8378653007e06cc2b385a70ebd067e04782ab056e0194026909701963fec06281ff000a0dfc05d828f04f2030430987370c0204049299273024e14ec0cf8e871d1e0f1c1969497084e05fc1a1808907660f0414e815f06c20f120cfc2ab056e02f402690970202494c939947702e6345c7e88f1b1c4e16c401f81b30ebd023e032804d212e032c7fd80c503fe00141bf86130e6e04049298127011e3a547f98f2728ee05cc0bb833128a205a47ea92df1fea1c3c1d18653084e11c2047c065009a425c0658ffb018a07fc002837f04f2030405e86130e6e04049299273024e0aa4047819f074a51dc0b9833128a205a468a8f3325be1c3c21383a70ca611c6837879916d10e960cf804d212e032c7fd8065018a07fc002837f0c261cdc300810101c649cc0938ec51b0a3a7c213832d292e05fc1a1808907660f0475e815f074a1f7c755408f82ee05e47398d851c0200fc0d983a7011d067e7639477202102ee13c80c1017a02ec026909701963fec0ff8005063e03249299273293e0ee4238845d08da51dc0b98177066205841b18e53012e3d7c7fa8fcb033e363c896447188e20ac41558f151b663ea468881791c3d11c623782a51f9636e478c81791a223892237cff51b923c9c0bc8d111c6911b6929845d08d90ee6026909701963fec0ff80050c020404066925307721174234846d9d0a0a9474a4469809a425c0658ffb03fe001439b8467a8ee1d5a22ed253056e0ac41558e7f28ee3e7a1dcc0c1017a0c7c28a815b0f4a206c206840b07660ee42138461209e0ac47de445b88b63f9c1588fa288b70a941558fba86eb111ca4b428986ea056a0dcc1d50a3606e414443cb838e074c797407d80fa458a044c0890e1e0f2c1a1445389523482228c44d089e070c816846b1be5113e80d846b1bbd11367a0846b1b49112e816846520a50a7633c829c888f41d407b40f58922017c03e81cd021a042c8aa80f51e3d10be1d391f4885b0ddc3f9842989220aac36886a6883b1b3c3688f58881f1ce429b92290e1a100a204d0390da23f92049d1af0125101e837850a880b0ed41fd4403a6464d02200cdc51e463444718437d86fa3c9a1feca1b146a0d2c53843fb80c6126c8bb43f38e6e0f5617d833e879f13b45bb43c983524c621e3ce8f1cce16c4748429da63a0a721e2c3c501d603d46b943c5874a131c416882f22ea1ee420380e71d4235ec3ef8eac87872884546834b14750eee4c089910696260a1dbc04d04621724a21415f8cde057c6be846b1d690e963bf878522ea20cc20384c71d6216c473543a1838e446a1c8cd111c55039e7f28f1f1dd236fc2d880e686ff1cdc0ff92ed0c5a08c42e980b286fb070c7f3437b86f614541d28fe286f73a6c28a8ffe86f32a544fb82cf14850dde24886d109990dd624d894086e711c428a894086e306cc894436f8e5a43ea1b5c0dd08b10ad65b38bcf069a2b8a0e2c2b5038a073473242b59d96396a125c2b5139e15fc5ef41579902187401881570196092a1afcd1f09c10d5e0ed835f120d0d564f989ed07b627a21a9c38706c50d468188fb10cce408219ec33d1eb216a4a034005800a425a1a1c0650096524a19ec5ab280d0ce672a905f205e3d846fa905b0b6211ac0fa432b8b0a16044e2432593b2160c9d1410b892232ea074c03f01d209f408541b183be0eb48de410b821606c425f41178e1e0c6408b8c3a83130bec877870f0a060622034c05b03fe08c4034808728820bec8778c3b02760622189c4d50dee120c07d831286471c1c385862e8627120c951847c860f0e6436342db82e218da16bd48b0e122592169c66125f50b4629d817e859b15e45e042cb89de00e42ab825f028a0ef428342c98032519a163c57914090b0651d864b145d0aee4da8996856b15f42c289e0856726ec2c1857b137d0abe51882ad869a27fa153cabf15a9072e3f881ca85471c1c380870d21250a364818b108237046c6d8428b8aae1054256841927ae23ea0a2c1350289039e0e280e6842b1f1410a42898932402a0e1c0f503850a1621488e284f7124491d40178bba005a121c2430901074608181d084ef03fc4a34273809a493a135c68d28fd098e2e8864284bf155ca43425b8d064f52127c6851fb1093639894b284931a0ca3e41d989de520a0d3c1d9034d090e8e48b1884830c14997423f8c964cd211ed06b25ba120a11dc4a71c4641ac28f879d215e1c92073c0e71a7508e602a83bf08e60fca0a5c70525e904e60a58139172d08ce485816d0901088e0a38038842f1a3c87c4215a0ee0992106c6b1261507f640d829683f7) (ReplayFast.packedGroup 6 0x7547688f2b01aa3d22074c08100e2018c02f804d24e607fc0029253212e032c7fd873700ca03141bf8613018200fc18f80e3038e023c7228e391c5612442358043228209e413e80691c41023e0e3807b02124f148aa8491089d02060388063009a425c0658ffb00ca03140ff800506fe184c18f810124a649cc7f18ddb20723d140bc8e411a2209e413e80691f6901c6026909701963fec03280c503fe00141bf812724e6494c0718101063e1cdc309803f0182018c04780e90c0204ac6e18dd11b3a37c400083b5038e126c1d3810902aa01f48aa91f50f4a363404085a71036378420681510a1e01c46f6412b809a425c0658ffb00ca03140ff800506fe049c939925301c6040418f87370c2600fc0608063011e03a496f865300f604ac7088f5b0212126c8aa81cd03aa056e1e58ed501aa3d5a095c07b03fe0134002831f212e04040719253038e056c7f98e2f093604aa0adc07b02a605fc0ff804d000a0c7c84b810101c60314939806502b6126c0cf827904fa01a47e3415b838e017c77388450a1e1ecc1d3925b0b4e101c2b340e980be05e47f890591eaa37ac08a849b074e071c03d884500fa3b9c3d98f070a3607b41e490548183049c0ff85f3031208c2047c063007e013484b80cb1ff607fc002860101c6494c939808f01d2030420f8297102e20648ba90b10f722104416815b02f237cc6cf83a704f6071c2c281ec82b7180418f800102aa10a46d240c181d207fc939804d000a494c84b80e301963fec300803f00c6023c246831f1ba6375c6cb80c102f21b4499f88d702b503a60ff9273009a0014929909701c6032c7fd8601007e018c047848d00ca03141bf86130e6e0c7c093807b017a03a40bc815b1c1604248aa81cd03a607547678f291e7a0356a4b80d527964c5a0adc48d00be071c3c89155100e04242148e3c81d3123402f902d1e76071c3c88807085103060318153007e013484b80cb1ff6019406281ff000a0dfc3098737063e038c093823125be43c41f9817906ea3cec77881c700f902f614b80c1102617743be924f04f21382047c04d011e05e47fa8f231b8a3f740e3807b083e1012047c31f25be177404780011b2a36f40fe8154811f123403d80c11e3a38a40e3812a80c70194026909701963fec06281ff000a0dfc300810124a649cc047846900c6399c6bb8e8f1d2205e496f8df70be606cc74490eb1a3e0a5a031c065009a425c0658ffb018a07fc002837f007e023c2348601020249cc05e817925be17742f980631d8a361475580c188d6010c20f83b5052e20341ef406380ca013484b80cb1ff603140ff800506fe00fc04780bd02f24b7c2f886530be611a403186130e6e040407180cd24e6049c24d80c11cde35fc6ff807b03660e9c8948e9b065a525c201906f0ace169c24381f51a42057a060c08f0936013484b80cb1ff6019406281ff000a0dfc01f80bd02f24b7c2f9933f0ca611a403180e324a649cc36880c107e60ea415a841f1af201ec7348d791d2e0dc46fc40c180ca013484b80cb1ff603140ff800506fe05e496f85f10be64cfc23486130e6e04040669273024e525c83784871a42057c5ea857517b502f62348063009a425c0658ffb0c2607fc00287370202038c06680c9018a49cc09380651b023b1c75f8e7100f6126c368817f06860e9c05e832d0112477423f815f1d4e107c5ae9391175102f61f98e9d0456072413c9150811f494c0478e8b02ee3f92047c04d212e032c7fd8065018a07fc002837f0c2649cc0478279237e01a418790f1017a05cc0bb934b1c8637747db80e91df102f66bd827d1d01023e01f804d212e04040719273011e3ac47598e6b1af63abc0bc86d11bf6335c1d382d50f05023e929927328ee05cc0bb8aa11c8637748008f4703664c9201fc04d212e032c7fd8065018a07fc002837f0c260c7c9299273007e116c0348279011e030405e947702ee40041548fe4818303041558ddf20863d2c68881791c8903067f28f1f1b7e05e41c840bd9d660aac745408f8a76494c01f845b009a425c0658ffb00ca03140ff800506fe184c034828f0e6e49cc047829d01771d5c044c1ff009a001484b80cb1ff61cdc0939477065a02240bf408f87261d5a01fc04d212e032c7fd8065018a07fc002837f0c2600fc13980bb00d224941dc808e80d301340ff8127000a425c0658ffb0e6e46fc17d90f1019241ec034870f20e20d92047d25308ba11b40bb808e8177019402681ff024e425c0658ffb018a00141bf86130e6e00fc8df90f104e617cc08080e30192494c939815307e6525c8388069124a0ee405d82b105563b8c6d98fa71e2a3e840d6921321d502ee047817921dd023e7fa82a51f9501a6026909703fe00148df82fb04e6032c7fd8737024e4fd48688089122500fe06080bd00ca013484b80cb1ff603140ff800506fe180418f810124a649cc13c80bb051e00fc034808f0552056c0cf82891ebe05e496f8e150be604247a081fd22350a26939804d212e04040ff8005063e09e40cf80cb1ff6184c39b8601018a494c0938065051205e408a9011074e0cb40448c3b053a11fc816844b0702107c5ae4289863e4b7c2f982891a2205546eb81fd83fa1e92144c0011c7a0d7c14b419fa0b23d6c6f881791a2239420adc0c1017a0c7c28a815b0f4a206c2059189081a))))) (q (q (q (ReplayFast.packedGroup 6 0xcb418f862300fa01ec000805f19aa3c947198e931fbe08ec0b193c480f732d411d819280bf01ec02f8c831d863b24754823b08d61b4423f8a5e80f7384c7b1841d0622283a02fc05f050201ec1d381c71a22393c72b8491222100066e380011b4636b46c183a7038e453203ed30f23a601a2026c00502ae474c003800500fa105406690970156012c00d84ad01ba4204004927320d6055c314862b0c460eac9878069010201340bb833f06060a2c83d800b0d02075c1aa8350809b16ec026833d15e50206123824524e6001c14c82a10d1207040d0919680fb18a43158623000a09140b489770e0201c40bf85210eb901c60258c7f068500160028277076100160388157000e105403e8081000a012c4fc408182ae01c420a807d13c618a43158125122a442c3ae407d8aba427a038c0df019a2542034c6490dae4bac545404d959e0ce2004c04f295a0ef40ab800700ca002402686f9082e034c06f82510412082c0b584ef26d501360048277009e055c003806515660ef4026862b295a10542778557213e01a40a3813521fe00cc043808311460a6400588df11d20d24470406992e601361fa83f10d2248aa004c04f0012425a007cbc50ae62f22004c3bd009e52b403280c5019a2c7420b8415048a188c201400780ca01340ff8127212e001406280cb019a3fec00381570c4600241de8b1d08061052004c737018a01941db82fb015e02ca003c1ff009a001484b80cb1ff6049c00386170c42003c004804d212e019406282fb0e6e0fcc3a9870f20de2e0c9e68117009a425c080927308fe43bc0bc85bb17a1002602681ff000a00240074063945e27f41a68a5480874f34241403f8126132a007c1ff009a425c0658ffb000e08c430b83b70bea049c3a5400982e643ba003c1ff009a001484b80cb1ff61cdc300810101c6033406480c524a649cc093806506fe184c01f80c100c614ec234840f000e0024213804300d201c4744800f1cd101c62138297017a45d46bb8d73105a16c41bb40699b0a02f47554043891a109c18f81c30a2a06e42059175105a01a42638043089901a629d85a70b4a368405e8fae80870ddc2638f1d08d63652004c7370c020c7c07180091cde3ce46ce8f5b0a2a0ed4210807b093606e41fd937f02b50026062853b081e0c7c07180cd0192010c00485bd0b49002629d85bb0012144424c8bbb12b610847738ea480870c7c2d385ab0b4a0026760905d1bda145424d807b1dcd001e032804d03fe049c0029097018a018c29d8469081e040406680c9000e3d1400485a70b56169481d4009809a425c0808007207e01940658ffb018a07fc002837f00c614ec30987370012125c05d903280130194026909701963fec06281ff000a0dfc03184690202001c7578f45038e49cc6ed807b00be00fc3098737063e038c92981271dce21148aa807d0f66042477b81ef24b639040d4837506f5001e032804d212e032c7fd80c503fe00141bf806308d249cc92987370c26030401f831f0202038c0038d7b1b32377c6df8dcd00be071c2d8944f08660ddc416882922ba211400483a0800f0194026909701963fec06281ff000a0dfc031846924a61cdc30980c1007e04040038ea1086611ac7358eb3008601ec2d880690da2042c49e892f0d1a1bca034ce8b1fae05cc2358ebb1c55010e003804d03fe0014929909701963fec39b8065018a0dfc30980c100864b7c99f85f100e2072403486d11d1651dc7e64071809a425c0658ffb03fe001439b84671cd501a60038063009a49cc0ff8005212e032c7fd873700ca03141bf8613018204040e480691d4251dc7fc4069886611ac2438ba88087018c02681ff000a494c84b80cb1ff61cdc03280c506fe184c060860101c605cc7508e6b1d1610cc007c5b10859001e03d80630a7601340ff800524a6425c0658ffb0e6e0194062837f0c26030401f831f01c6049c02f8153000e3d2c78f8f3509221b44219846b008613248fd80f51056074c768877d1e560244a4b81a9088e05fa003c05f00f6018c29d804d24e607fc0029253212e032c7fd873700ca03141bf8613018200fc18f80e3024e071c2d8808f001e11441be901b1c8a010c08a83a7085e496c08687b50f663bec3be800701220f24822400fa4e6013484b80e303fe001418f803f24a6032c7fd873700ca03141bf86130182023c03185b1038e054c02f807b0922455403e88450f1e041c007877b0f6620a48e292d124b606a40348e391c5610cc1bb4069809a07fc0029253212e032c7fd873700ca03141bf8613018201c4034827909c20e9c7eb407180c614ec02681ff000a425c0658ffb0e6e0194062837f0c260304038940b1dad01c6031853b009a425c0658ffb00ca03140ff800506fe184c39b925324e6049c1f9837501123b940738ef504fa0972031c03f009a425c0658ffb00ca03140ff800506fe184c08080e324a649cc031805f00e2020406a81791bba3f947a3904300f6071c1d384090922454413c827d00d23eda06ac08100e2018c026927303fe0014929909701963fec39b8065018a0dfc30980c1007e0c7c08080e325be4cfc06a8d991bbe36fc00081c7289e1b4408488d722a90356040807100c600fc026909701963fec03280c503fe00141bf86130e6e0c7c071812700f603a47068f4b021212448aa81cd03a6) (q (ReplayFast.packedGroup 6 0x9860ed81ba83a707a40a085610b6e4c5c0dd41a18b3e01de15583ae80e701cc9fd8076805b00b46e783af03424a540ee8707017e43720d0c38727da1d6c37d818a805b0e1c2f783af05ca0b840e982610eae1d6c383870309520d8c86481a1005a3e5215ac63d149d0aae17282aa8563068407b80c71b550aae0e9826112e107b62db85bd0b3e07b2154c32b17450196032840e8057019401542a580ca0b2a0a2c0650289066e032819a8273019409c40b380ca02ca0fbc06503ed02de03280b6820b0194082416b80ca05aa151c065172d0a86032941480830194020429f80ca30ea14ec06528010256032809480270194009418f80ca063a14cc06522390a5e0328bee851f019441d428b80ca51ba144c06526d10a1603293fe850301949bb427d80ca4d7a13dc0650b3509ce032941a84c301942b8425d80ca0d9a128c0651fed04de0328136835701940d5424780ca0e0a11dc065168108c60328af4842b0194184420f80ca2c72105c0651245082603288e683fb019470d41f580ca09820f6c0652479074e03290d8839f019483f40e180ca0382019c06500650736032906e838f0d3455e41ad8e660e4c9ba87ef0ead01ce0398b5f039a2ec40e98077038e1c440d641c79772071ca0f8076839b01cc0e688ad00ee01cc5af8bb9283e071a0d6c215157101ce2a5807300ca06b403b81ed03de1d2438086fb25ae0e5c1a283090b7a073c00b85b9014611520e7c065061216e42ce80e121ea02640e0848308ae073a0f7d0770f8a005a0f6c5750b022e920f3c2c3017d07562c185811385074e2bf89c48393515c2dc411180ca1cbc0c3946e81cb1c5c17d817080ef039403b9331022103960728a4683671c1c38582ff017e42f412d40e580ee04440d9854b1c120194346874b0df6135407285b90b3e436486d87530de506ce03b81110d1a06cc5dc81c916bd07364e28579175d06ce088807700ce15d40d941c38ba24d4a0d9cbc503662d8a0ccc6f3006e34a20c9c687293504460888193175e15cc4568bb08327064c08840738aea01ca0c9c5750af622b45e0411180ee06640e18baf1772044456d940f282d04465ad8bb91766257c551811106da0eb2088d40f164a04440a88bb482230be42e1825902220d6c2b986990ff22ec47e7819309da2eb20e1c5751491066603b81c3175e2d6c5db8bb317722d7c2bc89c5039a2ed40e98aa304b20d345bf819915b5074e34a81c8839b1a1c0e4c949038f0d3456d41c38aea2f145b1834b164e160c4e3834d21e22b7a0dcc69501460a7a0d9c34d15bd06b62ba8bc2833f0b0c107815f28b904ae7c8812b04b5049e032890b0902078c358872f0d06174412489db2912423c0af84591ece4d549a99497003e0b8c09391f90de505de08b81770ddd064e17c871f10bd062603286830d5a1bbc08b8e07162619e41308703017d05de0328733226609843aa4163805a245a0afc7051a42114c725415b8ba21aec34041578e5e1aec3ab407780ee2e942ba8ba280ef15dc03b415597720f745e5415380ca079a09ac6c30ead04ae2eb940c824b0d2456f41178d06226a074c6bb11f5039e1f0850681c709142aa406581c60192035c5c50641019646d80e700d60194074855b0aae04aa074c06b00ca049408b80e8824b04d42b3406b824a01ac08b91ab02a60552092c125119a01ac8d5857b02a9054e2ba815282ab23fc4794153921a23e2092c125112d05463438948826b4ef49e488cc8257229c46641258aae4782084c14d0212257207ace2d04c9019e346894880cb019c03280f4822f1584073410d9d3206f2085d07924310426386850a820f1a4c87c407f814601fa07ac13f02f501ae46080f5069601ac45d40f581c6236a035d1bb00d503a64498583119101ae03580e780ce01940c1406b81c623ac03580e701d2225c12f93ae81d31584479857511f1039e46080e3069a039c2b089570aea259a073c0e311820d34035889704be0042071d09d0aca46b206ac68f129102ee4d3807b8692266a015c0bb00563924180870d00f6051c18e850b00b600cc974856a81832954546863f152102260448d4b277640f205dc0bb05be0ec205dc14721de0c7472480bb0aae45a41d6811b02f502f66f28662805702ec724870721f61c2c386814721de439438a802b01a20114145912f0b1215a442d86630c6502ee0a38e490e1a1422055c6790cfe0b14a31409385860a8a047c3d901b1022693a82851a7902060e0807d9dde06ba03dc2ff1c9101c634883e724fd017e2e781ff0bf101361cd85a28003000402f807102023dec000805f00e20404209862902ae425c00c804d02ee14bc0b392150de21a342db92ce809b000402f80710202104c314815702fe156c26e868d009a09dc378404d8002017c2098071020205fc2ad84dd0d1a425c00c81570c52019412380e10de2091c209817f0ab61374346804d05ce00dc3a540718c52055c37a80ff04ee425c0b4804b121614840bf405f80021054256862b0d3d00164e58a06800318a40028001261650fa026c3890759002638a85431a0d00060268005065a0914311862b000e00240ab930f00be0c6c000405f809605e40389097213e1c541d8810100d216f46838ca119aa0e9c2a44001800a013419992730012055c003817f0002040484084a107ed0006199817f0c52) (ReplayFast.packedGroup 6 0x228c021804d00be0bec1108229039a3c841af4041833e1ccc10585610081010e0018043016618e41b683ed052e0d7c3458161036d03e607c81c081cb0f8c5ab4003809a0d7c02f80b30006010c19480e50d2243c412640e58c721ccc0c380e523664bb417d8f21114608a411083070b92082c38985f712ea342410a9363067d000e026800306bd001e49283d30d821162001cbd10166017c17d86390b92010c45187330e261cec3488b570ace05dc9158007000509364e682cc8357014c02b81c082ef17248d983bd27b1017e0268367270101367c480b2808705a40bb804306be02cc34587330c720dec02f88a3016617b40d58305009905de021835f016618e41bb81b68087010c0598713114617241448ae727020d54194404380860dc429a404386e20d7c1be80b3061e18e40218beb009a0dd40db404d8166016c02e822a80870dc41af837d049a0134451819f01c205dc059868b0e661c4c31c83eb07c60d4410786f70dde03ec021437d81660dc41af837b8c7247ac1bbc5cf06eb1c2c607419f8732067a1b9c3e716ad0dc605988a305120d9e1a6940f06cd0db645186390bf61c242e685cf028a142a0fac3ad0b6e07d42de42cd859a295a1b3ca2f0c9a29021b2c5cd0b9e04ea1b1c0db01920baa1b0c6d515050d7e1af873b24ae294a1afc64d0c8a2a3a14bc5c90e6e228c31c930f07da0f949ed829686b7136c269858c83031cec9884161914618e41ad8161051d001e0b08341000e04540c0435b8e160d6a14fc713114618e4147829f23d50d6e381805e86ab073c2e681aa80bf0d0419f805f181900f62ab803c86a3136426880e084171ccc1cd820a868b1c540a085610a1a16f49308343964207020bbc8a30c721a0c3568176867b0d3457f433b8062007c11742b597da15e44eb401b803602a2059c0b3047f08fc15a823f14990ce60bf81830096421a106c5610b7902ce059820d03ed0cc64f78a0485c71a0c35586ee852f1c540e68296829f059419d40b383ee1ac417182fb0e2e1cdc31c814f048a02cc2e980af0c5902ce45180b2829f0bec38b8737114618e4318862f015e1754059413b829e04ea196ca5d0b02299a184c3030a12141c1f08144860713c40e6814507d2143217cc5d505f104e638481390a110be638485d3028a1422171c2c1069a2b444fe42d5806e46f2166c5850aee274a164c68d271d0aa631786310ba638ea14ccb950afe270209dc13b0065085e2c1857513b907de39d806883ab12c414c41ad945e0d2c50a417d82fa269a0d0c57515bd062e0ea82a881ef246407b417d8b0a2c8a095c4d50b790496591857d165103d648080b983ee16da03dc575164d01e635e86bf01c101de0e081bb24e6069c0be40738d7a457c25387e4801f01cc87e800e805b1ab4341812b017d003e07a807900f6003c039838700ee02e40164077870e17bc38a8077070e167c092875a80f701e40c5800f00f601cc0d6821703410ade1a482d4842f0d244fe41a196524d2419e418b801e4c2c1c580730e2a04960c583aa80f701e400781ad00f6049449a81a0824b0494593407b801e01e403d81a11c1215dc498407b856e06b410b857900f5085e2bc89a6835b01cc015807883430e2c0d0889880f301e407ac073178a003c38a83308173085c07a407980f2003c16682c901e21ccc1c983030172254c0d640f58e2a03d2166c079001e01cc38a92610ac2011c16682f901e21ccc6c582e285f31c5417e81471c5a36ac15890cc85c7176c02042cd8b3e16da03cc07300f20b8c0e9830880f30b2403c82c900e6074c1a6832d13350b2617c82c905990be61648073001e1c5419c8b650e961a3417c433980e60b24187800f06960ce438a90f10e962ca4346833d8afa2c8a164c00f00e61c540a385610d6e1434382870d09e634a496382c9053e0c6a198c5771a522eaa0cfc6b9226504ae0cf812a801f003c1984339934e0c844cd4331930a15e4524432d8af22b7a166c57f05990cae0a3896a8643051c87741c78d76071a186c9a70af22c9a184c9b70af22d8a0e3d2b7082a2e0a078c1c701e101564c285851489003e02a93fb001d0156039805502a705040a942db8716011413e42958b3e1b243ad4239a026440c105c59f0eb1054e38a874b02a61c1427982950375054e285847b0381015600780730e2a1d2c105869702821c543a581c102a61c14381850b258e015411c90051d32032c1d7826f0e9e1a020a9c1bb02a60b2e279829482a7070481487150e96142c963945300aa054c74c870f075e00ac1c5830c841701cc0a0820a852b404c98b8758843b404c2d191028417003c03987150e96070414a83b0837f16742cf838d0415004e1818393072e2a5a007c07321fa01cc009804705c6004c1658073008e003c039804700f243940394047828215840e085bd16421432009c073008e0b8c03982cb008e05041848013001e01e61a682da8027028c0df819d205201e46d5821d00250c261658073008e003c039804702820d346cd82d4808f050438a874b0ac216dc2de80970b3a011a165c07308be0b2a17cc57d16b9071e0e38b1506922b2a165c2cb056e0b6c007834d05c72d942b98b6285b74fa457042d595c215f456c42cb80e605348778b9d145d0b1602d856a856f074c03942ab8e121c3416d41c983b607242dc84790379))) (q (ReplayFast.packedGroup 6 0x3c42b080210e760b5c15d8585054d03c6873836480bf01ec2f4802100f603c40848323004201ec078810900be03c402182b302c104262b08109028e14341e8819502760c341428b3f0af226b20cac109060d03c627e80210e7603c40ca94ce83cb18ec9dc41958e76439c0ca40f180f6008439d82cd0e3a0dec39d80f1032b0db415d4161827e2b240dd82111dde0b442f240f18e7615848738141059a14340ca80f080f7008439d816100f60aa401a8914816b26c42bc8b4680f7008439d837d00f60dfc0f2407b804201ec14c837080f70df40b080210086088c0a382b306be0c0c03d82910bca02d43a1437f8446419a1bec73b15750dc60108a1885671c7439d83fc82c3008403bd35727a100d64508147006900861a58a3f069600840b0822300ee17a4159407782c2008409f941f06e2156c03b437182c200841118c0086bb15a41ae4227844a1a5418d82270e165062113c2250ad20c6c05b870b044d0d76112835c82c305841a4837082c300842f4802121ce05821bdd385160203c21bbc73b299d058639d816086eb16142bb89bc80430d2c010435d8d220c5c385830105fe17f41f183eb00650c1e0a3835c860722bc0a3835f016a393216dc2db0a9a151c57842db95ba150456d42d78d220b5c10f836507ce441c286830712590a5e4ce8577134102ee276872280431cec16d80bb052e0dd41bd8561028e008428492e90a1a1c3427983e706ee073c18d421f9142087c181948a8233171408c437b8776160c519429785b60dec14b89c10b062dea14bc0430e3e0dd41bd829706fa22043cc873e86fb170c42488791c060bcc1fc429789d20a5a1bdc37505e202ea1bbcb8b08910dd61a482db06e326641b6c57915a50da62e185e081770b6c57d403587ce00d41af80bb0a1500862b482250042379c97483ed04750c1e886919d25e503de07b836885b70b6c1b6813f0632366c0dd8707060d0db616d83650cda28ca104c0e5039e08220f4c1c1013a3a0c0f48561117a14321b3c691243a17fa1b2c14106bb1584a0442db9802419451c80430e3e1cec39f888105b608fc48a42db90920d2416d83d1182a50e216dc0430e76227c1e142c5844a15a401083e507da0b12095c23f02550b1611d8316847f305445783e5026d05361f2823a825736ec0a682c51829041609589a90aee26ba01ac96511420d9459a40218cae041401a870b004102d638680b481eb158407a41eb8ac207aa118c38705b5030611f80c082d700a40b5420981ca0822059c231115e02ca071c5d501c50cbe01d92b881cb1734072409386ba024a08dc32f02350d7e2788b8e85431ce415041198c8a04620b5c01d02d50a162a38b0284f7156c13d41058ad204120a4c5ef050901ae390806a826f04dc0a443558af22ba2118c8af04610d46835847c832b151c0ca40279592009c60a43238646160c2ba89ae86472cdc2bc89aa860f0c0411c42f1828e304c35b42c18e1a2e3c05a413b936615e45a440b585fe04ec05a823a856f3f2494d8f9a85530e1414cc57b0ec50a5e1e78b74852322742bf89108213051c82840b3829a0424285822901650a3614882f084970eb40efd2f303be060a09cc70d0e0e44bc19140558e360152092c13906960492119c35703b638dc18c420b8b022c5a0bec17d1662160459c417d8afa15ec5964161860e4e120a4c317063a052411d4139a70e160c9c44125824a2cb42c289aa824b160c2c089a88087010c1af8f89008608fa02ac71d0e3e2d0a021c12500aa010c31c948d001d049639d8003024a010c0784125808601546f28367270102ce11081cc80ab015402180030359015602a802b00aa049402380b2824b010c31c8055001e04e415b8055016618e40218003001e04e40238124817713cc0e740b380aa00ac021863900aa000c007813901660d2405d858515b102ce31c80550086000c007813902f9010e326804302c2015405988a303f904e62e483728167010c32680030c7202cc09c948d06a1058600183548273010c31c80b300aa17241b9864d0006092c03ed0e70282070403e81ba8167192c021864d00062d6405980430c9a192c001805500560a32021c043000618e40b0948d02721efa0b0c1390c96082c0b041f7a02a48cc69784351a7100e62ab84ef01ce051401c41399bca010a095c5850af22cba026c34d1349010e14c812b00aa0d14095804300aa000c451863904ca1cbc358890b046618bc1548631009a3ddc09c412b80aa07dc3258561025629742bb8a7483ef010c001864b052e01ee4d9857f16a1010e02a802b0c96010c325816080ab07dc16080550c7252349c0807b06cf000c1a1c349142901ee001864d0692289202ac055148e0154160864d14d501560018343035a01ec1608055075a0ec415e82eb01f64aba02ac34300f607dc1b3822904421724451863904e6039402a4367868607dc31c922b0d22062a1aad06314810d0e32682c10aea29ea0d0c3430b7901ee1aa81a100060d2403d435585821934001860d0aea4f921a8ca2506924e0219fc58307750c1e2bd80f285770aec4d242cd96360d3456142c183ee0a66451828883ef07dc31c88a304861a34007864b06590a5e1a5829884170d2c160405f80be2cea0b0c003144102ce1a58b9e80bf15d45a4404d8d66104c318404386922822001c0030166) (q (ReplayFast.packedGroup 6 0x6d40f3812c8247048c0aa412d8d5a04b405f41898cfe19e43618f8a811b25ec45a891f11d2253404689688127024c2c2857713bd045e0c48167022e1c0c12d41b7a7662fda0dad07d046a1d5a09ac26f217a04d20d1c1a303b607743ac41b1a17a0b0c1ce803106d504b67d2875481571c3438380ab077e1164a3080dd0259062e2d2890e823f1aec39780e902da1d5a08bc6830d5a045c37792790062047a0b8d06b038500b635687310059059e356802d805a1d520aec0db04e224620a6c3ed029904e60e080a90192440a06bc5d701ae012a091c12302722fda0acc021042d050e092832482730f5c1ed8be282470f641ed8bd68243008419240a785fa08ec06b80a6815f036c06482ec814f1c2c025823a812727442bc8bdc8097115c73b40158096024c72680a7062a0bf41808093002a05ec0b38c06814f2b24049c093024200542ad942a81270ec400a812101260b8405783ad05ba156c0c1835b242d024e1d8809305260ec40578121002a156c0fa40938762048409c895f063a429c00a85590e2e0b7c05383ad0466048c049856904f5024e1cf866300d20fbc0ae809282730ec40908015075a0af41758103242d048e2a98074824300ac4ea40758b7a16dc0818fb30946137a037c06f00ea111421c843f1a61046e5fa901724ee0a42087c43708563f5a037c07500de10ec2198d4a80df34d42209024802b005485d806e802b04fc00a40ed83c6072203ac07501da10d421b8d4c81db352421e905680df005409f806e81c71aac0e140c384fa4db200ac02b002902c634186ab0c8d02be5c580448113022477585b8802b012c00a87171c5a081400a839f063a429c0a180af01624bec03483b102a20eb41f788f102ba08cc04940b1802a02bc0528662815f081418b8707002a1d049ce8205075a0ec415e83170e0e1d0417f870b214e0054057906b0c2a19e4340868904dd02be10283ad062e0bfc19494750e0e1c2c8f28014814b1a144a44075a056408c2218d3280af01641fa4015809601d400a871700de015c0a183170e0e1d0438581b7073e37941d883ad05ca0d5c0528d2907de05740498043050a2982049cf3f1de637542758d3480af015c037c1f70759015e18a813300ae01d400a839f0e2e37941d883ad05ba01bc0c181b1012602bc3a385430b7a150c452835a815f0cdc3a3830f04520304110829e81270cdc19982dd05ca024c05886e50b79024e19b8333012602c435980af0b1a218c45440b18c62038c0b840938dca316c318406f802a0ec40768717002a0ec404980751bca3ecc058805705921bbc2dc868b1dda01bc0c540b1802a01d40998de507620eb404980b100ae1c5c7d980c301db1b7c4a440afa7ae189405740c38c621bbc2dc868b095a08bc018841481630c5402b87172212401c92783350d164cfc14e83130185024e03a91f10acd01d61d880150dd2252200ac015131e160c534406f97020fd2025d0ab0095005600a804b2156005610281b50e76005403a824c802b06d4102828f001e0c740a1831700860e7c1d8801507de23c40ae83ad1e7e375469a835709d63bca00ac31d02860c5c17f830105e6429c19480430e760e7c38b830f21ae02c42d383ad12be046c0498357057a01143c38273019a03ec081894307661d4c09c8055083602241e88e610532092c154806f054e10ac3b883691a3a3f147cc8f09021e0052058c5430ace35347ae8f831f36077c197900f0ede44e49724075863a050c18b82ff214e0ca415a406f80de02c4076803b03f201d40ac821881db095c1938e631cb213ac6ba40b1838a02c401d80750ee21dd43de87b9043603b409140b19e163b642758da680df0484159803b03f208643de82970ee202c403742b384ae0c9c73c842b1ce9095e1a7929b0fee25b46d44121838a0acc01d82970432086c12b8123024213ac6d742978f821ef43dc877101da0a5a147c1b5059a47041264229863e432c19982b68363077c0d883a8840b081416b8205044a0ec41d682bd05d6033438b8221045207dc18a81330206031414782d10412503c88482bb0836062a15dc72f05750b5e2fa8948831702240c542d1840a17c44a44205836a0b341d883ad057a07dc02b82d1045e0bac9278031020608141fa84190112003a168c29307610b3639d8662836b06d410bc21714d90aee0b88632840b08bc01882050e5e4f62025c31d0096512c84b42b586ce0d741f1804504e505c605790a902e106c60c181b125e50a7614e83bf04420fd2159cf6508563da2149c293129107de18c811b02f507ce692841f1a4d06d60da89d481db03b40f9408983ee022214bc961052d0aa64b082a7854e110c2188dda854f092c2158dee8533351469186671a9d0a5e6ce842b1b310a4680b9262850b15dc53e424ba08e40dc3338fb8842f160c2ba89de836b0ec43958565036a494c12541e9857e1b220cac2970b0a0d520b0c1610b0a15dc4ca4161932615e4554413b86ea2db42bc89b8823326242ba8986821305040f440f1842e0ad203dc98b0af229ca02fc71b0e3a2e2201ac71d0231008601a8021144500d60108035064601ec078855b00be04fca5140f18e7603c419f803506e103c602f813f03760704777897c80bf0ddc01ac05f00f600840788109006a0412084c02100be01ec0788109007a0412084c07b00be) (ReplayFast.packedGroup 6 0x44474680f7022300b4030800c805b0034016807d022d03de1a4817c805b00b438a800d03de054a016c02d01ed04160ce8131037503de082857b02b5018634a8f8f03e241dc38080f701463a0c0de81132026018207bc387072e4fb40ea875680c307c4030875880674adc7a8826d006503b609e8a98819702644a7402d801a17740168017018616742cf8959013208c41d6402d92021a1c3e286fb01da16742cf802d0196026426b90f50382072402c845707e900b6118802d0265030e48085b91286044426780c281db24042dc8943099e0a2a05ac0b505b2050a05ac9010b6e0ebc8e181be809b052412e401b9096006c881400d816a1cec040804d06960d2456985790019013605a873b0102013205ac015016a0d2407640b5816a0c8c9ac8561041a17a42cf81fb0671013656980f70af201320adca19069228020acc4d50d0e1aac0cc414984da052205ac0b50afe056203dc07b0afe07e20acc573135d055e963942281d3055c074812482af0ca4056400d801a2662056c0e902ae02b4518415781d21cec2c283ba81d3503c0744155a7822822074c01501d1012e2eb804a81cf13c40734151a1fa02020a6c8ad0101050e48081ec80131c44004413f855e298209dc087048e08d209bc1bd0382044c809413383e21d5a005c663001504b65bc8ee081d715f4579402b8266041c01580eb026604b402381358e762dbc5794133805603ac097cb930b020ab45b540d7a0ca0d3406b412d81d600ac092412791722312092c13b069a0652090c5570241017e38e871b067a017a090c4ef11fa097c60583e50a0d006e00d895881d7503c075411f82f203e2075c05d01d601f4015811783ca0d2408b411b8e0a0b2a08bc9ff0aee2812082d411140d03de4cb8579158903b6163897e81d700ac074c10506920652071c34915ad035e57e854f27f900fe075803e81ab46e44b040c78f320d3416d40b78d0a3762015cac90652005439d802a81671a0c071402b862e00ac1dd858316f900ae0a6802b0041020600690f10101014e0dd81c100a604e2055c9f10af627b2053c34102ea43ba052c32113a900be2e88193005d020604081470231023644a88be805f0234017409f826a09d2046c0e908a6056a044c0890b4a0b9c069818e811303245d04081a1de0032033c661001e046c097806f001d003600a800c80ab1744323402f8ba21aec13190ad26a90036006813f005d003602a871720ee020400682fd005e03dc044942500cd02262d0800c81031ebc02a406785fa4eac0ae82b080ab00bc0498147024900be6cd800c805b1b0c36080e0801b0054006402780a60a32008c1b114b5003600680d5002200840068067278e02340088021001a019c1a2830a8023009c00680670e2e049c08b8010804f3e240064011805a059a006c08d027e00bc741802f011a003439780550102009c008813f2052088c1af82c10cc60c6c06381c1013e493c15193d8810304fc38b81c1037608e4180831b23a2031a02ac7af00a90036013808d005e003404083030021020632d808d027e1c5c3a580d70382003c23d847924e60222006c08d005e009c052813f20522b240558211001900be01393c7011a04fc38b8901038206ec0d38081013a474405b8317005e1c1c11c4081827e06bc0e04055804e023411f830a804f023409f8021004e0c6409f90291d06029a013c021011a04fc013872f0ba21aec08f8637211e056c0ab82c304c20e72013c081011a02cc0138b6b06960792013ca8721ce01541e19069276e009a059c081004202345e880b3058a079a040c021011a04fc38b874b0f8a035c0dd86890101035e1ac80ed239d02ae05580d7026d04761c686c681bf298c2bd8a72815b0d2c50b408d8232088c04680df12be024a046c0df011a02b439785d10d121aec33d94410c8d037e00a80df011a0474397812d13b6056206fc01502420234240890b03c60e7406f85a5011a0484485848103c60e7406f816d0d621cbc38b814705561ada090c015023b0234397811d036a04840d182e913ee2a4c516899106f229f412c818d1dc50486056811d802a0234397811d025a276a08ec08d0d761cbc0ed86630d0a05c4489408d802a0232052c569044e04cc3308208811b0474052808d12be048208ec155014a02b600a80208157089416940a59166023600a80a50042085c0a1808d028e0712052c151011b04740a1808d05fe1c1c38681b3026a0ba432d8a87015627dc05680a5061502b618a80ad001502ae092808d028606cc543865b05d20bfc38381350e1a029418a80ad00160582052c50b063a077498a408d802a1ebc0a1830101560c540528021011a073c97481208157050c38b80ab023b00840fa40ab8e161a14055811c829b27240a6811c8287005418c81470e2e050c10b87c5004107e62b9898883ef01ec0d8c5730afa296208cc1190af2160c531400d801a2a520b3c6830d5a059c381825b0cf206c48d884a9281a169401880db04dd07d653e85791321045e35681170cbe0b2208bc7170cbe045a0f9c575169d00365498a9113ee28b41bc800c83cf1a142e581890cc2093c79891431e2e001a0efc0db01ba0e3c14a41dda5d20cea076c35901da1d2a0edc11f04c5043e5ff810f03e5072610a8482814f2a6405341c5808a0b020e1c147042d05561788aea825b)))) (q (q (ReplayFast.packedGroup 6 0x503c5a9808717321c74001873b0022018c2a3934d110a1db401782af098216048368b93013a0dd201aca37069a2812017c005281e00643d7816e804700bc04e4019804600443958019013a0c2a00cc0110e5600640118083005f05041f388e48047503c00c80110e56264401a80230ab6066c02c8bd902d21c4c348836724560fac01c8a9f048a18740324023806a006402d940f00221cac4c88059281e004400c872b13ee2a541bc82e9006a17244c8869100c601041b38b570422441c02f8639009a12d426784d70db221bc3ee8583050e0a0c536808b04a615842428023005d01361a8810e80830f9c0264035803200443958f890cc2024c4c88071009900be020846080330044002872b15190046039801100c6004452580110ae615ec2be8a47002201ec0178ba4802301cc03c8019002201cc042940f010e0a24082803502422e6a01ac54f000623b444288550e361a2c0cf873317320ffc04781d70b8a00d43078699046e1d5404b8088811f1ccc35680bf0eaa244c1cd9434810f29041a68a0e810b0064002940f0ae60212038c0710b9e0dca00cc01900e601e6a078af280b71cdc99f865117b205dc02d941c803301cc00c407181ca0514038401180e601e40088af280f31b2c03980050ae615ec2be8a7d0006153c0088b93027e05bc01e8b990e3a1cfc442876d00f228da008c033002200bc03d4085a6ba2c12039c36f006500e61f183eb041d002e1288482800b00e487880050016070c877803880cf04341d840398072019c002800b0bba02140848a6d000a002c039408580ce00e4002800b008e020a033c00500162644005800500cd020e53680738aea29f2033c57914f901662c2813e809b160c5364039a81e0014579800b003315cc53e40058e5600141b7871120ee2f42009d0e302ea0bec07583d4800b00142ee872d21c60bec3968197014d0016a07872d000a0dbc01c86550e8243b431c804d13aa281c5328a6f1502004c00c8a28807317748f890ed0c72197430085dd001e27545e880ab06c206a40098463009a281c51c8a6514520f6c01c84c526e101362b9857b14c5006617b8018800b1cb487d85dd000a15ec500821313d9006627380188073084c9008039109e04a40e54039a4022124437884f0fc2084c1679371053641849f182870922095404886a910821e0a014d06b047a1212011c165030500663908e5e8017008c06880c501060064043802900b2000c39d85dd045e00e445b890101d23824175800a807300e44ea8901004500e6011808327ce01ea011d40f004500ce06f85730aea2992017c14103764f9c076835f24e605ec0d38381009a0992011c02300b217740178197010900be01185e90046177402c8181005e14d401c8305048a2a7a017c4ef0aae439c38a81690e7203a405092c2804700bc0338022805f0c84011c02f1732031c02c80030e3a1cfc440884917262f4c1ed85750662008a017c033269200ba019cb990e3a00cc017805900061cec2ee8bd30cc6151c03980a302260ffc08240738e7e22143b6873b15e601e457d4033805e0164001873b0bba05041af8073068a035c1168b9917a61c74052808f0bca075c01981050cbe1064059c3ff1ef100ce39b8033049241ac05940a5868a1cec579834d0ae62812039c02f02820164001807303d649cc0e0407397322f4c2a3871d0e7e22143b688811092177439d866315e601e404785e70bca0f440eb93bf0d0e39b438280730209023e2ee86dc80f30d3450793f913c9010603c8f50805f00bc0208067a1e20462020c12f005f01642ee808f0ac200bc1958147170e1432017c08f00b21cec2ee809d01d215840ab85070a1a13c40a281ff0402052c0b980410a0e13c438680670e2a43e40178696813b050407c81ea811f0c8409a4059817a016203fd273212e013c2434059a81e016202fd27322d204042434059813a000c2ee805f024e01fc0b4808f0ab62f4c0528b930a9a0f6c683902b02fe015c02c803108220192052c1d905420914152408f80fe017c39d8af317361cec57981270e2a13bc120857d007204fa03fc12700fe1a3c02f809d048501fe5cc871d024e017c04e80030e7603dc5e985470e7e220441a808f01462e4c58083db09ce075c27f858301b20844188807f12fd028e39b856101ce0be49ec82450611023e5e985470e3a1cec2ee813f0b02023c5c98211021203a2039c073038d017e07b85e900be03dc00185dd01462e640828bd30212151c5c9873f07b6042a051c05f01ee02740018b9917a6151c051810507fe029408985831725044e2b080e703c1041651e834d1415028e0748211014503de09a869521f20602052d37d1305028e39f8881109239b40478b7115d9027604e80a50e76177405183950cc5027604e80bd8e76020204ec73b0bba02f4052873b17321c740828b9301ee02745e98b0103ae0564088c581027d041609380a50bba010416640eb90e60d02052c0eb21e20292075c09d01d637940c040eb813a1c54694873b1bca03ac09f40f78bba028e39d865e813b1cec2ee8662812f0e6c0a740338ba21aac019407f81461a1c0dc807f1d0606f41338269268e044c17784831cc2121a019c0ed020a00ca030c015005b00340168097120207f40308116812f00b400680f70282439c9f390e9012e3bbc04e931e81ef) (q (ReplayFast.packedGroup 6 0x51042dc83ad05ca020c002813a809f09e4004804f00af1c4c38b802b805a00aa027c0270e261bf437d87110c7201a406082e327e643440c8404b85720124013874900524204835887b28e200c4a2b824904e1002e00a87130e2a1d246808c39083e33a41f7925502d6013c00540098116005401387130e2a1d2402c83ef0052019400484310dd630a413f8c248013022c02c80530e221c4c38a81b700a6012c389871524aa0fbc13c874900ae0efc241800900c6005c0de895920260eb40574009804e1c4438a84d50dda002202bc7110e2a009c001871300ae0fd402781850ace4c9c031c7110e2a085a025c7130e2a0fbc388804b00ae070410b405981160054013874900c601640148065084601aa02cc0270e261bf438887150e92048c033806520d619fc0018059065901ae031808b0e92019c243806b04fe0144668406b80a232d2033c0150842109413c87130e221c5409180e900ce09fc658811f1849019e667811f18510196655827f1991018e654827f198d017637d802b006e0bbc15e82bf0ead014e3898717005901463898711297d009e04280270093000c75b4041805a21c465740398e9201fa01acc25087a32a2009c2d5002500ae38987110e2e01c2013c71504f600ca012c02d10e1006e0038061006a15d4013400f801e018400d83cc801f003c37d87c5004a001c015873306920d3410540258e4e0c2c00dc00f0df61f12007c0490082006c393873300421cbc548803900661cc4426802b0e32003c8488a8700a203bc02984cf09ae51c4118802500ba16cc9b64025968a30146018025156d017629f8dca80a700cc02880ef0e5e1ccc01080390e4e01245439091001e2a4439880610b723bac438822d016629c2024c733004200e4019872f0e4e014426a868d00921d349c940418e4e1ccc01080530055006e39387310e5e1ccc0158021109a00e402e8a910036018438c800f00820f6c31f85e105ea07ca02ec02100a701842f140518e4e1ccc1858021800e008201cc7270f5e0c2a015c0610e4e1ccc39787310e3200ac7c480271522213457c8be9167a2ff417a803917f6171443c885100d62ee201cc02b0df65192015c7270df6009c0159077061500ae393872f004e2a445f98733167a1cc45f4806115f22fdc2e080bb108e2ad410994331771009e003807a803717042e28c18800f023c02e808f0f5e0194047871300c200ac9fd800300361a142e5818902be04b4101809f000d006e9fd8003008a00e4047802b00ca1c4c00d80270e9606ac028820300ed009e00180ac80374fec01380cd01ba006c126402780a60e3c013824c80a7023c01c8f8927f6000c01580650e261d5c1ac80630b92014a031c1e9075d00e60fb803900f9014e0308d3f010d00e69fd808f0056018469f80650e26014c0d58063028200e410e8066810f00e40438a9a804f023c01593fb0762009c4ac40778e26018487c81cd0bea17ac2858115153501969fd809d0e0a01dc04c808f00561a14381818900ca3e24397873b0cc21ca2032c56100ca141a04ec09d0e66023c04c80771f121cbc398870503be093410685610a0e07ec8828182813b023c04c802b00ee3e243978713016e1d2c9fd81ab03be256407e8e990b721d441d740998f5e023a03bc733011e01843d780e300ed025e06590d481230a0416f80908013159c0044093830e047439784d7042a02462cf828a811f01840164087a20e34fc27c40838ba202c203ac9db25f60302039c8ad011d0146382870d26b601cc00e805104e20d4c08d407389e601d428081c1037601cc74c91c2805f020c03080870e7600ba043c061012d02061d6838f003501f687c803280eb02d403a808680c30534047808080bf1c74580402d805a017a01ec003006600f4030810716190186048806100f900f601e807d811e2c3a01ec9a30e76000c0498b0d006600f403e40978e76024e001806101e502460018a1f2852281a047c72721c6158c019408d99e202262128ce8810f16dc2de859f01fa256203ac715070e099403a83ae810b1c4438b805a809b52dc8f7804c8107000c030402d800600b40aa407b80062df203cc003078501ce09c81a480e308b44388cb480c706ac115401580e2018c00a403d807a03b40a093e703760264777931e802b01cc00a89fc80e342740388565149501ce03989fd145e000c1a38a1480e7000c0d68a5500e622b4525407382a21392038c56309c90196a3090830b69018e52a80030685017e00187be80b7000c48a405980c20082026c48b08ca42da01cc1630405004e06d80c905dd0016258924a8007004c878800317160bec06980d1019e031400280810e6642748f888b10ad2194c48d834102ea0232009d40f0072000c87680128073000ca0780390e56004a01cd40f0006001401c88cf1bc6004a01cd40f000600144678013261a000c0698005281e233c009872d13920344067818a8027049c46e40038026000c01c930d010100e60018039000a43c40a380f08027000c040800300721cb40098328807343bc001c0390e56503c0018011803215d40084003800a00e4395940f0082000c2b0821f002215dc09f404182de2a3201cc073281e2bcc017c573002100665c98a6c802300d453e4003802217a4a0780190022000c0178039068a04ba01cd40f003200bc09240038032) (ReplayFast.packedGroup 5 0x432f80c11872343407f9097003a007c9538419198633c4304802d152100060008009004e1c4c37d87110e921c5c0288663006e08b400a805500821c4c38b822d0e2203fc3759273007200fa00ac71300021c443318037002a00960018276802b1c4c38b822d00121c4402040018012009c38986fd0df61c443a487170c5e4e948358679000230e40348043006e08b44388c24800303fc84b801f0001002601d80270dfa1bec004810300a24204a3884a10062005426f86e50c5e000c86b40158e2600ec013800900a21c448358715002a4b7402b804f0ace09ac034947102060124029809300b90026013803b20d61d24012800900510096012802b004e00ec835806d000a005438987110e2a0fbc03785670b4e00d4034803713d500d667d8d01009a33a2012c02b004e00ec83587130e221c5423183ef004a00dc0348cfb1a02119467440258e2a1c44389846307de1c5c116803501160092015c027007641ac38987110e2a1d2438b86630cbe00dc124822d005600a41f7803f807e0096012809a807f001400a80270e261c4438a8aa5155e2aac556805f154d00ee0028015004e1c4c38887150e2e012c02c8ced24de110c22083ef19e233bc23186630ace1b2c01b86e30b4e08b46798cab006a124401d803e80b3012c00280150e261c4438a8717085610c42128d0119c6198c1f7803708c608b406a8034809701440368005002a1c4c38a804b07de118c02c88f708ee035462a40598e261c541f78463000a0054221843119da11dc06a8c4a809701b4025808c800b1c4c38b8279045a001202bc445087633a2027cce5087a341a025c04b250a30ba025c423086230b2004c93308f900160028279002a1c4c38887150012012c07f86eb24e600e46248c4f024610cc074811f18a1012e13c8005001200d438987110e2e01060128c24806b005401387130e2a1d240158c4f085610dc6258c4900520fba015c7130e221c5c02080150e261c4438b842b086e11040158025195500ae07d80270e221c543a4906b126611f467280a90ace007c71d85b88013001413c8015004e1c4c388871700a20024015804b00d201d43728043274a21c496e84fb0069012e13c805100ad00ae0288015004e1c4c3889471018233c462a92731642022461c400980a21c4c38887170056040c15c82eb0dca014401386fd0df64e94317906b040e3e52002c2790e261c4438b808b00120ae4002810300a2012c17586e5274a00ae060802a800b002413c80270e261c4438a804f0cc6197c00282790092009c38987110e2a1c5c02988711962016c05c8542800b159c01386fd0df61c4438b800300b6))) (q (ReplayFast.packedGroup 4 0xc0198005281e0114000800e8007000c0064011802a0c3c008401580c20052003c007002f018400f8015008e004a00ac0150039000e0018687002d000e00193fb0012018400d800d0d2a15dc0138020800f001c009401b800a006c012401f801600f2009c013003d009e1a38026803300242bb8028800f001c00c4029800e2982013c007166500960038aee8043001c5b9401f800e264200ec00715f1005e00380170f5e2a32003c003000d006600e801901ea00141854019803a0c3c00f81090031007e187801d000a044200ec30f003a4fec0238010803b0c3c00e81d30021007648083b1075a007c00e8080803f0004023800f8186003c2ce859f26b6025c070401d81f604da00dc5770011000600087c4800f001c010400d80021d2a003c00128ca006c0068141000e00bc0068561182204240d04007800e1cec03c40158aea0022009c5790011002e2b9800980e629f40038003143a29f2002d07700031c5c38880010762016a000c009000200143898711018201a401b86ab008627da004c0010e261c4463d800b0012009461c400b8012009c37e86fb0016004c9ec8c39003e4262009c8f50001002e00080090092009c38986fb0e223e5c32f8cf1187249cc929800b012a1b9425281d1002602441b140018012009c38987110e2e) (q (ReplayFast.packedGroup 1 0x15cc00380050002008c579400b802604ac00040078006005c0038005001625ba002d3fb000200640a98012800300040094003800a0062000c0110032) (ReplayFast.packedGroup 0 0x18033115a0002001d0fd0003000c00580090026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39511 : (runProg 6 (evenMask 217) (s39511,get4 s39511 0) p39511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h76 h80 h84 h94 h100 h109 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39511 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3609,Z7778,(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R (R Z5078 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1777,Z5800,Z1777,Z1777⟩,⟨Z2613,Z7052,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R (R Z5173 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1973,Z6218,Z1973,Z1973⟩,⟨(R Z2771 u125 125),Z7231,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4316,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1271 121),Z5388,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2166,Z6682,Z2166,Z2166⟩,⟨(R u121 Z2953 121),Z7385,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z4906 u20 20) u84 84),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1580,Z5614,Z1580,Z1580⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6913,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3376,Z7559,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3665,Z7806,(R u65 Z25 65)⟩,⟨Z899,(R (R Z5096 u20 20) u84 84),Z899,Z899⟩,⟨Z1820,Z5966,Z1820,Z1820⟩,⟨Z2652,Z7111,Z2652,Z2652⟩⟩,⟨⟨Z292,Z4072,Z292,Z292⟩,⟨(R Z1128 u94 94),Z5240,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2010 71),(R Z6342 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2847 u63 63),Z7265,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4428,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1343 28),Z5437,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2220,Z6823,Z2220,Z2220⟩,⟨(R u57 Z3032 57),(R Z7438 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4944 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u28 Z1611 28),Z5648,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u127 Z2444 127),(R Z6943 u80 80),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3427,Z7635,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,Z7828,(R u1 Z41 1)⟩,⟨Z943,(R (R Z5124 u20 20) u84 84),Z943,Z943⟩,⟨Z1836,(R Z6042 u80 80),Z1836,Z1836⟩,⟨Z2671,Z7153,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4138 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z5317,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2042,Z6434,Z2042,Z2042⟩,⟨(R u127 Z2865 127),Z7284,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u76 Z479 76),Z4516,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1391 u92 92),Z5474,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2245,Z6870,Z2245,Z2245⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7467 u80 80),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z4985,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1694 65),(R (R Z5680 u100 100) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z6986,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3493,Z7675,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3809,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1048,(R (R Z5146 u20 20) u84 84),Z1048,Z1048⟩,⟨(R Z1923 u109 109),Z6118,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7185,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z333 71),Z4196,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1223,(R Z5356 u100 100),Z1223,Z1223⟩,⟨Z2080,Z6606,Z2080,Z2080⟩,⟨Z2910,Z7329,Z2910,Z2910⟩⟩,⟨⟨(R u76 Z522 76),(R Z4624 u109 109),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1487,(R Z5589 u100 100),Z1487,Z1487⟩,⟨(R u76 Z2281 76),Z6893,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3318,(R Z7486 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z749 71),Z5039,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,Z5736,Z1743,Z1743⟩,⟨(R (R Z2581 u54 54) u58 58),Z7022,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3534,Z7712,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z7785,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R Z5082 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,(R Z5826 u109 109),Z1789,Z1789⟩,⟨Z2632,(R Z7070 u80 80),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3866,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R (R Z5179 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1977,Z6238,Z1977,Z1977⟩,⟨(R u126 Z2807 126),Z7240,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4330,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z5394 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2185 u110 110),Z6698,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2961 121),Z7390,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z602,(R (R (R Z4913 u20 20) u84 84) u109 109),Z602,Z602⟩,⟨Z1585,Z5620,Z1585,Z1585⟩,⟨Z2402,Z6920,Z2402,Z2402⟩,⟨Z3384,Z7599,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,Z7812,(R u65 Z29 65)⟩,⟨Z910,(R (R Z5108 u20 20) u84 84),Z910,Z910⟩,⟨Z1824,Z5982,Z1824,Z1824⟩,⟨Z2658,Z7120,Z2658,Z2658⟩⟩,⟨⟨Z296,Z4084,Z296,Z296⟩,⟨(R u7 Z1137 7),(R Z5260 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),Z6370,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2851 u63 63),Z7270,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z460,Z4441,Z460,Z460⟩,⟨(R u28 Z1350 28),(R Z5447 u100 100),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2226,Z6833,Z2226,Z2226⟩,⟨(R u121 Z3046 121),(R Z7453 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z652,Z4955,Z652,Z652⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5660 u100 100),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2459,Z6947,Z2459,Z2459⟩,⟨Z3443,Z7639,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,Z7833,(R u65 Z62 65)⟩,⟨(R Z964 u84 84),(R (R (R (R Z5130 u20 20) u84 84) u100 100) u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1879,Z6070,Z1879,Z1879⟩,⟨Z2678,Z7159,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4150 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z5321,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2053,Z6466,Z2053,Z2053⟩,⟨Z2874,Z7292,Z2874,Z2874⟩⟩,⟨⟨Z483,Z4535,Z483,Z483⟩,⟨(R u28 Z1398 28),(R Z5482 u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2253,Z6874,Z2253,Z2253⟩,⟨(R u126 Z3204 126),(R Z7471 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4995 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),(R Z5691 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),Z6991,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3501,Z7683,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1056,(R (R Z5153 u20 20) u84 84),Z1056,Z1056⟩,⟨Z1931,Z6154,Z1931,Z1931⟩,⟨Z2738,(R Z7194 u80 80),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z337 7),Z4248,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1230 u84 84),(R Z5365 u109 109),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u57 Z2089 57),Z6622,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2917,Z7346,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z529 76),(R Z4644 u109 109),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5596 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u46 Z2297 46),Z6897,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3326,Z7496,Z3326,Z3326⟩⟩,⟨⟨Z772,(R (R (R Z5061 u20 20) u84 84) u100 100),Z772,Z772⟩,⟨Z1756,Z5759,Z1756,Z1756⟩,⟨Z2587,Z7026,Z2587,Z2587⟩,⟨Z3548,Z7718,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,Z7793,(R u1 Z16 1)⟩,⟨Z864,(R (R Z5086 u20 20) u84 84),Z864,Z864⟩,⟨Z1805,Z5841,Z1805,Z1805⟩,⟨Z2642,(R Z7077 u80 80),Z2642,Z2642⟩⟩,⟨⟨Z269,(R Z3927 u100 100),Z269,Z269⟩,⟨Z1114,(R (R Z5185 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u7 Z1987 7),Z6286,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2815 126),Z7244,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4344,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1302 28),Z5405,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2194,Z6725,Z2194,Z2194⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7411 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z615,(R (R Z4919 u20 20) u84 84),Z615,Z615⟩,⟨Z1591,(R Z5628 u109 109),Z1591,Z1591⟩,⟨(R Z2422 u63 63),(R Z6933 u80 80),(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3390,Z7619,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3694,Z7817,(R u65 Z33 65)⟩,⟨(R Z914 u84 84),(R (R Z5116 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1828,Z6006,Z1828,Z1828⟩,⟨Z2662,Z7124,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z304 7),Z4100,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5269 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),Z6386,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2856 127),Z7274,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4472 u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1381,Z5457,Z1381,Z1381⟩,⟨Z2235,Z6858,Z2235,Z2235⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7457 u80 80),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z657,Z4959,Z657,Z657⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5665 u100 100),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2472,Z6965,Z2472,Z2472⟩,⟨Z3449,Z7665,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3786,Z7837,(R u65 Z66 65)⟩,⟨Z969,(R (R (R Z5134 u20 20) u84 84) u100 100),Z969,Z969⟩,⟨Z1895,Z6086,Z1895,Z1895⟩,⟨Z2693,Z7166,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4172 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1203 u20 20),Z5343,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2059,Z6486,Z2059,Z2059⟩,⟨Z2888,(R Z7300 u80 80),Z2888,Z2888⟩⟩,⟨⟨Z491,Z4564,Z491,Z491⟩,⟨(R u28 (R (R Z1419 u12 12) u20 20) 28),Z5488,(R u28 (R (R Z1419 u12 12) u20 20) 28),(R u28 (R (R Z1419 u12 12) u20 20) 28)⟩,⟨(R Z2267 u12 12),Z6884,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 Z3256 127),(R Z7476 u80 80),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z720 7),Z5010,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R Z5709 u109 109),Z1712,Z1712⟩,⟨(R u121 Z2544 121),Z7011,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3517,Z7700,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3828,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1072,(R (R Z5163 u20 20) u84 84),Z1072,Z1072⟩,⟨Z1954,Z6178,Z1954,Z1954⟩,⟨Z2757,(R Z7198 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z341 7),Z4264,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1234 u84 84),Z5373,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2117 121),Z6646,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2926 u128 128),Z7373,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z545,Z4668,Z545,Z545⟩,⟨Z1556,Z5603,Z1556,Z1556⟩,⟨(R Z2321 u61 61),Z6901,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3352,Z7520,Z3352,Z3352⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5066 u20 20) u84 84),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1760 u100 100),(R Z5765 u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2599,Z7030,Z2599,Z2599⟩,⟨Z3570,Z7723,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,Z7801,(R u65 Z20 65)⟩,⟨(R Z888 u20 20),(R (R Z5092 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1815 u100 100),Z5858,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2647,Z7093,Z2647,Z2647⟩⟩,⟨⟨Z288,Z4060,Z288,Z288⟩,⟨(R Z1123 u94 94),(R Z5214 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1995 7),(R Z6326 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,Z7259,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),Z4372,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5433,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2206,(R Z6787 u80 80),Z2206,Z2206⟩,⟨Z3018,(R Z7433 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z625,Z4939,Z625,Z625⟩,⟨(R u127 Z1597 127),Z5634,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2427 u63 63),(R Z6939 u80 80),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3418,Z7625,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,Z7823,(R u1 Z37 1)⟩,⟨(R Z938 u20 20),(R (R Z5120 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1832,Z6022,Z1832,Z1832⟩,⟨Z2666,Z7145,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4128 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),(R Z5290 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2033,Z6418,Z2033,Z2033⟩,⟨(R u127 Z2860 127),Z7280,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z473,(R Z4494 u100 100),Z473,Z473⟩,⟨Z1387,Z5466,Z1387,Z1387⟩,⟨Z2241,Z6864,Z2241,Z2241⟩,⟨(R u121 Z3060 121),(R Z7463 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4980,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u1 Z1672 1),(R Z5670 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z6981,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3472,Z7671,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,Z7845,(R u65 Z70 65)⟩,⟨Z1032,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1032,Z1032⟩,⟨(R Z1919 u109 109),Z6102,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2713 u100 100),Z7174,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4180 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,(R Z5352 u100 100),Z1210,Z1210⟩,⟨Z2072,Z6586,Z2072,Z2072⟩,⟨(R (R Z2904 u54 54) u64 64),Z7307,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4592 u109 109),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1464,Z5496,Z1464,Z1464⟩,⟨Z2274,Z6888,Z2274,Z2274⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7481 u80 80),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z5019,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,(R Z5725 u109 109),Z1724,Z1724⟩,⟨(R u121 Z2551 121),Z7016,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3524,Z7706,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3835,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1076,(R (R (R Z5168 u20 20) u84 84) u109 109),Z1076,Z1076⟩,⟨Z1966,Z6202,Z1966,Z1966⟩,⟨(R Z2766 u125 125),Z7210,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4282 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),Z5380,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2131 u109 109),Z6662,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7379,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z587 76),Z4703,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1576 u63 63),Z5610,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6909,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3359,Z7550,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5073 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1764 u100 100),Z5781,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2608,Z7045,Z2608,Z2608⟩,⟨Z3593,Z7769,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,Z7782,(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R (R Z5079 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1779,Z5805,Z1779,Z1779⟩,⟨Z2619,Z7056,Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3861,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5175 u20 20) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1974 u110 110),Z6226,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z2800 126),Z7232,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4318,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),(R Z5390 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,Z6686,Z2171,Z2171⟩,⟨(R u121 Z2955 121),Z7386,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R (R Z4908 u20 20) u84 84),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨Z1581,Z5615,Z1581,Z1581⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6915,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3378,Z7562,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3666,Z7808,(R u65 Z26 65)⟩,⟨Z907,(R (R Z5098 u20 20) u84 84),Z907,Z907⟩,⟨Z1821,(R Z5970 u80 80),Z1821,Z1821⟩,⟨Z2655,Z7112,Z2655,Z2655⟩⟩,⟨⟨Z293,(R Z4076 u100 100),Z293,Z293⟩,⟨Z1129,(R Z5248 u100 100),Z1129,Z1129⟩,⟨(R u71 Z2012 71),Z6350,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2848,Z7266,Z2848,Z2848⟩⟩,⟨⟨Z436,Z4430,Z436,Z436⟩,⟨(R u28 Z1346 28),(R Z5443 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2222,Z6827,Z2222,Z2222⟩,⟨(R u57 Z3033 57),(R Z7440 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z649 u109 109),Z4945,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 Z1612 28),(R Z5653 u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u127 Z2446 127),(R Z6944 u80 80),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3428,Z7636,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,Z7829,(R u1 Z42 1)⟩,⟨Z956,(R (R Z5125 u20 20) u84 84),Z956,Z956⟩,⟨Z1837,Z6046,Z1837,Z1837⟩,⟨Z2672,Z7154,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4139 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z5318,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2047,Z6442,Z2047,Z2047⟩,⟨(R u127 Z2866 127),Z7285,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u76 Z480 76),Z4520,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1392 u92 92),Z5476,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2247,Z6871,Z2247,Z2247⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z7468 u80 80),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z705,(R Z4991 u100 100),Z705,Z705⟩,⟨(R u65 Z1695 65),(R (R Z5681 u100 100) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z6987,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3495,Z7677,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3818,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1049,Z1049⟩,⟨Z1924,Z6138,Z1924,Z1924⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z7188 u80 80),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨Z334,Z4204,Z334,Z334⟩,⟨Z1224,(R Z5360 u100 100),Z1224,Z1224⟩,⟨(R Z2081 u100 100),Z6610,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2911,Z7332,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z523 76),(R Z4628 u109 109),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5590 u100 100) u109 109),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u76 Z2284 76),Z6894,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3319,(R Z7488 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z751 71),Z5040,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,Z5741,Z1744,Z1744⟩,⟨(R (R Z2582 u54 54) u58 58),Z7023,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3545,Z7713,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3627,Z7786,(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R (R Z5083 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1790,(R Z5830 u109 109),Z1790,Z1790⟩,⟨Z2634,(R Z7074 u80 80),Z2634,Z2634⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨Z1105,(R (R Z5180 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u7 Z1981 7),Z6246,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2809 126),Z7241,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4332,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z5395 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2187 u110 110),Z6702,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z2962 121),(R Z7398 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z605,(R (R Z4914 u20 20) u84 84),Z605,Z605⟩,⟨(R u127 Z1586 127),Z5623,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2403,Z6926,Z2403,Z2403⟩,⟨Z3385,Z7606,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,Z7813,(R u65 Z30 65)⟩,⟨(R Z911 u84 84),(R (R Z5111 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1825,Z5994,Z1825,Z1825⟩,⟨Z2659,Z7121,Z2659,Z2659⟩⟩,⟨⟨Z297,Z4088,Z297,Z297⟩,⟨(R u7 Z1139 7),Z5262,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z6374,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2852,Z7271,Z2852,Z2852⟩⟩,⟨⟨(R Z461 u12 12),Z4456,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1358,(R Z5452 u100 100),Z1358,Z1358⟩,⟨Z2230,Z6834,Z2230,Z2230⟩,⟨(R u121 Z3047 121),(R Z7454 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z653,Z4956,Z653,Z653⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5661 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2461,Z6953,Z2461,Z2461⟩,⟨Z3445,Z7641,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3778,Z7834,(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5131 u20 20) u84 84) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1885,Z6074,Z1885,Z1885⟩,⟨Z2680,Z7160,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4160 u20 20) u84 84) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R Z5340 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2054,Z6470,Z2054,Z2054⟩,⟨Z2878,(R Z7294 u80 80),Z2878,Z2878⟩⟩,⟨⟨Z484,Z4536,Z484,Z484⟩,⟨(R u28 Z1401 28),(R Z5484 u109 109),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2254,Z6876,Z2254,Z2254⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z7473 u80 80),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5000 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R Z5696 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2538 121),Z7003,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3503,Z7684,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3824,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1058,(R (R Z5154 u20 20) u84 84),Z1058,Z1058⟩,⟨Z1937,Z6162,Z1937,Z1937⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7195 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4254,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1231 u84 84),Z5366,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2091 57),Z6626,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2920,Z7347,Z2920,Z2920⟩⟩,⟨⟨Z531,Z4655,Z531,Z531⟩,⟨(R Z1499 u125 125),Z5598,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u46 Z2299 46),Z6898,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3328,Z7506,Z3328,Z3328⟩⟩,⟨⟨Z773,(R (R Z5062 u20 20) u84 84),Z773,Z773⟩,⟨Z1757,(R Z5761 u109 109),Z1757,Z1757⟩,⟨Z2593,Z7027,Z2593,Z2593⟩,⟨Z3550,Z7719,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,Z7794,(R u1 Z17 1)⟩,⟨Z882,(R (R Z5089 u20 20) u84 84),Z882,Z882⟩,⟨Z1808,Z5848,Z1808,Z1808⟩,⟨Z2643,(R Z7080 u80 80),Z2643,Z2643⟩⟩,⟨⟨Z270,(R (R Z4050 u20 20) u84 84),Z270,Z270⟩,⟨Z1115,(R (R Z5188 u20 20) u84 84),Z1115,Z1115⟩,⟨(R u7 Z1990 7),(R Z6294 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2816 126),Z7246,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4351,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5413,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2196,Z6742,Z2196,Z2196⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7417 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z620,Z4926,Z620,Z620⟩,⟨(R u127 Z1592 127),(R Z5630 u109 109),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2423,(R Z6934 u80 80),Z2423,Z2423⟩,⟨Z3412,Z7620,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,Z7818,(R u65 Z34 65)⟩,⟨Z915,(R (R Z5117 u20 20) u84 84),Z915,Z915⟩,⟨Z1829,Z6010,Z1829,Z1829⟩,⟨Z2663,Z7126,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z305 7),Z4103,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),Z5270,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2024,Z6390,Z2024,Z2024⟩,⟨Z2857,Z7277,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z469 76),(R Z4476 u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1384,Z5462,Z1384,Z1384⟩,⟨Z2236,Z6859,Z2236,Z2236⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7460 u80 80),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z663,Z4960,Z663,Z663⟩,⟨Z1659,(R Z5666 u100 100),Z1659,Z1659⟩,⟨Z2485,Z6971,Z2485,Z2485⟩,⟨Z3469,Z7667,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,Z7839,(R u65 Z67 65)⟩,⟨Z1023,(R (R (R Z5135 u20 20) u84 84) u100 100),Z1023,Z1023⟩,⟨Z1897,Z6090,Z1897,Z1897⟩,⟨Z2694,Z7169,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4176 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1205 u20 20),(R Z5344 u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2064,Z6490,Z2064,Z2064⟩,⟨Z2897,(R Z7301 u80 80),Z2897,Z2897⟩⟩,⟨⟨Z493,Z4571,Z493,Z493⟩,⟨Z1447,Z5490,Z1447,Z1447⟩,⟨Z2269,Z6885,Z2269,Z2269⟩,⟨(R u127 Z3257 127),(R Z7478 u80 80),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5013 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1715,Z5710,Z1715,Z1715⟩,⟨(R u121 Z2547 121),Z7012,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3519,Z7701,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3829,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1073,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1073,Z1073⟩,⟨Z1957,Z6182,Z1957,Z1957⟩,⟨Z2758,(R Z7201 u80 80),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z342 7),Z4274,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,(R Z5374 u109 109),Z1235,Z1235⟩,⟨(R u121 Z2119 121),Z6650,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2928 u128 128),Z7375,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u76 Z574 76),Z4675,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1565,Z5606,Z1565,Z1565⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6902 u80 80),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3353,Z7533,Z3353,Z3353⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5067 u20 20) u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1761 u100 100),(R Z5766 u109 109),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2602,Z7033,Z2602,Z2602⟩,⟨Z3581,Z7726,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,Z7802,(R u65 Z21 65)⟩,⟨(R Z890 u20 20),(R (R Z5093 u20 20) u84 84),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R Z1816 u100 100),Z5954,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2648,Z7101,Z2648,Z2648⟩⟩,⟨⟨Z289,Z4062,Z289,Z289⟩,⟨(R Z1124 u94 94),Z5215,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1996 7),(R Z6330 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2826,Z7260,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z427 65),(R Z4392 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1339 u94 94),Z5434,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2207,Z6800,Z2207,Z2207⟩,⟨(R u57 Z3020 57),(R Z7435 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z628,(R Z4940 u100 100),Z628,Z628⟩,⟨(R u127 Z1598 127),Z5635,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2433 127),(R Z6940 u80 80),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3422,Z7628,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,Z7824,(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R (R Z5121 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1833,Z6026,Z1833,Z1833⟩,⟨Z2667,Z7146,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4130 u20 20) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1161 71),Z5296,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2035,Z6422,Z2035,Z2035⟩,⟨(R u127 Z2862 127),Z7281,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z476,(R Z4495 u100 100),Z476,Z476⟩,⟨(R Z1388 u92 92),Z5467,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2242,Z6865,Z2242,Z2242⟩,⟨Z3071,(R Z7464 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z4981,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1680,(R Z5673 u100 100),Z1680,Z1680⟩,⟨(R (R Z2505 u80 80) u128 128),Z6983,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3473,Z7672,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3801,Z7846,(R u65 Z71 65)⟩,⟨Z1044,(R (R Z5141 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1920,Z6106,Z1920,Z1920⟩,⟨(R Z2714 u84 84),Z7175,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4182 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1212,(R Z5353 u100 100),Z1212,Z1212⟩,⟨Z2076,Z6594,Z2076,Z2076⟩,⟨Z2905,Z7314,Z2905,Z2905⟩⟩,⟨⟨(R Z518 u12 12),Z4595,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5522 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u76 Z2275 76),Z6889,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7482 u80 80),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),(R Z5029 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,(R Z5729 u109 109),Z1726,Z1726⟩,⟨Z2556,Z7017,Z2556,Z2556⟩,⟨Z3527,Z7707,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3837,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R (R (R Z5169 u20 20) u84 84) u109 109),Z1077,Z1077⟩,⟨Z1969,Z6206,Z1969,Z1969⟩,⟨(R Z2767 u125 125),Z7213,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4284 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),(R Z5382 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,Z6666,Z2151,Z2151⟩,⟨(R u121 Z2949 121),Z7382,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z4716,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R Z1577 u63 63),Z5611,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6910,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3372,Z7552,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5075 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z5784,Z1765,Z1765⟩,⟨Z2610,Z7046,Z2610,Z2610⟩,⟨Z3594,Z7770,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3611,Z7783,(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5080 u20 20) u84 84) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,Z5812,Z1787,Z1787⟩,⟨Z2620,Z7062,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3862,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5176 u20 20) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1975 u110 110),Z6230,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z2803 126),Z7237,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4322 u100 100),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u121 Z1276 121),(R Z5391 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,Z6690,Z2177,Z2177⟩,⟨(R u121 Z2956 121),Z7387,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R Z4909 u20 20) u84 84) u100 100),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨Z1582,(R Z5617 u109 109),Z1582,Z1582⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6916,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3380,Z7572,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3668,Z7810,(R u65 Z27 65)⟩,⟨Z908,(R (R Z5099 u20 20) u84 84),Z908,Z908⟩,⟨Z1822,Z5974,Z1822,Z1822⟩,⟨Z2656,Z7117,Z2656,Z2656⟩⟩,⟨⟨Z294,Z4080,Z294,Z294⟩,⟨(R u7 Z1132 7),Z5258,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),Z6354,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2849 u63 63),Z7267,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z440,(R Z4438 u109 109),Z440,Z440⟩,⟨(R u28 Z1347 28),(R Z5444 u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2223,Z6831,Z2223,Z2223⟩,⟨(R u57 Z3034 57),(R Z7442 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z650 u109 109),Z4953,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1614,(R (R Z5655 u100 100) u109 109),Z1614,Z1614⟩,⟨(R Z2449 u109 109),(R Z6945 u80 80),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3430,Z7637,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,Z7831,(R u1 Z43 1)⟩,⟨Z958,(R (R (R Z5127 u20 20) u84 84) u100 100),Z958,Z958⟩,⟨Z1838,Z6050,Z1838,Z1838⟩,⟨Z2674,Z7157,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4140 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5319 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2049,Z6446,Z2049,Z2049⟩,⟨(R u127 Z2868 127),Z7286,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4524 u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1393,Z5479,Z1393,Z1393⟩,⟨Z2248,Z6872,Z2248,Z2248⟩,⟨(R Z3121 u92 92),(R Z7469 u80 80),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4992 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R (R Z5685 u100 100) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z6988,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3498,Z7680,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3821,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,(R (R Z5150 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1925,Z6142,Z1925,Z1925⟩,⟨Z2719,(R Z7189 u80 80),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z335 7),Z4220,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1228,(R Z5361 u100 100),Z1228,Z1228⟩,⟨Z2083,Z6614,Z2083,Z2083⟩,⟨Z2914,Z7336,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z525 76),(R Z4631 u109 109),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5591 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u76 Z2287 76),Z6895,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3320,Z7494,Z3320,Z3320⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5057 u20 20) u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1746,Z5745,Z1746,Z1746⟩,⟨(R (R Z2585 u54 54) u58 58),Z7024,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3546,Z7714,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3632,Z7790,(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R Z5084 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,(R Z5833 u109 109),Z1791,Z1791⟩,⟨Z2635,(R Z7075 u80 80),Z2635,Z2635⟩⟩,⟨⟨Z267,Z3875,Z267,Z267⟩,⟨Z1106,(R (R Z5181 u20 20) u84 84),Z1106,Z1106⟩,⟨(R u7 Z1984 7),Z6262,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2812 126),Z7242,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4338 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1282,Z5397,Z1282,Z1282⟩,⟨(R Z2188 u110 110),Z6710,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2963 121),(R Z7405 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z609,(R (R Z4915 u20 20) u84 84),Z609,Z609⟩,⟨(R u127 Z1588 127),(R Z5625 u109 109),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2406,Z6927,Z2406,Z2406⟩,⟨Z3386,Z7612,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,Z7814,(R u65 Z31 65)⟩,⟨(R Z912 u84 84),(R (R Z5113 u20 20) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1826,Z5998,Z1826,Z1826⟩,⟨Z2660,Z7122,Z2660,Z2660⟩⟩,⟨⟨Z298,(R Z4092 u109 109),Z298,Z298⟩,⟨(R u7 Z1141 7),Z5264,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),Z6378,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z2853 127),Z7272,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R Z462 u12 12),Z4462,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1378,Z5454,Z1378,Z1378⟩,⟨Z2232,Z6850,Z2232,Z2232⟩,⟨(R u121 Z3048 121),(R Z7455 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z654,Z4957,Z654,Z654⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5663 u100 100),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2463,Z6957,Z2463,Z2463⟩,⟨Z3446,Z7654,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,Z7835,(R u65 Z64 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5132 u20 20) u84 84) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,Z6078,Z1893,Z1893⟩,⟨Z2683,Z7162,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4162 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,Z5341,Z1182,Z1182⟩,⟨Z2055,Z6474,Z2055,Z2055⟩,⟨Z2884,(R Z7295 u80 80),Z2884,Z2884⟩⟩,⟨⟨Z485,Z4548,Z485,Z485⟩,⟨(R u28 Z1407 28),(R Z5485 u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2256,Z6879,Z2256,Z2256⟩,⟨(R u127 Z3254 127),(R Z7474 u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z716 7),(R Z5004 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R Z5699 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z7009,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3505,Z7698,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,⟨Z1067,(R (R Z5155 u20 20) u84 84),Z1067,Z1067⟩,⟨Z1951,Z6170,Z1951,Z1951⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7196 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4260,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1232,Z5368,Z1232,Z1232⟩,⟨(R u57 Z2095 57),Z6634,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2923,Z7364,Z2923,Z2923⟩⟩,⟨⟨Z535,Z4656,Z535,Z535⟩,⟨Z1553,(R Z5600 u109 109),Z1553,Z1553⟩,⟨(R u46 Z2304 46),Z6899,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3335,Z7510,Z3335,Z3335⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5063 u20 20) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1758,(R Z5762 u109 109),Z1758,Z1758⟩,⟨Z2596,Z7028,Z2596,Z2596⟩,⟨Z3551,Z7720,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,Z7798,(R u1 Z18 1)⟩,⟨(R Z885 u20 20),(R (R (R Z5090 u20 20) u84 84) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1813 u100 100),Z5850,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2645,(R Z7081 u80 80),Z2645,Z2645⟩⟩,⟨⟨Z272,(R (R Z4052 u20 20) u84 84),Z272,Z272⟩,⟨Z1118,(R (R Z5190 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u7 Z1992 7),(R Z6302 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2818 126),Z7247,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4362,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,(R Z5431 u100 100),Z1322,Z1322⟩,⟨Z2198,Z6758,Z2198,Z2198⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7423 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z621,(R Z4929 u109 109),Z621,Z621⟩,⟨(R u127 Z1594 127),Z5632,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2425 u63 63),(R Z6935 u80 80),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3413,Z7621,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3708,Z7819,Z35⟩,⟨(R Z916 u84 84),(R (R Z5118 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1830,Z6014,Z1830,Z1830⟩,⟨Z2664,Z7127,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z306 7),Z4116,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z5275,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,Z6394,Z2030,Z2030⟩,⟨Z2858,Z7278,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4484 u100 100) u109 109),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1385,Z5464,Z1385,Z1385⟩,⟨Z2238,Z6861,Z2238,Z2238⟩,⟨(R u121 Z3058 121),(R Z7461 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u46 Z667 46),Z4964,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u1 Z1663 1),(R Z5668 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6976,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3470,Z7668,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,Z7843,(R u65 Z68 65)⟩,⟨Z1025,(R (R (R Z5136 u20 20) u84 84) u100 100),Z1025,Z1025⟩,⟨Z1898,Z6094,Z1898,Z1898⟩,⟨Z2697,Z7170,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4177 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1206,Z5345,Z1206,Z1206⟩,⟨Z2070,Z6526,Z2070,Z2070⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7302 u80 80),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),Z4580,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1458,Z5491,Z1458,Z1458⟩,⟨Z2271,(R Z6886 u80 80),Z2271,Z2271⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7479 u80 80),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z5014,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1720,Z5714,Z1720,Z1720⟩,⟨(R u121 Z2548 121),Z7014,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3521,Z7704,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3830,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1074,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1074,Z1074⟩,⟨Z1962,Z6186,Z1962,Z1962⟩,⟨Z2761,Z7208,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z343 7),Z4278,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),Z5375,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z6654,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2929 u128 128),Z7377,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u76 Z576 76),Z4695,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1574,Z5608,Z1574,Z1574⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6903,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3355,Z7540,Z3355,Z3355⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5069 u20 20) u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1762 u100 100),Z5772,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2605,Z7034,Z2605,Z2605⟩,⟨Z3583,Z7729,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,Z7803,(R u65 Z22 65)⟩,⟨Z895,(R (R (R Z5094 u20 20) u84 84) u109 109),Z895,Z895⟩,⟨Z1817,Z5958,Z1817,Z1817⟩,⟨Z2649,Z7106,Z2649,Z2649⟩⟩,⟨⟨Z290,Z4064,Z290,Z290⟩,⟨(R Z1126 u94 94),(R Z5235 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1997 7),(R Z6334 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2828,Z7261,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z428 65),Z4408,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5435 u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2212,Z6804,Z2212,Z2212⟩,⟨(R u57 Z3021 57),(R Z7436 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z631,Z4941,Z631,Z631⟩,⟨Z1600,Z5636,Z1600,Z1600⟩,⟨(R u127 Z2435 127),(R Z6941 u80 80),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3424,Z7632,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3750,Z7825,(R u1 Z39 1)⟩,⟨(R Z941 u20 20),(R (R Z5122 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1834,Z6030,Z1834,Z1834⟩,⟨Z2668,Z7151,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4132 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R Z5315 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2036,Z6426,Z2036,Z2036⟩,⟨Z2863,Z7282,Z2863,Z2863⟩⟩,⟨⟨(R u76 Z477 76),(R Z4501 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1389 u92 92),Z5471,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2243,Z6867,Z2243,Z2243⟩,⟨(R u28 Z3091 28),(R Z7465 u80 80),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z4983 u109 109),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1689 65),(R Z5675 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z6984,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3489,Z7673,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3803,Z7847,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R (R Z5142 u20 20) u84 84),Z1046,Z1046⟩,⟨(R Z1921 u109 109),(R Z6110 u80 80),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R (R Z2715 u84 84) u100 100),Z7176,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4184 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1217,(R Z5354 u100 100),Z1217,Z1217⟩,⟨(R Z2078 u100 100),Z6598,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2907,Z7320,Z2907,Z2907⟩⟩,⟨⟨Z519,Z4603,Z519,Z519⟩,⟨Z1484,(R Z5587 u100 100),Z1484,Z1484⟩,⟨(R u76 Z2278 76),Z6890,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7484 u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 Z746 71),(R Z5030 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,(R Z5730 u109 109),Z1729,Z1729⟩,⟨Z2560,Z7018,Z2560,Z2560⟩,⟨Z3528,Z7708,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3839,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1079,Z1079⟩,⟨(R Z1971 u110 110),Z6210,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2769 u125 125),Z7221,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4295,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1268 121),Z5383,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2154 46),Z6674,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2951 121),Z7383,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z4904 u20 20) u84 84),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1578 u63 63),Z5612,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6911,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3373,Z7554,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5076 u20 20) u84 84) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1771,Z5786,Z1771,Z1771⟩,⟨Z2611,Z7047,Z2611,Z2611⟩,⟨Z3606,Z7776,Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,Z7784,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R (R Z5081 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z5821 u109 109),Z1788,Z1788⟩,⟨Z2623,Z7064,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3863,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5178 u20 20) u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1976 u110 110),(R Z6234 u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z2806 126),Z7239,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z387,(R Z4324 u100 100),Z387,Z387⟩,⟨(R u121 Z1277 121),(R Z5393 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2183 u110 110),Z6694,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2957 121),Z7388,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z599,(R (R Z4911 u20 20) u84 84),Z599,Z599⟩,⟨(R u127 Z1583 127),Z5618,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2401,Z6919,Z2401,Z2401⟩,⟨Z3382,Z7582,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,Z7811,(R u65 Z28 65)⟩,⟨Z909,(R (R Z5100 u20 20) u84 84),Z909,Z909⟩,⟨Z1823,Z5978,Z1823,Z1823⟩,⟨Z2657,Z7119,Z2657,Z2657⟩⟩,⟨⟨Z295,Z4082,Z295,Z295⟩,⟨(R u7 Z1135 7),Z5259,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z6366,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2850 u63 63),Z7268,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z459,(R Z4440 u109 109),Z459,Z459⟩,⟨(R u28 Z1349 28),(R (R Z5446 u100 100) u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2224,Z6832,Z2224,Z2224⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7443 u80 80),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4954 u100 100),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u28 Z1623 28),(R Z5656 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2454,Z6946,Z2454,Z2454⟩,⟨Z3441,Z7638,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,Z7832,(R u1 Z44 1)⟩,⟨Z961,(R (R (R Z5128 u20 20) u84 84) u100 100),Z961,Z961⟩,⟨Z1871,Z6054,Z1871,Z1871⟩,⟨Z2677,Z7158,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4144 u20 20) u84 84) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z5320,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,Z6462,Z2052,Z2052⟩,⟨(R u127 Z2869 127),Z7289,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u76 Z482 76),Z4528,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1395 28),(R Z5481 u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2250,Z6873,Z2250,Z2250⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7470 u80 80),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4994 u100 100) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),(R Z5689 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2521 57),Z6990,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3500,Z7681,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3822,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,(R (R Z5151 u20 20) u84 84),Z1053,Z1053⟩,⟨Z1928,Z6150,Z1928,Z1928⟩,⟨Z2735,(R Z7191 u80 80),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z336 7),Z4235,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),Z5363,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2086 57),Z6618,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2916,Z7337,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z526 76),(R Z4642 u109 109),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5595 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2289 u100 100),Z6896,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3322,Z7495,Z3322,Z3322⟩⟩,⟨⟨Z762,(R (R Z5060 u20 20) u84 84),Z762,Z762⟩,⟨Z1755,Z5754,Z1755,Z1755⟩,⟨(R (R Z2586 u54 54) u58 58),Z7025,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3547,Z7717,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,Z7792,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R Z5085 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1803,(R Z5835 u109 109),Z1803,Z1803⟩,⟨Z2637,(R Z7076 u80 80),Z2637,Z2637⟩⟩,⟨⟨Z268,Z3881,Z268,Z268⟩,⟨Z1109,(R (R Z5184 u20 20) u84 84),Z1109,Z1109⟩,⟨(R u7 Z1986 7),Z6270,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2813 126),Z7243,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4340 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1288,Z5401,Z1288,Z1288⟩,⟨Z2189,Z6713,Z2189,Z2189⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7409 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z611,(R (R Z4917 u20 20) u84 84),Z611,Z611⟩,⟨(R u127 Z1589 127),(R Z5626 u109 109),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2408,Z6928,Z2408,Z2408⟩,⟨Z3388,Z7618,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,Z7815,(R u65 Z32 65)⟩,⟨(R Z913 u84 84),(R (R (R Z5115 u20 20) u84 84) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1827,Z6002,Z1827,Z1827⟩,⟨Z2661,Z7123,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z302 7),Z4096,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),Z5266,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),Z6382,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2854,Z7273,Z2854,Z2854⟩⟩,⟨⟨(R Z464 u12 12),(R Z4469 u100 100),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1379,(R Z5456 u109 109),Z1379,Z1379⟩,⟨Z2233,Z6856,Z2233,Z2233⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7456 u80 80),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4958 u109 109),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5664 u100 100) u109 109),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u46 Z2469 46),Z6959,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3447,Z7661,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,Z7836,(R u65 Z65 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5133 u20 20) u84 84) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1894,Z6082,Z1894,Z1894⟩,⟨(R Z2689 u20 20),Z7165,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4168 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1197,Z5342,Z1197,Z1197⟩,⟨Z2058,Z6478,Z2058,Z2058⟩,⟨Z2885,(R Z7299 u80 80),Z2885,Z2885⟩⟩,⟨⟨Z486,(R Z4560 u109 109),Z486,Z486⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),(R Z5486 u109 109),(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨Z2259,Z6883,Z2259,Z2259⟩,⟨(R u127 Z3255 127),(R Z7475 u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z719 7),Z5009,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,(R Z5705 u100 100),Z1706,Z1706⟩,⟨(R u121 Z2542 121),Z7010,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3506,Z7699,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3827,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1070,(R (R Z5158 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1953,(R Z6174 u80 80),Z1953,Z1953⟩,⟨Z2746,(R Z7197 u80 80),Z2746,Z2746⟩⟩,⟨⟨(R u7 Z340 7),Z4262,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1233 u84 84),Z5371,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2112 121),Z6638,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2925 u128 128),Z7371,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z538,Z4666,Z538,Z538⟩,⟨Z1554,Z5601,Z1554,Z1554⟩,⟨Z2310,Z6900,Z2310,Z2310⟩,⟨Z3351,Z7516,Z3351,Z3351⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5065 u20 20) u84 84) u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1759 u100 100),(R Z5764 u109 109),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2598,Z7029,Z2598,Z2598⟩,⟨Z3563,Z7722,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,Z7799,(R u65 Z19 65)⟩,⟨(R Z887 u20 20),(R (R Z5091 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1814 u100 100),Z5855,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2646,Z7089,Z2646,Z2646⟩⟩,⟨⟨Z287,Z4058,Z287,Z287⟩,⟨Z1121,(R Z5200 u109 109),Z1121,Z1121⟩,⟨(R u7 Z1993 7),(R Z6318 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2821,Z7257,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z422 65),Z4364,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5432,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2200,Z6773,Z2200,Z2200⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7428 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z623,Z4937,Z623,Z623⟩,⟨(R u127 Z1595 127),Z5633,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2426 u63 63),(R Z6938 u80 80),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3415,Z7622,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,Z7821,(R u1 Z36 1)⟩,⟨Z917,(R (R (R Z5119 u20 20) u84 84) u109 109),Z917,Z917⟩,⟨Z1831,Z6018,Z1831,Z1831⟩,⟨Z2665,Z7139,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4124 u20 20) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),Z5283,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2032,Z6398,Z2032,Z2032⟩,⟨(R u127 Z2859 127),Z7279,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z472,(R Z4488 u100 100),Z472,Z472⟩,⟨Z1386,(R Z5465 u109 109),Z1386,Z1386⟩,⟨Z2239,Z6863,Z2239,Z2239⟩,⟨(R u121 Z3059 121),(R Z7462 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z683,(R Z4979 u100 100),Z683,Z683⟩,⟨(R u1 Z1666 1),(R Z5669 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6980,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3471,Z7669,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,Z7844,(R u65 Z69 65)⟩,⟨Z1030,(R (R Z5138 u20 20) u84 84),Z1030,Z1030⟩,⟨Z1903,Z6098,Z1903,Z1903⟩,⟨Z2703,Z7172,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4179 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1207 u20 20),Z5346,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2071,Z6578,Z2071,Z2071⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7303 u80 80),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),Z4582,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1461,Z5492,Z1461,Z1461⟩,⟨(R u76 Z2272 76),Z6887,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7480 u80 80),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z5015,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,Z5715,Z1723,Z1723⟩,⟨(R u121 Z2550 121),Z7015,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3522,Z7705,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3833,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1075,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1075,Z1075⟩,⟨Z1963,Z6190,Z1963,Z1963⟩,⟨Z2764,Z7209,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z344 7),Z4280,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),Z5376,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z6658,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2930 u128 128),Z7378,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u76 Z581 76),Z4699,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1575 u63 63),(R Z5609 u109 109),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6906,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3357,Z7546,Z3357,Z3357⟩⟩,⟨⟨Z811,(R (R Z5071 u20 20) u84 84),Z811,Z811⟩,⟨Z1763,Z5777,Z1763,Z1763⟩,⟨Z2607,Z7042,Z2607,Z2607⟩,⟨Z3585,Z7730,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,Z7804,(R u65 Z23 65)⟩,⟨Z897,(R (R Z5095 u20 20) u84 84),Z897,Z897⟩,⟨Z1819,Z5962,Z1819,Z1819⟩,⟨Z2651,Z7107,Z2651,Z2651⟩⟩,⟨⟨Z291,Z4068,Z291,Z291⟩,⟨(R Z1127 u94 94),Z5237,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2007 71),(R Z6338 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2831,Z7264,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z430 65),Z4416,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,Z5436,Z1341,Z1341⟩,⟨Z2217,Z6812,Z2217,Z2217⟩,⟨(R u57 Z3022 57),(R Z7437 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z646,Z4943,Z646,Z646⟩,⟨Z1606,Z5640,Z1606,Z1606⟩,⟨(R u127 Z2437 127),(R Z6942 u80 80),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3425,Z7634,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,Z7826,(R u1 Z40 1)⟩,⟨(R Z942 u20 20),(R (R Z5123 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1835,Z6038,Z1835,Z1835⟩,⟨Z2669,Z7152,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4136 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),Z5316,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2038,Z6430,Z2038,Z2038⟩,⟨Z2864,Z7283,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z478 76),Z4514,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1390 u92 92),(R Z5473 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2244,Z6869,Z2244,Z2244⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7466 u80 80),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4984,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1692 65),(R Z5678 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z6985,Z2507,Z2507⟩,⟨Z3491,Z7674,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3806,Z7849,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R (R Z5145 u20 20) u84 84),Z1047,Z1047⟩,⟨(R Z1922 u109 109),Z6114,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7182,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z332 71),Z4192,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,(R (R Z5355 u100 100) u109 109),Z1222,Z1222⟩,⟨(R Z2079 u100 100),Z6602,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2908,Z7326,Z2908,Z2908⟩⟩,⟨⟨(R u76 Z520 76),Z4608,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1485,(R Z5588 u100 100),Z1485,Z1485⟩,⟨Z2280,Z6892,Z2280,Z2280⟩,⟨Z3317,(R Z7485 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z748 71),(R Z5034 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1735,Z5735,Z1735,Z1735⟩,⟨Z2576,Z7021,Z2576,Z2576⟩,⟨Z3531,Z7710,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R (R Z5172 u20 20) u84 84),Z1082,Z1082⟩,⟨(R Z1972 u110 110),Z6214,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2770 u125 125),Z7227,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4306,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),Z5385,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2160 u58 58),Z6678,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2952 121),Z7384,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R (R Z4905 u20 20) u84 84),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R Z1579 u63 63),Z5613,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6912,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3375,Z7555,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5077 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,(R Z5794 u109 109),Z1773,Z1773⟩,⟨Z2612,Z7048,Z2612,Z2612⟩,⟨Z3608,Z7777,Z3608,Z3608⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39511 ok39511)
