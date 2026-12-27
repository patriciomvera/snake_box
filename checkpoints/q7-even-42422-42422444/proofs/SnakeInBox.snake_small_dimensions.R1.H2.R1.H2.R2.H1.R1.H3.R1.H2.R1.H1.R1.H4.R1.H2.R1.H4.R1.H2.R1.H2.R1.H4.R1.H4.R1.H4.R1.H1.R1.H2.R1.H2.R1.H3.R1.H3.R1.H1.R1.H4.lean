import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s40981 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457353) (lf 8191246185913173721150) (lf 90117)) (node (lf 125905424130181) (lf 1080989262411497500) (lf 125905424130181) (lf 125905424130181)) (node (lf 125907840311491) (lf 8412697182392592056374) (lf 125907840311491) (lf 125907840311491)) (node (lf 9371954918371161129118) (lf 6494019600652427411464) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 8486457129393218813992) (lf 1400875) (lf 1400875)) (node (lf 981897982156300482) (lf 1008922871206674504) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 66527500755045) (lf 765688909446594572) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161207443) (lf 1117009263874179083) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849705) (lf 9371900847131911159852) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295916739) (lf 8043744303011894837332) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 7674638250666331865110) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236565) (lf 954863182198259740) (lf 18143888236565) (lf 18143888236565)) (node (lf 1405189058061565992) (lf 9371909858729212428340) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 12691900407449987498056) (lf 9372026973210245202010) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3244303) (lf 6494001601647080685604) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 3342681) (lf 999906876395864132) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 9150359772062875484200) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98530627489893313900199942) (lf 9150620988537844842550) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709957996704) (lf 882780300735184904) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 385031) (lf 810740300963545128) (lf 385031) (lf 385031)) (node (lf 1053944578930204834) (lf 8855446054063609479208) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114362968260748) (lf 1026940568519524424) (lf 114362968260748) (lf 114362968260748)) (node (lf 66528037642281) (lf 972854492306014220) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 954862087049461892) (lf 1117018059967332363) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550840499) (lf 7896026217641687826484) (lf 12550840499) (lf 12550840499)) (node (lf 119311307415701) (lf 8634085149367948017748) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798647) (lf 6125039693076896153626) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375858207) (lf 112155286896668) (lf 6375858207) (lf 6375858207)) (node (lf 1532085) (lf 9371972909123995729972) (lf 1532085) (lf 1532085)) (node (lf 122610245066907) (lf 9150639028225121796196) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 972867686445547556) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000343173) (lf 3408231) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 7822239234749645635624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 8855355991966666555450) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772442787) (lf 6493920523659648335884) (lf 15772442787) (lf 15772442787))) (node (node (lf 1187857) (lf 1008905281637974068) (lf 1187857) (lf 1187857)) (node (lf 11611234445) (lf 8043591158634331406380) (lf 11611234445) (lf 11611234445)) (node (lf 1695947) (lf 1080990361923141704) (lf 1695947) (lf 1695947)) (node (lf 17114734827) (lf 7010528441314304147476) (lf 17114734827) (lf 17114734827))) (node (node (lf 7896026205551422750854) (lf 1026913080728420380) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 99517816152213) (lf 1008905279020531764) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110882003) (lf 8265123247394833252438) (lf 122610110882003) (lf 122610110882003)) (node (lf 1693419988264484952) (lf 7674737332057157451802) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 15100813457) (lf 1035940071326973980) (lf 15100813457) (lf 15100813457)) (node (lf 860289795624386718) (lf 954863182198407222) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 696349) (lf 6493884492663606050824) (lf 696349) (lf 696349)) (node (lf 3244331) (lf 8191210146121038413866) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1368199) (lf 3539313) (lf 1368199) (lf 1368199)) (node (lf 7046766629) (lf 1026913080728682536) (lf 7046766629) (lf 7046766629)) (node (lf 99135754527527676485877828) (lf 9371972912422530613306) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892455) (lf 7305604284502109274124) (lf 1892455) (lf 1892455))) (node (node (lf 11879456905) (lf 1116994970222805003) (lf 11879456905) (lf 11879456905)) (node (lf 1450159) (lf 9150422824656682041388) (lf 1450159) (lf 1450159)) (node (lf 132506252353743) (lf 8043744298613848326220) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144046262452797614) (lf 7969687076654419230742) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 118757994430600) (lf 819754091852234780) (lf 118757994430600) (lf 118757994430600)) (node (lf 855784546461073558) (lf 7896161325630509187124) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8191327264458147414166) (lf 9150666042126304673878) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3318163) (lf 7674701306558673305632) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 1080981565829988380) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 8043735279319965663286) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862875) (lf 693629116385280008) (lf 140202833862875) (lf 140202833862875)) (node (lf 3440955) (lf 7674737344151785357360) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155659) (lf 3342667) (lf 8191291221909447508030) (lf 155659)) (node (lf 6641602578041397330052) (lf 1117019159478976540) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840311429) (lf 9371927874227233570870) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690018385) (lf 7305703361494888349704) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112709673787525) (lf 3408255) (lf 112709673787525) (lf 112709673787525)) (node (lf 90068884532267569981440010) (lf 9371900844932887904296) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1053962173398212802) (lf 1080980466318344264) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129454243913) (lf 792710507210866700) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1220629) (lf 1026938371845161046) (lf 1220629) (lf 1220629)) (node (lf 132503030800529) (lf 8486511174787770613804) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430134419) (lf 8634040113371674230868) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 7305766419586253045782) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 1026920777309929500) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629418) (lf 8634058110177997701172) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136904298930391) (lf 9371972933313251541088) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178773) (lf 765702103586127908) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3277151) (lf 972886378143219782) (lf 1597603)) (node (lf 100616656707747) (lf 7822230227550390878248) (lf 100616656707747) (lf 100616656707747)) (node (lf 98531217821735768159698950) (lf 9371999931821271629878) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913040483) (lf 891787499989942280) (lf 6913040483) (lf 6913040483))) (node (node (lf 81605370723245044590002182) (lf 1008898684568207400) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 9150611973642008690728) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 1026943867054456904) (lf 5436465227) (lf 5436465227)) (node (lf 1925227) (lf 7231817312605183361044) (lf 1925227) (lf 1925227))) (node (node (lf 10256777044238822162438) (lf 1117024657037197323) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12282388643) (lf 8486322028001467220020) (lf 12282388643) (lf 12282388643)) (node (lf 118761551593620) (lf 8634103163766457532500) (lf 118761551593620) (lf 118761551593620)) (node (lf 16712130775) (lf 7969714100451206758426) (lf 16712130775) (lf 16712130775))) (node (node (lf 14966595743) (lf 123151745351708) (lf 14966595743) (lf 14966595743)) (node (lf 1564735) (lf 8855491096656953032756) (lf 1564735) (lf 1564735)) (node (lf 122060489244826) (lf 9150639029324633423974) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211553) (lf 7305766428382346068006) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 8486322021404397453352) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964745) (lf 8043735281518988918842) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731139018789) (lf 7453151215494289850380) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5435957261) (lf 1116991671687872523) (lf 5435957261) (lf 5435957261)) (node (lf 11611185293) (lf 8633886968994110799916) (lf 11611185293) (lf 11611185293)) (node (lf 1712209) (lf 1117021358502264904) (lf 1712209) (lf 1712209)) (node (lf 16175128783) (lf 792714905257377812) (lf 16175128783) (lf 16175128783))) (node (node (lf 10805764233) (lf 1116985074618007580) (lf 10805764233) (lf 10805764233)) (node (lf 4228309031) (lf 1080962874132201524) (lf 4228309031) (lf 4228309031)) (node (lf 135804653084887) (lf 9150566962934502342742) (lf 135804653084887) (lf 135804653084887)) (node (lf 2040024) (lf 8191327230915257237530) (lf 2040024) (lf 2040024))) (node (node (lf 2885984291) (lf 1144026463994478620) (lf 2885984291) (lf 2885984291)) (node (lf 1144019320927797406) (lf 1026920777310076982) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332690034775) (lf 7305577260705321746440) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522861) (lf 891806191687614506) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9740205138888510980100) (lf 3473779) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 57727649128457) (lf 1144006672785145896) (lf 57727649128457) (lf 57727649128457)) (node (lf 58829979623499) (lf 8855491099955487916090) (lf 58829979623499) (lf 58829979623499)) (node (lf 108203214755541699262988326) (lf 7231844329804901122060) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14027202705) (lf 125353386082376) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 1116987273641525292) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353681) (lf 8855419052257054507084) (lf 132506252353681) (lf 132506252353681)) (node (lf 1144042963649282222) (lf 720658410730946582) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 85231410240267290920763402) (lf 963869282075574300) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1107989974220062870) (lf 8486457135990288580660) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798001593970114710) (lf 8486511200076538052698) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 7305793446681575456800) (lf 3211529) (lf 3211529))) (node (node (lf 55528894341157) (lf 1035947767908483100) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 8634031089679745056822) (lf 14161600707) (lf 14161600707)) (node (lf 123710025162911) (lf 7674566185375712411656) (lf 123710025162911) (lf 123710025162911)) (node (lf 3350935) (lf 7969930285327948841008) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3342673) (lf 999903577860980798) (lf 548883)) (node (lf 8412526040113556504708) (lf 1144042956669141020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878448541828) (lf 9150593966940080570422) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 12986944728738332016672) (lf 7305766411889671651336) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 112159850864772) (lf 3539327) (lf 112159850864772) (lf 112159850864772)) (node (lf 129204227498147) (lf 8486466136592473571368) (lf 129204227498147) (lf 129204227498147)) (node (lf 42336231399437) (lf 1008923970718318664) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273269289) (lf 8191210129628363997196) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10182981059645083369476) (lf 1144031962157006934) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1080961229026328720) (lf 9150620983040286703660) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1744981) (lf 8265123246295321624660) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 7674728322658879438870) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214846487) (lf 1144014369366392860) (lf 2214846487) (lf 2214846487)) (node (lf 12819325099) (lf 8412724202890844700724) (lf 12819325099) (lf 12819325099)) (node (lf 15101272277) (lf 9150639026026098540640) (lf 15101272277) (lf 15101272277)) (node (lf 3211543) (lf 7305766427282834440228) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 999917871512141912) (lf 1409359877)) (node (lf 127005875314855) (lf 8412526037910170271784) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035941177349128326) (lf 918836583665827898) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15504023779) (lf 972852293282758664) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695889) (lf 1116987273641295883) (lf 1695889) (lf 1695889)) (node (lf 1351106279510458380) (lf 9150638995239772962856) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989323) (lf 1117015860944044104) (lf 6375989323) (lf 6375989323)) (node (lf 199018785882154) (lf 6125039689778361270292) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 12282159251) (lf 810740295393411100) (lf 12282159251) (lf 12282159251)) (node (lf 6863008549520194945170) (lf 9371765743541136310324) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775720983) (lf 8855473099850629562452) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783927) (lf 6494019610548032061466) (lf 17114783927) (lf 17114783927))) (node (node (lf 12819095703) (lf 131948912115740) (lf 12819095703) (lf 12819095703)) (node (lf 69823216705591) (lf 9372062981116543303732) (lf 69823216705591) (lf 69823216705591)) (node (lf 794715) (lf 9372026982006338224234) (lf 794715) (lf 794715)) (node (lf 3162407) (lf 7674737338654227218470) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3457387) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128487) (lf 7822257249148155150376) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 9371900854828492554298) (lf 44535120437257) (lf 44535120437257)) (node (lf 1603336999258325028) (lf 666609717644263436) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 3288604689) (lf 963870384875814966) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 7822239236948668891180) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 8043735291414593568844) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114685671) (lf 8191210134026410508308) (lf 17114685671) (lf 17114685671))) (node (node (lf 14563942549) (lf 918828887084204060) (lf 14563942549) (lf 14563942549)) (node (lf 34638307581975) (lf 7896125296833490157620) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 8855446079352376918102) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884563509310) (lf 7969741125347505913888) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013838499) (lf 1026937269984591900) (lf 12013838499) (lf 12013838499)) (node (lf 4228259873) (lf 1116992771199664182) (lf 4228259873) (lf 4228259873)) (node (lf 69825364418639) (lf 7305586267904576503816) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375413) (lf 7231979457584931782704) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11342520453) (lf 3375481) (lf 11342520453) (lf 11342520453)) (node (lf 97318121824393) (lf 8412634124301227360296) (lf 97318121824393) (lf 97318121824393)) (node (lf 113813212455107) (lf 954875276826345544) (lf 113813212455107) (lf 113813212455107)) (node (lf 15504007335) (lf 6493992581253686394892) (lf 15504007335) (lf 15504007335))) (node (node (lf 1812111379) (lf 139647037456456) (lf 1812111379) (lf 1812111379)) (node (lf 7583703087) (lf 8412634126500250615852) (lf 7583703087) (lf 7583703087)) (node (lf 1080987069898670224) (lf 8634085144969901506636) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 202317723664432) (lf 7010501420816051503126) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 120407194820755) (lf 1035926877187244060) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120623157) (lf 9371900851529957670964) (lf 8120623157) (lf 8120623157)) (node (lf 66526426882133) (lf 9371954915616207143002) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326217) (lf 7969885240535582031904) (lf 3326217) (lf 3326217))) (node (node (lf 99517145063587) (lf 1144034160575987740) (lf 99517145063587) (lf 99517145063587)) (node (lf 8338874188302428700867) (lf 8043744286519220420662) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699612375) (lf 6493992579054663139336) (lf 140202699612375) (lf 140202699612375)) (node (lf 3547567) (lf 999895881279586352) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 7969930296323065118788) (lf 1204357)) (node (lf 56628540153895) (lf 6715389554328785485864) (lf 56628540153895) (lf 56628540153895)) (node (lf 1630279) (lf 9150611981338590085174) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 855758702970912776) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 385041) (lf 123154362794012) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 8412697174696010661928) (lf 129205167022243) (lf 129205167022243)) (node (lf 112713566560397) (lf 1080981565829988424) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500738633) (lf 7969885229540465754124) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12147925125) (lf 1035951068658057312) (lf 12147925125) (lf 12147925125)) (node (lf 3691421747) (lf 6863008549512073887796) (lf 3691421747) (lf 3691421747)) (node (lf 5704818709) (lf 9150566961834990714964) (lf 5704818709) (lf 5704818709)) (node (lf 8523800679) (lf 891795196571336726) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228112411) (lf 1026922976333217820) (lf 4228112411) (lf 4228112411)) (node (lf 12550758555) (lf 9371954894725486215220) (lf 12550758555) (lf 12550758555)) (node (lf 1794139) (lf 8855473108646722584676) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 7674737337554715590692) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483134469) (lf 3457381) (lf 2483134469) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 9150395800859894513704) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453701) (lf 1035930175722291258) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772475619) (lf 5903624713299868942348) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433759) (lf 98965106786356) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 810742495758942252) (lf 11879686315) (lf 11879686315)) (node (lf 14966989007) (lf 1080989262411497544) (lf 14966989007) (lf 14966989007)) (node (lf 15772246187) (lf 7674566191972782178324) (lf 15772246187) (lf 15772246187))) (node (node (lf 14429905047) (lf 918826688060915740) (lf 14429905047) (lf 14429905047)) (node (lf 3557072917) (lf 918833285130944564) (lf 3557072917) (lf 3557072917)) (node (lf 52232641372183) (lf 9371999948313946046548) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372063017957162926262) (lf 7231979445490303877146) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1318945) (lf 963882476215304220) (lf 1318945) (lf 1318945)) (node (lf 140200551866551) (lf 8486340043499488362550) (lf 140200551866551) (lf 140200551866551)) (node (lf 794709) (lf 5682227753418909384712) (lf 794709) (lf 794709)) (node (lf 3309863) (lf 7969786166841337839658) (lf 3309863) (lf 3309863)))) (node (node (node (lf 319495) (lf 3408241) (lf 319495) (lf 319495)) (node (lf 3288670245) (lf 954855485617012776) (lf 3288670245) (lf 3288670245)) (node (lf 57730333810761) (lf 9150566947541339553850) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369781412) (lf 7969669056758351577100) (lf 15369781412) (lf 15369781412))) (node (node (lf 10805715085) (lf 1116992772206690358) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 9150404810258172526636) (lf 4228243495) (lf 4228243495)) (node (lf 101553901283135817486237712) (lf 8634031101774372962380) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114685615) (lf 7674755343157132083220) (lf 17114685615) (lf 17114685615))) (node (node (lf 972865490509791368) (lf 1035922479140667420) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015642742935) (lf 8486421107193269551156) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976533143) (lf 9150621006130030886998) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204243140798) (lf 8191147090228696973344) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 15235080355) (lf 1117009263874179100) (lf 15235080355) (lf 15235080355)) (node (lf 4765294659) (lf 8633995060882726027318) (lf 4765294659) (lf 4765294659)) (node (lf 105785658228184424395685918) (lf 5903651732698609958920) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522869) (lf 855780693203468336) (lf 3522869) (lf 3522869)))) (node (node (node (lf 221195) (lf 3473785) (lf 221195) (lf 221195)) (node (lf 792726454291169416) (lf 7896161319033439420456) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 129206375243971) (lf 1035940071326974024) (lf 129206375243971) (lf 129206375243971)) (node (lf 15503777959) (lf 7969741114352389636108) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 1008922873824018516) (lf 12013707411) (lf 12013707411)) (node (lf 7583703081) (lf 8265096202707324796972) (lf 7583703081) (lf 7583703081)) (node (lf 6107603027) (lf 9150621000632472748108) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 747680008495218710) (lf 974947) (lf 974947))) (node (node (lf 119857371898002) (lf 1144013269854748700) (lf 119857371898002) (lf 119857371898002)) (node (lf 434217) (lf 8486466143189543338036) (lf 434217) (lf 434217)) (node (lf 53332287332425) (lf 9150621008329054142554) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260685) (lf 7969930276531855818784) (lf 3260685) (lf 3260685))) (node (node (lf 95119098552453) (lf 1080987063388209180) (lf 95119098552453) (lf 95119098552453)) (node (lf 55530505183301) (lf 8855401025763917086774) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202699579551) (lf 7010510420318724866056) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260743) (lf 8191237178713918963774) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3490121) (lf 891817186803892286) (lf 155653)) (node (lf 125906229502117) (lf 1117018059967332380) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182403) (lf 8634058111277509328950) (lf 125908377182403) (lf 125908377182403)) (node (lf 9371954918370892693662) (lf 7305676339897124077576) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 8634031081983163662376) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053955576194228418) (lf 1026937269984591944) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 57731273498697) (lf 7305703363693911605260) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12013756563) (lf 1144030862645379156) (lf 12013756563) (lf 12013756563)) (node (lf 97318390276241) (lf 9150548925446248644652) (lf 97318390276241) (lf 97318390276241)) (node (lf 14295916691) (lf 8265105231896812109908) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 7969786155846221561878) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236557) (lf 963870381587218460) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 8265123228703135580212) (lf 1531963) (lf 1531963)) (node (lf 123709622509781) (lf 9372063002007264231514) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260687) (lf 7010510435711887654948) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597575) (lf 3178845) (lf 7969930297422576746566) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 6715425583125804515368) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217785703672605851654) (lf 9371981917422762115126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976446263456) (lf 7453376393276635529224) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 385055) (lf 819747500218302504) (lf 385055) (lf 385055)) (node (lf 1053944579064422562) (lf 9150593959243499175976) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 112713499443340) (lf 1035947767908483144) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129453998121) (lf 675621314945531924) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1237015) (lf 1117019160485757030) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 8043600170231632674868) (lf 12148170915) (lf 12148170915)) (node (lf 118761551708356) (lf 8855446078252865290324) (lf 118761551708356) (lf 118761551708356)) (node (lf 7986667575) (lf 7010483408616565243930) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805829787) (lf 116553870278684) (lf 10805829787) (lf 10805829787)) (node (lf 1532077) (lf 8634112153373526245428) (lf 1532077) (lf 1532077)) (node (lf 122610245001371) (lf 9371999957110039068772) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 7453277330577507614758) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074084997) (lf 3424615) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 7896026211044618059816) (lf 1384489) (lf 1384489)) (node (lf 57729796874311) (lf 9150503897146556252218) (lf 57729796874311) (lf 57729796874311)) (node (lf 8634112179769926238370) (lf 7010429357724455305228) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1140957193) (lf 1035926879402246196) (lf 1140957193) (lf 1140957193)) (node (lf 11879686309) (lf 8264952087519248678956) (lf 11879686309) (lf 11879686309)) (node (lf 14966972615) (lf 1117019159478976584) (lf 14966972615) (lf 14966972615)) (node (lf 16175161551) (lf 765693307493105684) (lf 16175161551) (lf 16175161551))) (node (node (lf 10805764245) (lf 1035920280117379100) (lf 10805764245) (lf 10805764245)) (node (lf 12148056213) (lf 1026919677798449204) (lf 12148056213) (lf 12148056213)) (node (lf 119311441748167) (lf 8412697199984778100822) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712122584) (lf 891797395594592282) (lf 16712122584) (lf 16712122584))) (node (node (lf 123156108132496) (lf 1053954470104891420) (lf 123156108132496) (lf 123156108132496)) (node (lf 1144019321196298414) (lf 963870381587365942) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 630813) (lf 7305541231908302716936) (lf 630813) (lf 630813)) (node (lf 3260715) (lf 855777394668585002) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (node (lf 57727112224777) (lf 1035920280117641256) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527523827993837576) (lf 8855473085556978401338) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 57731273252903) (lf 7969687071156861091852) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14026940553) (lf 116557292929096) (lf 14026940553) (lf 14026940553)) (node (lf 11745452199) (lf 9371783753541599313964) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353741) (lf 9150548943038434689100) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080992568866095278) (lf 8191048005539336503318) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 1269787) (lf 98960878764060) (lf 1269787) (lf 1269787)) (node (lf 1107989974220161190) (lf 8043735278220454035508) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061571222) (lf 9372026971011221946454) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3482023) (lf 7969849211738563002400) (lf 3482023) (lf 3482023))) (node (node (lf 29140078370853) (lf 1117010363385823260) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161584323) (lf 8265096208204882935862) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195679) (lf 6051252706886319079432) (lf 123710025195679) (lf 123710025195679)) (node (lf 3473723) (lf 7969885249331675054128) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286731) (lf 3178833) (lf 936853183077679166) (lf 286731)) (node (lf 8412526040113757855906) (lf 1144040757645852700) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377182341) (lf 8412724203990356328502) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332689952801) (lf 7674638242969750470664) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112711552868493) (lf 3441023) (lf 112711552868493) (lf 112711552868493)) (node (lf 96218878664867) (lf 8043744278822639026216) (lf 96218878664867) (lf 96218878664867)) (node (lf 1679437) (lf 1117009263874179144) (lf 1679437) (lf 1679437)) (node (lf 62129454243881) (lf 7231979437793722482700) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 46732801187861) (lf 1035945571099918422) (lf 46732801187861) (lf 46732801187861)) (node (lf 797232803100295312) (lf 9150593961442522431532) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698569923) (lf 8855401042256591503444) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 7969849206241004863510) (lf 1728691) (lf 1728691))) (node (node (lf 1946329101) (lf 1053942375476805660) (lf 1946329101) (lf 1946329101)) (node (lf 1414164371814629402) (lf 8855419039062914973748) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101272279) (lf 8855473106447699329120) (lf 15101272279) (lf 15101272279)) (node (lf 3195157) (lf 7969786163542802956324) (lf 3195157) (lf 3195157)))) (node (node (node (lf 873787397950718084) (lf 3318163) (lf 999907975907491910) (lf 873787397950718084)) (node (lf 127004935774371) (lf 7896017203845363302440) (lf 127004935774371) (lf 127004935774371)) (node (lf 118211393151171) (lf 9150666024534118629430) (lf 118211393151171) (lf 118211393151171)) (node (lf 7181475939) (lf 7969930263337716285448) (lf 7181475939) (lf 7181475939))) (node (node (lf 1187975) (lf 1116985075625295912) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 9371972902526925963304) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 1035951066443415624) (lf 5436465223) (lf 5436465223)) (node (lf 58830516477995) (lf 7305604288900155785236) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10256777044239291965446) (lf 1144050653854679160) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282388627) (lf 8633895980591412068404) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 8855464092651374805076) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 6493992588950267789338) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671579287) (lf 125351037042716) (lf 10671579287) (lf 10671579287)) (node (lf 4228341815) (lf 9150639001836842729524) (lf 4228341815) (lf 4228341815)) (node (lf 122060489179290) (lf 9150666050922397696102) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244321) (lf 8191210143922015158310) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221601413) (lf 3359083) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 8855256902879259574312) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 8412670162993851039802) (lf 57729259986953) (lf 57729259986953)) (node (lf 1603338648727339076) (lf 7674512144379207122956) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 2214731785) (lf 1144013270459334708) (lf 2214731785) (lf 2214731785)) (node (lf 792728653582860428) (lf 9150395803058917769260) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843434569) (lf 1117024657037197384) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175128751) (lf 7231979442191768993812) (lf 16175128751) (lf 16175128751))) (node (node (lf 14563942551) (lf 810742494416699420) (lf 14563942551) (lf 14563942551)) (node (lf 4228309015) (lf 1116991671688036404) (lf 4228309015) (lf 4228309015)) (node (lf 122610110881943) (lf 9371927891819419615318) (lf 122610110881943) (lf 122610110881943)) (node (lf 2089087) (lf 972862188887408666) (lf 2089087) (lf 2089087))) (node (node (lf 2886000675) (lf 963886874261880860) (lf 2886000675) (lf 2886000675)) (node (lf 9371806279240076607646) (lf 1035927976699035702) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 69825498701915) (lf 6124994647185017716744) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178801) (lf 7969903260431649685546) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760605864921497911300) (lf 3506547) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7046766601) (lf 7822338313941447966760) (lf 7046766601) (lf 7046766601)) (node (lf 99739700883462732043010058) (lf 9150639005135377612858) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13208400238713586106406) (lf 7305631306099873546252) (lf 13208400238713586106406) (lf 13208400238713586106406))) (node (node (lf 7674638256168252833928) (lf 126452897726536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433767) (lf 7822338316140471222316) (lf 1433767) (lf 1433767)) (node (lf 1080987069898670284) (lf 9150566957436944203852) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1974385) (lf 6125057705276382412822) (lf 1974385) (lf 1974385))) (node (node (lf 85232590831888008332066826) (lf 981883680853491740) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653868811560468630) (lf 8634031088580233429044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 8634085152666482901082) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 7674728328156437577760) (lf 3227913) (lf 3227913))) (node (node (lf 88253503491431971867082756) (lf 1053962166686400540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15235342531) (lf 8855392018564662329398) (lf 15235342531) (lf 15235342531)) (node (lf 140202833862863) (lf 720650714149552136) (lf 140202833862863) (lf 140202833862863)) (node (lf 3375425) (lf 936845486496284720) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548899) (lf 3391829) (lf 7674737355146901635140) (lf 548899)) (node (lf 8412526040113757855876) (lf 1117024657037197340) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026937276495052932) (lf 9371954895824997842998) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123710025179345) (lf 7674701293364533772296) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112161729937549) (lf 9060286475) (lf 112161729937549) (lf 112161729937549)) (node (lf 129205167038635) (lf 9150548923247225389096) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 1026938369496236104) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642341) (lf 855760901994168332) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12147925139) (lf 1117012563415990362) (lf 12147925139) (lf 12147925139)) (node (lf 1080961229026295952) (lf 9150638997438796218412) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5704933445) (lf 8412697198885266473044) (lf 5704933445) (lf 5704933445)) (node (lf 8121147495) (lf 882787997316579350) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128799) (lf 954865381221548060) (lf 4228128799) (lf 4228128799)) (node (lf 12819325083) (lf 8486511179185817124916) (lf 12819325083) (lf 12819325083)) (node (lf 16711885013) (lf 9150666047623862812768) (lf 16711885013) (lf 16711885013)) (node (lf 3227927) (lf 8191210142822503530532) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483101701) (lf 3375461) (lf 2483101701) (lf 2483101701)) (node (lf 100617059360931) (lf 8486313014205142695976) (lf 100617059360931) (lf 100617059360931)) (node (lf 1035945575395639430) (lf 954865381221662778) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772459235) (lf 999873891047030792) (lf 15772459235) (lf 15772459235))) (node (node (lf 1302663) (lf 819754097288069172) (lf 1302663) (lf 1302663)) (node (lf 1351104630041640972) (lf 9150666016837537234984) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 1144037459110920264) (lf 6375989319) (lf 6375989319)) (node (lf 1630361895557480490) (lf 7010483405318030360596) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14429642899) (lf 819747494782369820) (lf 14429642899) (lf 14429642899)) (node (lf 1482805) (lf 837768491569725492) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 9150621005030519259220) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 7453250302382673575962) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966579351) (lf 136347495497756) (lf 14966579351) (lf 14966579351)) (node (lf 96114251522628260181950494) (lf 837769591081353270) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 745557) (lf 9372063010803357253738) (lf 745557) (lf 745557)) (node (lf 3211559) (lf 8191246172719034187814) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7231862348606289805445) (lf 3539307) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2751782921) (lf 8264979106917989695528) (lf 2751782921) (lf 2751782921)) (node (lf 57730333745221) (lf 8855401027962940342330) (lf 57730333745221) (lf 57730333745221)) (node (lf 1603338648727093284) (lf 6051207673089068548108) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 5436088337) (lf 1008906381149601846) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 7896026213243641315372) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192777) (lf 8265096220299510841420) (lf 62128917192777) (lf 62128917192777)) (node (lf 15772475599) (lf 855765300040679444) (lf 15772475599) (lf 15772475599))) (node (node (lf 14563844233) (lf 954857684640038940) (lf 14563844233) (lf 14563844233)) (node (lf 105015642841255) (lf 8043699249423435006004) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631447) (lf 9150593984532266614870) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783967) (lf 7305703374689027883040) (lf 17114783967) (lf 17114783967))) (node (node (lf 15235063971) (lf 1035944469373550620) (lf 15235063971) (lf 15235063971)) (node (lf 401441) (lf 7822338321638029361206) (lf 401441) (lf 401441)) (node (lf 69825364418591) (lf 7674521149379438624776) (lf 69825364418591) (lf 69825364418591)) (node (lf 3391797) (lf 7305766433879904206896) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11342585993) (lf 3408249) (lf 11342585993) (lf 11342585993)) (node (lf 97318121808009) (lf 8486421100596199784488) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410416455883) (lf 963882476215304264) (lf 120410416455883) (lf 120410416455883)) (node (lf 127008828350631) (lf 7969732107153134878732) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1812127763) (lf 963882479503720524) (lf 1812127763) (lf 1812127763)) (node (lf 3288703017) (lf 8486421102795223040044) (lf 3288703017) (lf 3288703017)) (node (lf 1080987069898653840) (lf 9150593979034708475980) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1657386792259289136) (lf 7969732112650693017622) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 120409073901723) (lf 1053941275965161500) (lf 120409073901723) (lf 120409073901723)) (node (lf 450601) (lf 8043744285419708792884) (lf 450601) (lf 450601)) (node (lf 53332287348809) (lf 8855464095949909688410) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178765) (lf 891800694129475616) (lf 3178765) (lf 3178765))) (node (node (lf 125905424130211) (lf 1026943867054456860) (lf 125905424130211) (lf 125905424130211)) (node (lf 1613893) (lf 8265105215404137693238) (lf 1613893) (lf 1613893)) (node (lf 122610245099679) (lf 7305649318299359805448) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162439) (lf 7305793463174249873470) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 936856481612562500) (lf 1335429)) (node (lf 56628540203047) (lf 7527046293573482151976) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630151028807) (lf 9371972910223507357750) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709958062288) (lf 7305793433487435923464) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 647185) (lf 136347495137287) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 9150566937645734903848) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 114912724033677) (lf 1117010363385823304) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500738601) (lf 891789699013197836) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14295408773) (lf 1117015861950873696) (lf 14295408773) (lf 14295408773)) (node (lf 3959857203) (lf 819754093060210740) (lf 3959857203) (lf 3959857203)) (node (lf 12544182333624451366932) (lf 9371927890719907987540) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523800663) (lf 7969903249436533407766) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375596059) (lf 1080966172666970140) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276699) (lf 8486529193584326639668) (lf 105015911276699) (lf 105015911276699)) (node (lf 6107521051) (lf 9150621013826612281444) (lf 6107521051) (lf 6107521051)) (node (lf 3162395) (lf 891802893152731172) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483200005) (lf 3506533) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 9371756729744811786280) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166964805) (lf 1053944574500208698) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007363) (lf 6051198665889813790732) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695903) (lf 954862086109429812) (lf 1695903) (lf 1695903)) (node (lf 97318390292621) (lf 7527082324569524437036) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712335) (lf 1117018059967332424) (lf 1712335) (lf 1712335)) (node (lf 129207851638955) (lf 720657311219318804) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 100615985488019) (lf 954855485616750620) (lf 100615985488019) (lf 100615985488019)) (node (lf 1387137825643986964) (lf 954862082686779444) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151174) (lf 9150666041026793046100) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 7969849208440028119066) (lf 2039929) (lf 2039929))) (node (node (lf 6509830173) (lf 981896874993221660) (lf 6509830173) (lf 6509830173)) (node (lf 140200551866527) (lf 8855274924974350483510) (lf 140200551866527) (lf 140200551866527)) (node (lf 794701) (lf 5903588682303826657288) (lf 794701) (lf 794701)) (node (lf 3326247) (lf 792726999885283370) (lf 3326247) (lf 3326247)))) (node (node (node (lf 581639) (lf 3441009) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 963862685005971496) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933703852041) (lf 8412724206189379584058) (lf 48933703852041) (lf 48933703852041)) (node (lf 125909249589412) (lf 6125012663782550487052) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 11879456909) (lf 1144014369970962486) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 9371765739143089799212) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298454544) (lf 8855392030659290234956) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114652879) (lf 972858890352525332) (lf 17114652879) (lf 17114652879))) (node (node (lf 118757994446996) (lf 1080958476085461020) (lf 118757994446996) (lf 118757994446996)) (node (lf 135802505322663) (lf 8633995059783214399540) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068439) (lf 9371981935014948159574) (lf 135804653068439) (lf 135804653068439)) (node (lf 3187075) (lf 792721502327144480) (lf 3187075) (lf 3187075))) (node (node (lf 12013887651) (lf 1144030862041055260) (lf 12013887651) (lf 12013887651)) (node (lf 5033730115) (lf 9150503894947532996662) (lf 5033730115) (lf 5033730115)) (node (lf 105785658223678075989245982) (lf 7305604282303086018568) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309881) (lf 7305793455477668479024) (lf 3309881) (lf 3309881)))) (node (node (node (lf 352267) (lf 3506553) (lf 352267) (lf 352267)) (node (lf 92919873962120) (lf 8043735271623384268840) (lf 92919873962120) (lf 92919873962120)) (node (lf 129207314784459) (lf 1117004865827602504) (lf 129207314784459) (lf 129207314784459)) (node (lf 135805189808295) (lf 7010528436916257636364) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161191059) (lf 1035944471588290644) (lf 14161191059) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 8412670155297269645356) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107619411) (lf 9150639015030982262860) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 6494019608349008805910) (lf 974899) (lf 974899))) (node (node (lf 119859250970779) (lf 837769590141796380) (lf 119859250970779) (lf 119859250970779)) (node (lf 991285) (lf 8634040095779488186420) (lf 991285) (lf 991285)) (node (lf 66526963769429) (lf 9371981937213971415130) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293453) (lf 936836690403262496) (lf 3293453) (lf 3293453))) (node (node (lf 125905692598437) (lf 1117015860944044060) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042054213) (lf 9150548930943806783542) (lf 55531042054213) (lf 55531042054213)) (node (lf 9371954918371161194702) (lf 7305658325498614562824) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3293511) (lf 882809987549134910) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 7969903271426765963326) (lf 286725)) (node (lf 125905692565637) (lf 1144039658134208540) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 8855419040162426601526) (lf 125908377247941) (lf 125908377247941)) (node (lf 9371950412022486253726) (lf 765686710423339016) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 8855392010868080934952) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053962173398221003) (lf 1035944469373550664) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 57731273498665) (lf 7674638245168773726220) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14161240211) (lf 981902375571374166) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833321) (lf 8265123224305089069100) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698602707) (lf 8412679184486756958292) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 792716004769005590) (lf 2023603) (lf 2023603))) (node (node (lf 2214830107) (lf 981884780365135900) (lf 2214830107) (lf 2214830107)) (node (lf 34638576115755) (lf 8412697181293080428596) (lf 34638576115755) (lf 34638576115755)) (node (lf 136903762043093) (lf 8486529217773582450784) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293455) (lf 747687705076613156) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3162463) (lf 936857581124190278) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 810740296735686696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 8855491097756464660534) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709555343520) (lf 7674737322161552801800) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 647199) (lf 819747494782369803) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 8486529186987256873000) (lf 1417261) (lf 1417261)) (node (lf 114362968211596) (lf 1117012562409111624) (lf 114362968211596) (lf 114362968211596)) (node (lf 66527500509225) (lf 6125012668180596998164) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10256632915856606773254) (lf 1144040758250029158) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170899) (lf 8264961099116549947444) (lf 12148170899) (lf 12148170899)) (node (lf 118761551708308) (lf 9150593983432754987092) (lf 118761551708308) (lf 118761551708308)) (node (lf 17114800375) (lf 7231844337501482516506) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805829783) (lf 117653516124188) (lf 10805829783) (lf 10805829783)) (node (lf 1482925) (lf 8855473082258443518004) (lf 1482925) (lf 1482925)) (node (lf 120410684874907) (lf 9150666049822886068324) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326235) (lf 792724800862027814) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221568645) (lf 3457383) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 8043600163634562908200) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453641) (lf 9371864826031473524794) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069))) (node (node (lf 2214731789) (lf 1053941277911760948) (lf 2214731789) (lf 2214731789)) (node (lf 97318390243469) (lf 8412526040109193527340) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695943) (lf 1144040757645852744) (lf 1695943) (lf 1695943)) (node (lf 16175161519) (lf 7305703368091958116372) (lf 16175161519) (lf 16175161519))) (node (node (lf 10134659209) (lf 1053934678895296540) (lf 10134659209) (lf 10134659209)) (node (lf 99517749035156) (lf 1035926877187407924) (lf 99517749035156) (lf 99517749035156)) (node (lf 119311441748119) (lf 8486484176279750525014) (lf 119311441748119) (lf 119311441748119)) (node (lf 2040054) (lf 7969903251635556663322) (lf 2040054) (lf 2040054))) (node (node (lf 1335331) (lf 1080976068271767580) (lf 1335331) (lf 1335331)) (node (lf 1144019321196298398) (lf 981884780365283382) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 12839366270349736509468) (lf 5682263782215928414216) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3309867) (lf 882798992432857130) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 3288670217) (lf 1080956277062434856) (lf 3288670217) (lf 3288670217)) (node (lf 99135754527527676485877768) (lf 9150620990736868098106) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13208400238713586335814) (lf 6125039685380314759180) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 11879587985) (lf 117656804573256) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 918828887084433452) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 8412697194487219961932) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144046262452601006) (lf 7010483406417541988374) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 50031738724379) (lf 918833285130780700) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107989974220161174) (lf 8265096207105371308084) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076770979996205891734) (lf 9372062999808240975958) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3383707) (lf 8191210140623480274976) (lf 3383707) (lf 3383707))) (node (node (lf 55528357437477) (lf 1008926169741606940) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235326147) (lf 8412670160794827784246) (lf 15235326147) (lf 15235326147)) (node (lf 123710025162959) (lf 7231844327605877866504) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522875) (lf 891809490222497840) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548875) (lf 3211601) (lf 8191327250706466537534) (lf 548875)) (node (lf 8412490009117514285188) (lf 1080992560946429980) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276964839618) (lf 8634085132875273601078) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6510223393) (lf 792708308187611144) (lf 6510223393) (lf 6510223393))) (node (node (lf 112711552835717) (lf 3473791) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204361732267) (lf 8265105207707556298792) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921925) (lf 1144030862041055304) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500755017) (lf 7305766414088694906892) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10182836931262867980292) (lf 1117010364392734806) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1080961229026328744) (lf 9150611975841031946284) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14698569875) (lf 9150548947436481200212) (lf 14698569875) (lf 14698569875)) (node (lf 135255098540210) (lf 8191210135125922136086) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1302559) (lf 1080963973643681820) (lf 1302559) (lf 1302559)) (node (lf 1414164371814563866) (lf 9150566944242804670516) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16711885015) (lf 9150621011627589025888) (lf 16711885015) (lf 16711885015)) (node (lf 3227925) (lf 792723701350400036) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3342687) (lf 972891875701358672) (lf 1089541)) (node (lf 100617059377319) (lf 8043591156435308150824) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023044291) (lf 9372026953419035902006) (lf 127008023044291) (lf 127008023044291)) (node (lf 6778806307) (lf 936823496263729160) (lf 6778806307) (lf 6778806307))) (node (node (lf 1302673) (lf 1116985074618007563) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 8855473075661373751336) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 1053965465221333064) (lf 6376005711) (lf 6376005711)) (node (lf 199018786078794) (lf 7674539170375017906196) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 84023517546408279781031942) (lf 1144050653250650123) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824099) (lf 8855256909476329340980) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721043) (lf 9150611997831264501844) (lf 52232775721043) (lf 52232775721043)) (node (lf 17114783975) (lf 7969732114849716273178) (lf 17114783975) (lf 17114783975))) (node (node (lf 12819095707) (lf 126450682888220) (lf 12819095707) (lf 12819095707)) (node (lf 8523341883) (lf 9371999930721760002100) (lf 8523341883) (lf 8523341883)) (node (lf 120410617757850) (lf 9372063008604333998182) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277089) (lf 855775195645329446) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074183301) (lf 3391851) (lf 11074183301) (lf 11074183301)) (node (lf 3288670247) (lf 9150404808059149271080) (lf 3288670247) (lf 3288670247)) (node (lf 48933703852101) (lf 8855392020763685584954) (lf 48933703852101) (lf 48933703852101)) (node (lf 1603338648727339044) (lf 7969660049559096819724) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 3288473609) (lf 100064618414134) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 6863008545114027376684) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 1144050653250650184) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114734799) (lf 7305766418486741418004) (lf 17114734799) (lf 17114734799))) (node (node (lf 14563860617) (lf 819749693805658140) (lf 14563860617) (lf 14563860617)) (node (lf 3691307031) (lf 1144013269854912564) (lf 3691307031) (lf 3691307031)) (node (lf 135804250415303) (lf 8412724221582542372950) (lf 135804250415303) (lf 135804250415303)) (node (lf 210015244697694) (lf 6493992592248802672672) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 11208532131) (lf 981901273039798300) (lf 11208532131) (lf 11208532131)) (node (lf 516145) (lf 1053942375476953142) (lf 516145) (lf 516145)) (node (lf 69825498701911) (lf 7010438362724686807048) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309873) (lf 8191327239711350259754) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740205152082650513412) (lf 3539315) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318121824421) (lf 8043699242826365239336) (lf 97318121824421) (lf 97318121824421)) (node (lf 99740291179273090748661770) (lf 9150666026733141884986) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13208400238163494748198) (lf 7969714092754625363980) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1204243) (lf 136348502523976) (lf 1204243) (lf 1204243)) (node (lf 1564847) (lf 8043699245025388494892) (lf 1564847) (lf 1564847)) (node (lf 1008921229322190992) (lf 8412724216084984234060) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 62129454063665) (lf 6272631657866327261206) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85232590957989897410068490) (lf 1008905279020367900) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 450613) (lf 8855392017465150701620) (lf 450613) (lf 450613)) (node (lf 53332287348821) (lf 8855446081551400173658) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260681) (lf 882793494874718240) (lf 3260681) (lf 3260681))) (node (node (lf 88255274378863047984037892) (lf 1080983764853276700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161633475) (lf 9150539923744552026166) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862815) (lf 6125057697579801018376) (lf 140202833862815) (lf 140202833862815)) (node (lf 3473729) (lf 8191327243009885143088) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 7969885260326791331908) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1144050653250650140) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 8486529194683838267446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025179297) (lf 7969849198544423469064) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 112161729912964) (lf 98965106622492) (lf 112161729912964) (lf 112161729912964)) (node (lf 102816082649251) (lf 9371909852132142661672) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724082885) (lf 1035945568885194824) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454227529) (lf 882782499758440460) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14295408787) (lf 1117012562409111563) (lf 14295408787) (lf 14295408787)) (node (lf 1080961228892078224) (lf 9150666019036560490540) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5704933397) (lf 8486484175180238897236) (lf 5704933397) (lf 5704933397)) (node (lf 8121147479) (lf 7674737329858134196246) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375612447) (lf 981886979388424220) (lf 6375612447) (lf 6375612447)) (node (lf 12550824107) (lf 8634085131775761973300) (lf 12550824107) (lf 12550824107)) (node (lf 16711950553) (lf 9372026976508780085344) (lf 16711950553) (lf 16711950553)) (node (lf 3277079) (lf 855774096133701668) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3391845) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 8633886966795087544360) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035945575865442438) (lf 1008908577555415098) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15369789635) (lf 5534689831825006821388) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433735) (lf 819754091852234763) (lf 1433735) (lf 1433735)) (node (lf 1351106279510409228) (lf 9372062974519473537064) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027448523) (lf 1035953265466703944) (lf 14027448523) (lf 14027448523)) (node (lf 15772442827) (lf 7231844334202947633172) (lf 15772442827) (lf 15772442827))) (node (node (lf 12282224791) (lf 837761893560287260) (lf 12282224791) (lf 12282224791)) (node (lf 3557187621) (lf 8633913994989921583156) (lf 3557187621) (lf 3557187621)) (node (lf 52232641470535) (lf 9371981933915436531796) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577781943) (lf 7969786158045244817434) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966841503) (lf 139646433034268) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309487) (lf 7822257256844736544822) (lf 105015911309487) (lf 105015911309487)) (node (lf 745549) (lf 9372063014101892137072) (lf 745549) (lf 745549)) (node (lf 3227943) (lf 891803992664358950) (lf 3227943) (lf 3227943)))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (node (lf 7046766631) (lf 9150422822457658785832) (lf 7046766631) (lf 7046766631)) (node (lf 48933166948361) (lf 9150548933142830039098) (lf 48933166948361) (lf 48933166948361)) (node (lf 125909316706469) (lf 6272568601973985820684) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5436219409) (lf 1026920779659116598) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 8264961094718503436332) (lf 3154468903) (lf 3154468903)) (node (lf 62127843385361) (lf 8412670172889455689804) (lf 62127843385361) (lf 62127843385361)) (node (lf 15772475567) (lf 7674737328758622568468) (lf 15772475567) (lf 15772475567))) (node (node (lf 14563942537) (lf 981879282806915100) (lf 14563942537) (lf 14563942537)) (node (lf 105015642841239) (lf 8265060178308352278580) (lf 105015642841239) (lf 105015642841239)) (node (lf 118211661586583) (lf 9150611998930776129622) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783935) (lf 7674638256163890004000) (lf 17114783935) (lf 17114783935))) (node (node (lf 11476983971) (lf 1053958868151468060) (lf 11476983971) (lf 11476983971)) (node (lf 175926021586976) (lf 8043699250522946633782) (lf 175926021586976) (lf 175926021586976)) (node (lf 105784551419033653416149022) (lf 7969669054559328321544) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424565) (lf 7969849220534656024624) (lf 3424565) (lf 3424565)))) (node (node (node (lf 756683911430455428) (lf 3424633) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 792726454291169416) (lf 8855355982071061905448) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 129206509478091) (lf 981896874993221704) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577781959) (lf 738667311682322444) (lf 16577781959) (lf 16577781959))) (node (node (lf 10134659219) (lf 1117004865827602443) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672361) (lf 9150503889449974857772) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728595) (lf 8486529206778466173004) (lf 1728595) (lf 1728595)) (node (lf 16174948529) (lf 738672809240461334) (lf 16174948529) (lf 16174948529))) (node (node (lf 120409073868947) (lf 1080962874132037660) (lf 120409073868947) (lf 120409073868947)) (node (lf 991287) (lf 8265105214304626065460) (lf 991287) (lf 991287)) (node (lf 66526963769431) (lf 9150612001129799385178) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195149) (lf 7969903254934091546656) (lf 3195149) (lf 3195149))) (node (node (lf 125905692565667) (lf 1035951066443415580) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530236715075) (lf 8486466144289054965814) (lf 55530236715075) (lf 55530236715075)) (node (lf 140202699612367) (lf 738665112659066888) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211591) (lf 7674728344649111994430) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 8191327254005001420868) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 8264916056523206393896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687899719) (lf 8634112154473037873206) (lf 56630687899719) (lf 56630687899719)) (node (lf 1013431976446263456) (lf 7674728314962298044424) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 253963) (lf 136348502523932) (lf 253963) (lf 253963)) (node (lf 1053937981860438178) (lf 8412724196293774934056) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 114362968260804) (lf 1144031961552699464) (lf 114362968260804) (lf 114362968260804)) (node (lf 57731139051561) (lf 7969903243938975268876) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14295670933) (lf 1117015860944044043) (lf 14295670933) (lf 14295670933)) (node (lf 3959873587) (lf 7527091336166825705524) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 8412724220483030745172) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800631) (lf 936831192845123606) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228112407) (lf 1116994970222805020) (lf 4228112407) (lf 4228112407)) (node (lf 105015911211163) (lf 8855464075059188760628) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 9371981942711529554020) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 7969903257133114802212) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630814725) (lf 3539301) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 819747495990444072) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259987013) (lf 1080966172667084858) (lf 57729259987013) (lf 57729259987013)) (node (lf 15504007331) (lf 6124985642184786214924) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695919) (lf 963869285364187188) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 7822230229749414133804) (lf 11611234469) (lf 11611234469)) (node (lf 13893198023) (lf 1144039658134208584) (lf 13893198023) (lf 13893198023)) (node (lf 129207784521898) (lf 738671709728833556) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 118209782145171) (lf 981877083783626780) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170917) (lf 963869282075738164) (lf 12148170917) (lf 12148170917)) (node (lf 103367511432038939215151126) (lf 9372026969911710318676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147497) (lf 8191210137324945391642) (lf 8121147497) (lf 8121147497))) (node (node (lf 10625756950164884652048) (lf 1008918473160097820) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 140200551833775) (lf 9150422830154240180278) (lf 140200551833775) (lf 140200551833775)) (node (lf 794653) (lf 6051162634893771505672) (lf 794653) (lf 794653)) (node (lf 3162411) (lf 7231979454286396899370) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122439) (lf 3457393) (lf 1122439) (lf 1122439)) (node (lf 57727649128485) (lf 981877083783888936) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874249) (lf 9150593969139103825978) (lf 57729796874249) (lf 57729796874249)) (node (lf 125909249589412) (lf 7010456379322219577356) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 14026940557) (lf 1080966174210916410) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 837764093523214380) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573325) (lf 9150539935839179931724) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114652847) (lf 5903651740395191353366) (lf 17114652847) (lf 17114652847))) (node (node (lf 118757323341960) (lf 1116987273641295900) (lf 118757323341960) (lf 118757323341960)) (node (lf 135802505322647) (lf 9150503893848021368884) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 8855491115348650704982) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227907) (lf 7231979448788838760480) (lf 3227907) (lf 3227907))) (node (node (lf 15235113123) (lf 981902372551442460) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 9371864823832450269238) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195735) (lf 7674539163777948139528) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359035) (lf 7674728336952530599984) (lf 3359035) (lf 3359035)))) (node (node (node (lf 614411) (lf 3539321) (lf 614411) (lf 614411)) (node (lf 96768366002312) (lf 8265096200508301541416) (lf 96768366002312) (lf 96768366002312)) (node (lf 129207314800843) (lf 963886874261880904) (lf 129207314800843) (lf 129207314800843)) (node (lf 1108012517094375590) (lf 7305676342096147333132) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10403111059) (lf 1117009263874179079) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526761) (lf 8486457131592242069548) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150867) (lf 9150666036628746534988) (lf 14430150867) (lf 14430150867)) (node (lf 811059) (lf 7969759134248457289750) (lf 811059) (lf 811059))) (node (node (lf 119859250946194) (lf 100060390408220) (lf 119859250946194) (lf 119859250946194)) (node (lf 8120606761) (lf 8855401024664405458996) (lf 8120606761) (lf 8120606761)) (node (lf 66526426865737) (lf 9150639022727563657306) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 972865487422292000) (lf 3162383) (lf 3162383))) (node (node (lf 99517145063557) (lf 1144037459110920220) (lf 99517145063557) (lf 99517145063557)) (node (lf 55531042086981) (lf 9371909859828724056118) (lf 55531042086981) (lf 55531042086981)) (node (lf 8265145767599913156766) (lf 7674593206973476683784) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3342663) (lf 7674737351848366751806) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548869) (lf 3195211) (lf 8191264200311683235902) (lf 548869)) (node (lf 125906229436549) (lf 1080990361923141660) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 9150566945342316298294) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 7231916385199915925512) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 9150539916047970631720) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173263995074) (lf 1053958868151468104) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 66528037642343) (lf 7969786150348663422988) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7748434236364146507923) (lf 1008923973335646294) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 9150566939844758159404) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134467) (lf 8486466160781729382484) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 7231979443291280621590) (lf 1859795) (lf 1859795))) (node (node (lf 15944730714125) (lf 1008906378532012060) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 8486484157588052852788) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384981) (lf 9150612004428334268512) (lf 14564384981) (lf 14564384981)) (node (lf 3326223) (lf 7969759141945038684196) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3244383) (lf 8191327255104513048646) (lf 1597587)) (node (lf 96218610196643) (lf 7527082322370501181480) (lf 96218610196643) (lf 96218610196643)) (node (lf 98531217821735768226848774) (lf 9150639002936354357302) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859683) (lf 7969885227341442498568) (lf 1859683) (lf 1859683))) (node (node (lf 647215) (lf 92368037019688) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 8855464068462118993960) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1144034160575987784) (lf 1695823) (lf 1695823)) (node (lf 108807751456828358694338600) (lf 7010456383720266088468) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10256777031044682629126) (lf 1117021358502264843) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550856883) (lf 8412535051706494795828) (lf 12550856883) (lf 12550856883)) (node (lf 117112082825364) (lf 8486529211176512684116) (lf 117112082825364) (lf 117112082825364)) (node (lf 16712130791) (lf 7305631313796454940698) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819112095) (lf 119852807815196) (lf 12819112095) (lf 12819112095)) (node (lf 12483723436) (lf 9150620987438333214772) (lf 12483723436) (lf 12483723436)) (node (lf 122060489244874) (lf 9372063007504822370404) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178785) (lf 7231979452087373643814) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000375941) (lf 3506535) (lf 10000375941) (lf 10000375941)) (node (lf 2751782949) (lf 8412535045109425029160) (lf 2751782949) (lf 2751782949)) (node (lf 57730333745223) (lf 7896161328929044070458) (lf 57730333745223) (lf 57730333745223)) (node (lf 55531981545509) (lf 7305577262904345001996) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 3288473613) (lf 1116991672695062580) (lf 3288473613) (lf 3288473613)) (node (lf 11879686285) (lf 8486313016404165951532) (lf 11879686285) (lf 11879686285)) (node (lf 1827023) (lf 1080992560946430024) (lf 1827023) (lf 1827023)) (node (lf 17114734823) (lf 7674638249566820237332) (lf 17114734823) (lf 17114734823))) (node (node (lf 14563860629) (lf 1080956277062172700) (lf 14563860629) (lf 14563860629)) (node (lf 1499191) (lf 1053941275965325364) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 8855419057754612645974) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712122584) (lf 7969930273233320935450) (lf 16712122584) (lf 16712122584))) (node (node (lf 2617548835) (lf 1117004865827602460) (lf 2617548835) (lf 2617548835)) (node (lf 1144019321196232862) (lf 1008906378532159542) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1826911) (lf 5903624711100845686792) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 7674737340853250474026) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740061023700435124228) (lf 3424627) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7046832169) (lf 1116985074618269736) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 9371981919621785370682) (lf 1663051) (lf 1663051)) (node (lf 13208400238713586335782) (lf 7010483400919983849484) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 14027071633) (lf 123154362794056) (lf 14027071633) (lf 14027071633)) (node (lf 1433771) (lf 954857684640268332) (lf 1433771) (lf 1433771)) (node (lf 132505178579089) (lf 8486484170782192386124) (lf 132505178579089) (lf 132505178579089)) (node (lf 1144046262184165550) (lf 7969714098252183502870) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 50031738740763) (lf 954862082686615580) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107986125593821334) (lf 8412670159695316156468) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061472918) (lf 8412724223781565628506) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178761) (lf 855771897110446112) (lf 3178761) (lf 3178761))) (node (node (lf 55528894308389) (lf 1026940568519524380) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 8486457137089800208438) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862871) (lf 7305631303900850290696) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244351) (lf 7969903263730184568880) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 286739) (lf 3244369) (lf 972881980096708670) (lf 286739)) (node (lf 8412526037914533249156) (lf 1117021358502264860) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 954875284410613892) (lf 8855446061760190873654) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 53332287299617) (lf 7231979435594699227144) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 94567664820356) (lf 3506559) (lf 94567664820356) (lf 94567664820356)) (node (lf 102815948431523) (lf 8412679160297501147176) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 981902372551442504) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500754985) (lf 7969849200743446724620) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10182981046450943836164) (lf 1117010363385823243) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8855234388183685070992) (lf 9371972904725949218860) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8043744303020015894674) (lf 9371909876321398472788) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 855766399552307222) (lf 2023543) (lf 2023543))) (node (node (lf 2214846491) (lf 1116992771199516700) (lf 2214846491) (lf 2214846491)) (node (lf 1414162721943142426) (lf 9371927873127721943092) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136904298930389) (lf 9371981940512506298464) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162391) (lf 7231979450987862016036) (lf 3162391) (lf 3162391)))) (node (node (node (lf 872488965) (lf 3514795) (lf 999913473465630800) (lf 872488965)) (node (lf 127005338443943) (lf 8264952085320225423400) (lf 127005338443943) (lf 127005338443943)) (node (lf 963883583311200390) (lf 9372062982216054931510) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181492323) (lf 8191327221019652587528) (lf 7181492323) (lf 7181492323))) (node (node (lf 1433745) (lf 918828891043889196) (lf 1433745) (lf 1433745)) (node (lf 1351106279510458404) (lf 9150620980841263448104) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5302214727) (lf 1080987063388209224) (lf 5302214727) (lf 5302214727)) (node (lf 199018786078762) (lf 693635713455046676) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 10671546515) (lf 774711497837576220) (lf 10671546515) (lf 10671546515)) (node (lf 12550824083) (lf 9150404814656219037748) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 8634112170965712289876) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783959) (lf 7969741122048971030554) (lf 17114783959) (lf 17114783959))) (node (node (lf 14966579355) (lf 128649974579228) (lf 14966579355) (lf 14966579355)) (node (lf 8523341879) (lf 9150666023434607001652) (lf 8523341879) (lf 8523341879)) (node (lf 999919527894007962) (lf 9150666053121420951658) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195173) (lf 882796793409601574) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3441003) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 9371765736944066543656) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 9150539925943575281722) (lf 57729796874309) (lf 57729796874309)) (node (lf 13134550210374361710628) (lf 8191020978444014092300) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 5435957257) (lf 954863185621057590) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 7527091331768779194412) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418185) (lf 7896161338824648720460) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114734767) (lf 7969849205141493235732) (lf 17114734767) (lf 17114734767))) (node (node (lf 10805747849) (lf 837764092583575580) (lf 10805747849) (lf 10805747849)) (node (lf 30239992635415) (lf 7822338320538517733428) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 8486511197877514797142) (lf 119311441649815) (lf 119311441649815)) (node (lf 210015244697662) (lf 738678306798600224) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 11476967587) (lf 1008922871206674460) (lf 11476967587) (lf 11476967587)) (node (lf 516129) (lf 1080963973643829302) (lf 516129) (lf 516129)) (node (lf 69825364451415) (lf 7231799291609604079624) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326257) (lf 972870984980430890) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9740205152083120300038) (lf 3252619) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 92919941079177) (lf 8265060171711282511912) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291233317385788735498) (lf 9372062984415078187066) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15504007367) (lf 720652913172807692) (lf 15504007367) (lf 15504007367))) (node (node (lf 1543675923) (lf 136347495497739) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 8265060173910305767468) (lf 1450033) (lf 1450033)) (node (lf 1080978823360118928) (lf 8486511192379956658252) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 202317723664464) (lf 6493992586751244533782) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 102815008776339) (lf 1026919677798285340) (lf 102815008776339) (lf 102815008776339)) (node (lf 3691421737) (lf 9150539922645040398388) (lf 3691421737) (lf 3691421737)) (node (lf 48934106603593) (lf 9150593986731289870426) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293449) (lf 7674737335355692335136) (lf 3293449) (lf 3293449))) (node (node (lf 95119098552483) (lf 1117012562409111580) (lf 95119098552483) (lf 95119098552483)) (node (lf 15235375299) (lf 9371900852629469298742) (lf 15235375299) (lf 15235375299)) (node (lf 122610245099727) (lf 6272631650169745866760) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522881) (lf 972874283515314224) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 891820485338775620) (lf 1106053)) (node (lf 56628003282983) (lf 6641602578033813061672) (lf 56628003282983) (lf 56628003282983)) (node (lf 1026937276964839556) (lf 8855464076158700388406) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 123710025113761) (lf 8191210127429340741640) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 253969) (lf 100064618266652) (lf 253969) (lf 253969)) (node (lf 129204361715875) (lf 8265123222106065813544) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912724082829) (lf 1053959967663112264) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454227497) (lf 7674737324360576057356) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 117110136283283) (lf 1144034161180262490) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 9372062976718496792620) (lf 1466419) (lf 1466419)) (node (lf 5973385285) (lf 8855419056655101018196) (lf 5973385285) (lf 5973385285)) (node (lf 8121147447) (lf 8191246163922941165590) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080595991) (lf 1008908577555300380) (lf 2080595991) (lf 2080595991)) (node (lf 12550824091) (lf 9150593965840568942644) (lf 12550824091) (lf 12550824091)) (node (lf 1117015867454570708) (lf 9372063005305799114848) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293463) (lf 882795693897973796) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409392645) (lf 3424613) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 8855247895680004816936) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466157489704943750) (lf 1026922976333332538) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369789603) (lf 5682263784414951669772) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695879) (lf 837768495797583924) (lf 1695879) (lf 1695879)) (node (lf 97318390292645) (lf 6715425585324827770924) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 1053967664244621384) (lf 14027448519) (lf 14027448519)) (node (lf 15772442795) (lf 7305631310497920057364) (lf 15772442795) (lf 15772442795))) (node (node (lf 14429708439) (lf 92363808899100) (lf 14429708439) (lf 14429708439)) (node (lf 3557187605) (lf 9150422829054728552500) (lf 3557187605) (lf 3557187605)) (node (lf 65427317907527) (lf 9150639019429028773972) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577650871) (lf 792718203792261146) (lf 16577650871) (lf 16577650871))) (node (node (lf 8191210140627843104918) (lf 954875276826345500) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911309471) (lf 8412553067204515938358) (lf 105015911309471) (lf 105015911309471)) (node (lf 745501) (lf 5460866824533992112136) (lf 745501) (lf 745501)) (node (lf 3260711) (lf 972868785957175334) (lf 3260711) (lf 3260711)))) (node (node (node (lf 188423) (lf 3375473) (lf 188423) (lf 188423)) (node (lf 57727112241161) (lf 918826688061177896) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 8265123232001670463546) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369781444) (lf 6493929530858903093260) (lf 15369781444) (lf 15369781444))) (node (node (lf 9731940489) (lf 1053942377423388726) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 8633895976193365557292) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 8486457149184428113996) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114685647) (lf 891794097059708948) (lf 17114685647) (lf 17114685647))) (node (node (lf 87970997764232) (lf 1026915279751708700) (lf 87970997764232) (lf 87970997764232)) (node (lf 100617327796375) (lf 8412634130898297126964) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 8855473100950141190230) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114587327) (lf 7969786161343779700768) (lf 17114587327) (lf 17114587327))) (node (node (lf 12013854883) (lf 1080980466318344220) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 8265060179407863906358) (lf 1597507) (lf 1597507)) (node (lf 105785658228184424664121374) (lf 675614717875765256) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3473717) (lf 8191210149419573297200) (lf 3473717) (lf 3473717)))) (node (node (node (lf 106507) (lf 3449251) (lf 106507) (lf 106507)) (node (lf 96768366002340) (lf 9150503887250951602216) (lf 96768366002340) (lf 96768366002340)) (node (lf 120410282221763) (lf 1008918473160097864) (lf 120410282221763) (lf 120410282221763)) (node (lf 16577781927) (lf 7453232280287582666764) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403094675) (lf 963886877550231636) (lf 10403094675) (lf 10403094675)) (node (lf 7583703085) (lf 8043735273822407524396) (lf 7583703085) (lf 7583703085)) (node (lf 5839167571) (lf 9150611993433217990732) (lf 5839167571) (lf 5839167571)) (node (lf 16174940336) (lf 7305658333195195957270) (lf 16174940336) (lf 16174940336))) (node (node (lf 102265185853586) (lf 1116991671687872540) (lf 102265185853586) (lf 102265185853586)) (node (lf 8120623145) (lf 8412679166894570913844) (lf 8120623145) (lf 8120623145)) (node (lf 66526426882121) (lf 8634112174264247173210) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244301) (lf 909815092638990368) (lf 3244301) (lf 3244301))) (node (node (lf 125906229436579) (lf 1053965465221333020) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734412161093) (lf 8634040096878999814198) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202699612319) (lf 6494001586253917896712) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227975) (lf 7969876249829001691198) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 972885278631592004) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 8412490009113151242280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687883331) (lf 8855473083357955145782) (lf 56630687883331) (lf 56630687883331)) (node (lf 123709958062240) (lf 7969876220142187741192) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 385035) (lf 136347495137291) (lf 385035) (lf 385035)) (node (lf 1053944579064430763) (lf 8634085125178692206632) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 936861435992506508) (lf 1008926169741606984) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 66528037642313) (lf 936825695286984716) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 117110136283269) (lf 1144037459715145824) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 7822239241346715402292) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 8486511196778003169364) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 8191327228716233981974) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375596055) (lf 1144016568389681180) (lf 6375596055) (lf 6375596055)) (node (lf 855786745484361882) (lf 9150611980239078457396) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066955) (lf 8855491123045232099428) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 8191327236412815376420) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9463472261) (lf 3359079) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707362447494) (lf 7527091329569755938856) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 40136939708425) (lf 1116994970222919738) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772442819) (lf 6272559594774731063308) (lf 15772442819) (lf 15772442819))) (node (node (lf 927837191354318982) (lf 981883683873701940) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 95119232770189) (lf 7896017206044386557996) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 1053968763756265544) (lf 14966972619) (lf 14966972619)) (node (lf 16175161575) (lf 747678908983590932) (lf 16175161575) (lf 16175161575))) (node (node (lf 118209782210711) (lf 1008898681950502940) (lf 118209782210711) (lf 118209782210711)) (node (lf 12148170901) (lf 981883680853655604) (lf 12148170901) (lf 12148170901)) (node (lf 103367511405016791359471638) (lf 9372062998708729348180) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121032793) (lf 882790196339834906) (lf 8121032793) (lf 8121032793))) (node (node (lf 15100813471) (lf 1026932871938015260) (lf 15100813471) (lf 15100813471)) (node (lf 140200551833759) (lf 9371783759039157452854) (lf 140200551833759) (lf 140200551833759)) (node (lf 696397) (lf 6272523563778688778248) (lf 696397) (lf 696397)) (node (lf 3195179) (lf 7969849217236121141290) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 2751766537) (lf 1008898681950765096) (lf 2751766537) (lf 2751766537)) (node (lf 57730333745161) (lf 9150611983537613340730) (lf 57730333745161) (lf 57730333745161)) (node (lf 15369535652) (lf 7231817308207136849932) (lf 15369535652) (lf 15369535652))) (node (node (lf 10805715081) (lf 1116994971229945914) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 7822257251347178405932) (lf 12819243183) (lf 12819243183)) (node (lf 132505178595533) (lf 9371900864724097204300) (lf 132505178595533) (lf 132505178595533)) (node (lf 1144046262452797646) (lf 7010456384819777716246) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 118757994446984) (lf 1144008871808172060) (lf 118757994446984) (lf 118757994446984)) (node (lf 135801968320663) (lf 9371864822732938641460) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 9150639020528540401750) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3252619) (lf 7305766425083811184672) (lf 3252619) (lf 3252619))) (node (node (lf 8338730055520019054755) (lf 1026938369496236060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 7896161326730020814902) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195727) (lf 7969687068957837836296) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391803) (lf 882802290967740464) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 96768365985928) (lf 8412670153098246389800) (lf 96768365985928) (lf 96768365985928)) (node (lf 129207314768067) (lf 981901273039798344) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129454243941) (lf 7969759128750899150860) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013723795) (lf 1117009264881107028) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 9150539918246993887276) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698586323) (lf 9372062994310682837068) (lf 14698586323) (lf 14698586323)) (node (lf 1666396739890462770) (lf 7305703369191469744150) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 981886983952621714) (lf 918834384642424860) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 991273) (lf 9150548929844295155764) (lf 991273) (lf 991273)) (node (lf 66526963769417) (lf 9150666044325327929434) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 999887085186564128) (lf 3211535) (lf 3211535))) (node (node (lf 125906229469349) (lf 1035953265466703900) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747289283) (lf 8265123229802647207990) (lf 117111747289283) (lf 117111747289283)) (node (lf 9371954918371161194654) (lf 747672311913824264) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3424585) (lf 7969885257028256448574) (lf 3424585) (lf 3424585)))))))
set_option maxRecDepth 524288 in
private def p40981 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33487a47b9a2ae1ee23f3c1970f6b0d3487a43b385b206641c390e507661ed443787e690131fa4404479b90fe1e6a8ccc4bb0941465e0778124a32b009c20a5193835e25ea03ac05d00e9464607b802aa0eb010c83a4ac195820dec583518f834a02fa8c6c131020d462e0e6820c8f7f1efc144478385ce1ba2054c783015146260749187896e02fa4bdc0e912b312e405f479392b2021a3c0c3af12f51df602a80a900aa1df43c0887f10de1d9c3c98067024a090c1a38238a30b01ec89651838fe61d9a8c0c79d0fe9441e88380a8a2ff0b54872517d81d245ea403c881100d45ee16d80bea2f30154054877d10fe1d9c0358005110545de18380bea21302a488481268fef02a43be878110fe21bc3b387f700d2001c210517586b20f2a8b9c06105ba02fa8b5c19900f245aa8b8c60709b545be25c8604a2db0d4487a516b81e60d44896475f819a12bc3af5167895201541ee9166a2d301548b3c4450845459605487810ed601aa3c3c7870151458e02a81268ebf09a422580550ebd439e3be80a89107439c10f48659106219437f516180aa09240198066a2bf032c12782d121e9457602a803508ae01a2888c60b09b543d602a911110561ee410e800f000a43d2888c0550ede1e5c8885107a20e088a3e2c82b0f89456e0d88362a2b30b8437447fd8fd21ff28abc82b0f4525664ac80a8a2ab073c104477f8efe02a2405c0a909b6202c3be5153815a0c2a8a8c76b0eed453e0798124850b0e1c14250dd80c243728a6c1ad22970b7c1e3514980f60a128a3c1ad06d5448e44487df91061f7a3e1c8550f851dee3e2882b0ef50b1606d82c52245451616e8238a1bb0b7486e5143a2161f0243ac87710e91e163c280a8911f2074417888e9027220c4095141845a0d8a3eec23106c51d963b287dca27f1c6c2e68750a27b06b41e5513b863a0ec41c5513981b24382442c887110a432289bc4bb017d44d626386008f63035c3d85133815a438287bc2870f7f02a487b87be8f7b21fc3de51318c261592897c86f0f691dae437876aa25b015c0549109025944ae44387dc8eeb22043ba47cb8f960bea894d04b1065449e32690ef8dfe43bc419512581ba448e024808ea23301ec02c81cb22320a1c3d9912191021efa883d1070f69440e02c911892b31df443f87728f6300fc047476192b225c40f489fe8eb71ec43dc875b0ec21d9c3fd9102a23f1e04054475f81521df43c0875b0ebe1d9c3fb9103a20601aa88ec86f0fed446e3dc882b0ff544660e5821ea22f0f7429c8428a22b010c833511380ae033413280a90efa1e043ad875f0ece1e4c888c06700060492887c4b5017d443688480a8a20b4414054510b90de1e4a884c793220f21bc3c051058f06425c09247cd8ec21f32881c00708451e3e43f878ea203015c01980cb21c7019c05490e30ecd43fe42a87a0a1e343c43d850fd832e049287dc87f0f611e76440879c8fe721fc3f950f981521e7487bc8810efd1e9e3d381bc8f2b1e5442a87b6a1eb049403390f38f1e43c643f87668f1722043c550ef910e218a876c7610f7143ae1748366a1d32224426c8831099439e3dc80a90ec21e12109c2e5053d082e105801b042543960e5821c8f9702a43e590e390fe1df2870c047011d437e03082e921bb073411c50db80c20ba40e6823a90bb223437887638ec62172826c7110e9e41343a050d9803a00a410450d7808a419a86ac4c909390f16261861a87870f1405c83c2a1a71bdc25d86e8a1a316143a350cf83ae076438650cd82720d9a865c7130d1a1d02864c7110ea11f4e44187d2a18f11ec25050c581ce070a861c71f083a14ea860c1b5078e02f430150bf8e561d1a562c37b15891fae849802a8ecb1d943f550bd8092083285dc71d0ea1219e43386fea1731c9c3a250b781ca0c2a40bc887102d42d6859870c8fab21dc3ea50b3804a009c32150b183ba42be173829ca15b0b9414d50ab85c60a72854c4050939429e23d849c89e71d343778885110e215a275c4eb016213ca852c019004e103a851c1cf057a0a6a850c4bd07ce122284fd09f1c56110c713509fa13a38b42238e24a13b11642208e28a137018c2188733085d42663fc909790aa1e5284ac0b70055424e0e881d30e191586399856100c612f4218509180c612f4217508f897e1222846c7250e5217ea845c6f705c2422626380bea10f03ec28750858e021c1c2b15083804e0f8c1f2812106821c32412c87f1049420605580b3038541fe3928746a0fb185c83dc4b909e141e605c81c2a0ef1c9c3a3507580ba03841398074a0e7039418850718fe6202e43f880aa0df0b8437345678ace1c0c2b0506d83fe197a835c5630ac21ccc834506187c24182834c4b70bff018c1ef84308bf717fc05d85faa0cf01740718074a0cb06a430b84b90c01418e02e84b70861418624a905f896a120282ec4b7085d416e10381f700554166173829ea0af075414d505590e620d64418834a0a71c2c381823106cd41463858703035606b41b2504f8cf240ea826c8712097221c44250498b2a1d1a823c10502f1411638387030cfa0bac11c50438a02140c015504183f6080c51b503f85ee1bca81ec31d07560e2281dc1d505c6090281cd039178615fc5f950398aea15dc5e3503786ea0dfc525503585ee0aba819c4cf09a633ca230c41d08c1) (q (ReplayFast.packedGroup 6 0x1962959c3fb0c954ac627186f6a55f1ca43a352ad89fe1492955c47b24494aa63a0887120961d32953c4d30ddd4a9627f8526a5470eb41c652a189fe1014293529f83fe0d1294ec13925371cdc2b45299863e4a0294bc73706c94a562e3874ca5271c1c32c865700a20f8c207529183e600aa947c4fd0a494a3618f8344a51720fc3e3528988f616b2943c5910a4518760a1861ca50b101432e528389c61892940c73702720d9293fc5c70b5149f623d85a6a4f700ac31b8656a4f318d432b52778e6e04e42c38562a4eb18dc015527385ca0f1a938c3f30c9549be31b8635005549b627f85a6a2ef0bfc8bb526b838202fa934c4e90c41499e36780bea4cb164430d526383721882158c2f70561498617686e2a4bf1f24159525d87e6127292dc703035a1d6292cc6330cb1495e18d838ea4ab073c14e525380fa01ec927487590ea213a928c4b909d202fa927c62b0d65493626086e2a27b0b941ce913ca49701643fd911d21da447c005821ea493036405f524780320822922c667108a208a921c04b0121490624284891e7b0f842524ee39dc6065c9204ee39dc63b7c0cf8f3c9dc706740cc81a11dc5475607391d4a483066c0cc8f0ca47f0f74225923d884648ee8c1806aa47306a40738958a46f015c29c886d213204b291ac03700ae031491a886b0ee71e3c3b952358312020a919c035019a09a422b806aa463460c034522f85c21bd425d86e28bdf17bc28285a6a45b06ac07e8176a4570d2c09247a981061ea40de522982060c840bb5227833a0d4409252258a0a17742d352238282152c0b0522181ee487e0d18176a43b05dc0bd81050b4d1f0616a81cb070e0d443e0521b8a6204b290cc02f030602128cec6412339485e33786750e194856321870ca4270b7c18852118bce186a907c3eb07d21c323dfc07b05ae0e1c3df520da2420a22905d0f1043d453e1a8914f0f2a0872904c25322fd481e88b840ea40b12dc218520389fa148a3e0c7c1051148060e3916121e208728ffc4c5086147f602f81b1017d47ee87d91f2a3f31cbc2f38758a3ef18cc32b51f585c20c2a8f9c34922fd463e02f918ea3e302f427651ef8b3205b28f6c38705ae1e6c3de91e9001e0a228f5c27b061547a61c3819902d142260da9088a3cf1b0c05f40f581ea05028f2c051081d46860d8805f2341478e0de80850f531dd43d451e1808601d28efd1170825477610f80130845472e26391caa3b70f7c21751d986ba0d54386508985da42228e6c4c32399475e31986bca3ab185c0e1410d810604348e9c78d0eed47461a690fd239f1e5411151cd8ab210d28e5c757236d47261a690fca38f0f7c2a3842ea38b0f7c20751c3805210428dec8050f0e1d9c3fe91bca383116c03751bfa12608328dec06b000e10828ddc53902591e9e40287a6a3731f9437f51b785da1b9a8dac347078146ce35e86330c8208428d8c7570c0946be8498210a35b43c48bf51ab8ed601aa8d4c4c50bfd469e06c808ea1cf1d5c1e347c1a1ce1f028d2c2ed0781468e176919b898a02fa8cbd12f101d46263ab916b85da0f228b4c34d22c745fc3ca90fc90c7207443140d781ae01d28afc76b00dd44661ef8410a22f0f941f1870ca223019c87990fc86d3061c1b45107a1da1dbc033510181ce13b2873d12f22fd4276024919a86d303c43d0436186c21c141b450838446446c211477d80c21df23c9c0770f25220e02c8882910f01648834881809e420a3afc07d0ebd1d6e02d875a90ff064488045618ac2158a3d0c2d70f410ece02c83b2850b01ec1424877895a4442437c2d922d521b6258911690d706448cb486980c64622433c19122c5217e0c8915e90ab12ac8b4485185aa4462425c45b213901ae02a806a80cf0154033406d80aa01b2034c05500d101be02a806e82d301e40b4421d80b20872043c077010d0a1e03d828682d701e40b5416d80f205b2212c05b0849108e02d8422810701dc041446d80fa11b2210c05b084110a602d8428884f016c213422180b20882112c0590449087e02c821e84470164111412d80ae04b2093c057024d04a602b81288257015c095412580ae0492235c07d08d5021603b8084851301ec144446f80fa11ba421c87710cd20de43b8842903321dc40c47ff90ee1ffa417c877106d005643780148f1b21bc3c6480590fe439a3f8c87f10091fbe3f887ee8fcb1fc43f247d98fe21f623e4c7f10f912076417881c902b20bc40a4803905e200a424c85f10a1211642f88449003217c400483990be20e23aec8870eb920fe443884a905b221c41f47e98fd220b2410c7e9104120463f48810905720ac42447db90561f6a414c8551051207e42a881e8f5b21543d647af91021eba37fc86d0dfd218e43586fe904721a437f475d90c61bfa2e2c8230b8900563ae8014a2ff01648bf50fd81e6015c87e514580c24512868c72921a14176031905ca0fb039c83e504f80c2413a11cc061047109060308240847b018411e423b80c208ea11fc061047d10c603184308283017c0a0443380c610ca21ac063086910be031842ea1230f9c848503b80c240ea8d0c2ed226d467e06e808ea33b18fc015519b81b20b2404747a180f606641c387a102d1453e0cc805906a2453a21bc063086d439612790e48f431e8414447c38a0a16b23d0c7c30f41455e07384eea1cb) (ReplayFast.packedGroup 6 0x107448c53e18b4605e29efc4b322114f761c890a2a64306440689108a29345243e29320a7b70d1c96a53d9a13210a29ebc8bd083a230a9eac50f0e194f4e0cf93d18a72049a9e7c49520c24ab420753cda79a114422b9024a79b404c22e9016a7970b1c18540858312031404253c98e6e0daa3c6c10f0f1a1e7a9e3c0b3003e0e4c0bb51e38312478a735c037018a39aa9e2c65727871c1c2934de989fa149a6f2cde51bd210e46f353c180c601749e08e1b1c4a113c71453c1a752388421c8e2c9b9f017c02e8dcf0872374a9d4c44327514efe1a8885ea77b17543f48798a7770a0c81e53b9819a093c168880522121d9c0018066a76f111c2298e1aa2a345448b053b5a76a405422f9016a76b115422b9028a76710fc2258449203d4ec62248445089640b2900c1cb1105440e16a91028493092490053258e6e4c929d7ce29087638823c9c2d1038e0ab43c9808708361ddc897821ea7431cc49d053ad9ed211147b553aba756116c22e9028a757408c22f9024a75310f470e53a78c6219629d2c7070e0215929cfc80310f54c76314864aa3a70b648b64f27832238d2735c18923a539867308f27030e39aa730c18903023982864c78f02493766388874c9b8f0d4416c910c9b8b0eb48644dbb832e4c726dccdb91b8e36dc0c18dc49b7336e46dd81871bb136e60c481811b714e6e0f48652a3a702148e9810ea47b004c002923c9f6713dc8614f178e564e7a786c06300be13f42b248f791ee1d22492c2250f2a04b247bc59325924e6c9ce90b9259202cc05b858d0c06164c05a806100be3c5c1e48f0d124a3ecc20e88f69f670ebc4784925875e249278bc06300c2017c78b834d1f654e8e3f78890a743018402f83b9064e0daa9cfc06100be0c7c1b3539d8e4a1d129cdc8d30b72233a9ccc06300c24e5e318867ca72b083c1d2820c91c7238c2dc88e691f724642dc88fa91ef241c2dc88f690c71c7c43190c2a727006c11c53918eda1fe42228421000e01a29c7d0f302554e3616888828eb71d6c10f538b8e0e1c2c0ef538985460e8c14e538787b210ec210538593be15d44f9538389ae46ae8d5880ea7034254218517585d245d29bfc0b1015e1d5c374477b89321de61f0848082ff16840bf4169a19e08e2041c3870552020c0b48003001e1dea041c7a321fe1f143bc8285000a020a9bec59d02d91dee167877aa6f7065c079812ca6f30674077922aa6eb141c9b8c3ef0e19318e16a822498a7013c2084c41833a04b25ddc4730bdd2376389871718a647e42f382ed26e24d049ba8c6311ba2eec62686db077e02fc2df8c4109ca4dde0e08620a6eb314c8fc871707722634629871723f24d041dc85c117d54dc61c18c530bce1c3c9a08d5d0a0a4b1c2c59370a6e7130435a83ef09054dc62f3936da45a158a9a0c583267a3a9c0a193409abb35742d985b713ad357668b85c113d9355e282936e98a71c4c38a87170e1e2fe46ab936d1a8e17843ac83a907721b446298d5d26de13fc68585c113c14dbe37d86f90b52169c0b1846707161f8c356536d8e2a16dc4f0536b86f62df29b4d24109414d9e03080bea6cb1c4c3a053638e6e1c329b0c3fb26bf18ac325535d82721cdc9adc5050b4e4afc2b45359834e4ba29abc6ad21d21d329aac7110e814d4e96091d6a6a311ec25152b78cb2195c02892b6a69f1cdc2af534d8c564aee95d86aca69718bc3565195803246529a4c59125594d1e417885aa68b164c3a3520ba41601aa7c1c34b1f053eae26786ee9e1b3c341a68faaa6871624957534189fa179c3978562a67f412c3a747d790721f5a99ec583251d4cee74982ab1f294ce6315864ca66f13fc2d6533589fa4cce2c38524a66300bc033523f85060e3c35787e390921f8a767c4af247d399e2c58ea69cbb399c72e4eb39d9e061c7474e67a6623acc0c38e669cbb39747914ea78bce187a72ecea703123972998c1810306390a997c7290b1a1d1a996c2e303aa08ea995d0f302494ca616e81cd04da08ea993ca7f14d60fe452c5325827213f429185630aca130c2ff532383b60774386532180f60b3c3c2531f8c2a180a98ec0f322113ce67ae81831e714c6e9638488a6330b640d0911ea62f06b41ce8176a62b1c643a7531381ca4c460d380bea61f0394986c1a9017d4c2e2628434a6130b6c15b9307839e0a6a976c1a725d94c169828e0d04a63e92982c267049a09946ff53038d321a4c66053018d0e1a343408cb8910b221443852ff8a0e155c1f5870ca5ef017c97b52fd8c56194297dc48f091a391297cc6f10ec621e2918d23108414bde0318566a5eb039c06c8e4aa47712ac222923b084d4bce1f5866f08614bc622284268ef70aa4041877b22914bbe33c8240a5db0b7c1e052eba2a2020a974c2e5017d4b9e07780f31c6d442602b9108a5cb014401552e38c764b8639a870c850f0b3c0e482a7050d4b7e11d92dd803601d296dc1ab01fa050296cc54725af130c21a52bf897a4afa886c191221a04aa96ac1ad073a0b941e04315873a42b2186c315015e0c32969c4ef0c414b462ca8748a59f18a432652cd8cce4b2e4168832a24f18a489352c98e561d12963c5050b514b1607b8176a58713fc29152c185ce428a95fc3e708614af63818746a577192c20bc82f109d1036206801d082d4ae60258499256f0f8420752b58e02))) (q (ReplayFast.packedGroup 6 0x16ec4e789db29e60dec4ec84c1090600a400e83ed07de08442c485a913960e4c1cb870d0e563e444c04cd3aa420e8c4de8cd30b86337c5a78aeb29e633540f4837b19ba13042418029003a0fb41f782110b1216a46678393072e1c343958bd31f234b6c1d78ef11f2614e47c849bd8b7e17044b29521137a17042df89c9138653cc23389bf0c560dec4e384c109060fb41f785890b5226e41cb84f70e361c34395872712fe518ca92552780920252a92d34b13814dc61f69370aa47058c2d45521a96a547e2608482aa3b03a4185551b898202faa8cc7352855545e207865caa2b0dd444b5513937a334c4db85bb139d334e2de85c319a526f62df85b90b8226f2a77c9d90b863372a5fd4bf29de2dbaa5fc37b297d514ea29951186f653aaa87c36d182154363409364a9db0deca76550ba9ca25daa84c37b1261541e6c8837b172954161f78642aa07132430d550186da2f6aa7fc37914ed53f61bf8a26a9f714340ba85a8a9f312d424154f787721cc43ac4c978ae215f464b54f5864e4b8aa53d4a7175953ce1f384bd090553c626086e8a9df0db45f654ed86f22a8aa75c36d131d53a61b68c06a9cf28e41b98b2ea9cb0de44a454e3892a12d4291850109fe1222a70c72f0e19537e0588488a9bb1a943468aa4a95b12d430d4875a69621d4a5654db8d261a645a454d9891212d425254d7822a4632a3bc37b28ed4646291852507c246426a1c5cd1a85535634986951991534e1f094cea9a3213c417935ea99f164c29154cda442187a3c9c0c70f25520e1ba8bc8a87f520ca1f54cb89ce1292a64c1ad078d531e1bc8ab2a98b0dfc5144c1786ea305aa61c5070055530638e83af0e9d52fe1ba8b1ea97b0dd459154bb87de1222a5cc7330abd16262c487290abd52de1238666a95f130417394aea96b0fbc1f08656a96707740e78658a9631cd41b154af854600a424454ad8d0e4d92a55c69f0e8152a6343904ca94f0ebc59554a581ce13c2592c3751649528e34986f0a6eb4dd424454a183f6197aa4fc8590ddd527638c874ca93703a41895499876e0d92a4bc2d90f6952562ba857f18f9524e015832f213f142438644178c56105c9b0484ba13e212aa48c37b1a49523e2e78d4ea91b142409e929aa9170144209548986f20dec558493186fe24c2a43c4e3248152161d6874ea82b50540af548386f652061b688d8882f105c359547f883a1992a3ec84f0d6551ee1d68c5ea8f34d543a08715170151de1b68c18a8eb0dec1b68c26a8e70dd44c454718d6251be424888d0e9d51b61ba8b26a8d71024a34c2050cb9519e1bd8da4a8cb0dec6d354638632210c427546186fe28daa2fc5950c3551760d180bea21b015c886545b8cc64aa2a2cc37b1a6d515e43a9364a8ab26cc34989b0a8a725dca28c37512c1513e0ea82e30545513605780ad054600940bb544b8e4a1d62a24c0f70241511e2bc857b0ada326aa22c37516552cb65968375175d510e0d181c2a8830dec507543f918e50f61ba88b296630dd45984b1b96360dd45a55383819e4e0a041c2d301051ea606287a8a44706cc91147bf83321efa3f3c2530fcd4b3633f92cca3c703148f153b58e3219929c8c0cf27211ed612987b4a633016498c523b819e48ea992c587264948de0cf9236a29f0b648a750e585a24392858c70921614ec626493b0a753112c9d453b3a7664ed29bec19b26f9486e0cf921aa6071a04981531385be4c4a98fc1a9263d48ae0ce922a850b0b5c142487781a621da436c05b10d90f6e25483daa7cb06bc9f253e1835e4f8215dc0db0575021601b8084a2eb06c48ba543b8cfe4b3a977c2eb25dd50e61d790baa31306d48c4543781ba02428eac1a923a921ae02b886a82ff06bc0bf53dd85ca4f7206bc03f01ad415e1719056a86b01442085433890a120c27f83e10a4d497e92981e924bd495e03c807b24ad50c6263942f85ce02fa8e3c4c3238d50b60f482b2a4bf497c429542b864e0d8aa14c7150e81509e34281e5259d509616e823e8fef1fdc000800d246142c61cf83a321614f2e06d93caa847073411e523da47a0882a10c7090cf9507e066875aa20f441c111541d869a2332a0dd0f300d150663858366a1bb09b486e541787b21092a0ac0f502c1504e26082e70d721b8a3add23d0eb550460e382470439503e26381b50eae1802631c1cb18c550362f892c6a817013409049bb8b6617042df89baa8130dec4bc4eb39d663ceaa03c71f0e2a1c6c6d6540581d2039431153ff8d2a4ffaa01c6950d121a7c6cd53b1888a4f329d5d3ab0d0e1a8453153ab94ce1a2c661509fa756427a425d3ab1c5a212c71853aba7624eaaa00d3ff19761a8453053ff8d461a7c55453fd87fa0fec52b53018cfe1a543498cc2a5d732ec9808cb4805f00bc97553fb8ca64d1c378417f820a05fa9fcc0a7014a08749fbc79502554fd60e382d904394fce0e7820ca7e313fc2d453ef835e4b129f6c70d222e4fae31e802aa5531c4495453e987be41721edc3db091a11aa855c1d521554bae06192eb00cd4f9e0658066a7cb12fc2d1860092af4f949f3894b03ce255a9f3c1e303ca25ba9f2c92f128207a449846e1839a090236fc6df017a1b82966c629259a4b3a405c2d301aa1bb440542bb85764f8e025808e9e2300742174dcf80be373c21f84451e21478e01b91e29233) (q (ReplayFast.packedGroup 6 0x21245149562aacf0dd481c5563aac625b42db8b82aac716c42de896aaabf302c2d88c00aabb41543a04a29874628a2679c45908a6111c8094c538b9e3532514d4270c42557c51447d58faa20bc19d955d0ca12b0e27f8c5290932124a90834f19e621241d18ac2a4f716f444e4ac389fe1014293847729f62b0c2de889d24f52b0e20284ff0a4e2b0c23b94fb123649ea679c849069e559c1bd8cf2a4f7046c93d4cf389fe1014291856b109e149c23383a3158633cc2de896312e2558c8654cf3972633ccab1c62f2ac5559e1a784ff0b520decab355318c6e07cc32c4cf39726432c5a04ac389c6188489c84a4909f18c432b4849869e13fc2d4846707462b0cab5956f0c5633cc4ae81e92ae6212429183f32a624bf2424c46709fe55844fd89b308ee25740f4862b29f61ab44278849105e2234326868314121b1c50a889d0b0e278c2e69439131e0c9c39a870d0c7a00ac203811b0a4d55ce8c8955699e70d3c1d18ac309fe16a4ab5956f0b7a33ccab08b0b03d216f465884770c5613fca7d84672ae6213c3565573923618ac417836d0c9a4bf4608868307e60c9c6c685270e6a1c3431e9571823600aaab7ca030b8616f467b95611b0d55b61b68ad8aad755acab0955aaad725dc679d19119e52b0e1d1837b158555a6399870ca57708c41b54ac3869e13fc2d49567158625bc4b186992ad625e4ab692bb0afe55a2ab6c96312de55ac4bc86990ad655a2ab5d4f728a155a64b7862b08ce4d54ab1c873109a1ab2561c34f09fe16a4ab385bd2ac62b0c95dc34f29c6186c27f852307e618ac2338b410d324aea561c4730b2213fc2d4817315862d0434c9569173253dc59255698ad618ac9aa8873106a193432581e103ca0fcc517852702a609fc13d830922e5559e8c89552aacb08ac31e81de98a7148c95683e118a5558e5c8956189c649928c8d55f090600a4011801d0b224642aafc4b524c955761f981090a4d556e5cb95598b7a25daaabccf3138e16ec4fd4cf38b8616f46794ced99da16ec2de89be99db33b42e189f2aaab1cd49f65553aaa62d542e1896caaa716ec2de8964aaa32d5c2e1896eaa3313fc0288be7809a149a1a7c3a32a320d3c5f389ceaa9f16dc5b1554d9a2a16d466b534ba69643a498a4d11864e1cac38649cf9a2216c42db89ce9a2334442de89ccaa9716d466e55499a3216c46925541864e0e7aa2bd34b0d02515aa9bc4f92a4b13dc6a455158b8254524f5c5b113d554662e0834f07462f9ca8ac5b30b722792a13c4b5284d28a62448a29248153c61189518a90f0de454d54758b6616e45c14a2d86fe28b251dc37f14752f9e2608be7284f138c2424be78982121431084c1091228a4a434af9aa8653c2514c01d234d162629c8e4e869f16242398af929ee1b3c1a78a2925225504a9286c729ee0db42338be7119e2f7c5e0862f017e1c7c20e86ad09ce213c41b86650d221bdc1848a40a52305cc1dd85a9163f1c0c3ac4a29869e2be42c486cf29ee1b1ca7d847308ee0e8c2338abd11762dac5b48b1f0c5e1c84356884f105e20dca138b67167655045b0841d0cca1a4493a92911451509ea7b8b1f0d8e2da445d942714520dd45b7944b077602fc2739514869f2be41a7953729ee4e74a3a5537a9ee2cac9ce9536869f0d3ca7b85c1273a5442aa3c5b9130d210e1bd898e8cdb20b4438434faa8253dc36384670b8225c44b0896312d218bc39084f7083a15bc356884f103220dc421853f069e19b2aa2c879108a1992aa0c72f281a54f61c98758aa6f0dd45d5551586121bdaa2ccb9f0d062e9a57ccaf92a2a259ca2c836d0e8a1cac4c05459aa2a2be44b3837b13b12be6a8a858908e62be4271861b0c4254f4a2f814b037e51641bd836d2a822fb2a48c62f28fd516645d954495f354542c48af929f6524423b953506f20db496488cf28b22902a99d54321721ba2a2cd29124e94a2e2de8d24a4eb197c32c840924e92be6a8a858908e60e8c57c84e30c361654271862108ce54cca2c953706f634b40f4928aaa672dac5b38b6f0c560dd4a998b1e95f354541d18467292254d42de8d211a3a2be40f4862b1902552432686832a8d55262de8833107e4d2caa3d0b91a3d5246a8a95350b7a5242a9bc37b15fd54d62de8b64aa2b16242e084732a6e54d4271861b0c4254f4a2f814b037e5452aa2c0bf2a870b8437b55158dee550417080bf2a2a5202aa0c6f722e60b84a9d86e8aa6b54dc2e095410b7254d28acd1590ded5506a9b85c10b720dec4fd55378b12170423988952a5e138c30d86212a7a517c4bb814b037e54dca28553f8e061d12a9ec0e50ded54ee19395398e6a0d9aa9bc0bf076a0bac1b0529184024a429a7c505269d4a2e315928aaa6b0db49648986a51754c4945553383721bdc17086e905de039435687350616214c11887ef07aa0ea4a15528b8c564bf41f984a50dee01fc17786ad25160ad2a98c833107e1ab2a97c5b912d954b639b81390ac554ae2718620aa53138c30d54638e160e7a9b0c309060202fa7c9c7350e893e4634c93608b131624a7b8f911f2626041b689669f2716247c894631f2554961b68be8a8c753dc2e1836d17a533562e18cd49f273e445a7c5c3169d3e462c485c1137a53dc2df836d12fd334e2df89be937b16fc4b24589aa420e8c4de8cd312a6259c4e881e9136e) (ReplayFast.packedGroup 6 0x1892b40c323064a00aab3bc3292ced59fe03080b52c9559f60d9815eacf704cc0ab55f3815e02c437450c3abe6430ab3cc4bb09d959de195802aaceb12e427656739bae14e471456719e0a14e47f2566f85d608ea9dcc059277159b6175824094570dec51542e586ce0b941b154ed8b9a35221c6c3ad0ea2448c1c642e585ca06c41e34a2fa9da28ba48fc13106c1244648f89170b92244251dca3b06f60de455a566b8e6e1424195870cacd313ec2e790c29fe33fc480883d11efd599e09c952d0ace141c218566582720d82b31c70b06c5598694e8596ab6356c45f6564f98b240f460354c1a982593c3a755a7ab4e1d02b2fc4cf08c13d5e1e683cf1ead59761d683889eb33d641e683d31ec93d667eb83cf1eb1092616882488fef016c3fb565b950e0de45b75659875e593e1d68bbca60b503cb274df7a60a09ac13382551bed595e07c80fb0e19587e388961eacab1c9c33e5653834e0f1a51dca3b176159469d58a6519821a3c665564f83660d82517cb9706fe28ba3dfc1cb0f7d59361d693148af313342bc564b80be02cc1e38360ac9317a409f8568a9cf1c4c6ad5495944652522bcc3f70af24062a4ad49529cd288e1bd8a22ac8f142c2414ab986f62ae2b22cb7d0aee2d22684c3fb199511c6250924108e2423a64bcc97190e15dc6845643ac8615f42b88c8eac8734042bb8c7eac831c4438a8d62985b1c4438b8c2cac7f08a49c546b385021acab1ec4e10c0958ee3818522a57b4af429256398e323562359c4670d6558de05780ad07915226a448baa83cf07a40f38a20ac6b0f7c2195613ac262ebab19c62b0d5958c63418daaac5f1a6434d869314c958b61b88abaac570dd4b14c37b1655589e1bd8b6c980b0dd460252f9a5f24d52b0cc37517d50ff61fe9618ac4b132434a86f2ac472c540f48baea93f20d4a4f55ed87f657b2b10d481118d579eaf382b4ac3f1c6c38e8bfaac3b02c4302554bac3a16ccaa5561d9a3216fc675561ba1de50eab0cc3fb18f513e627c84fb1a19585e27284dd017d42f60e790bca8db0deca36561588ee00aab09c6951695584637687caac1f364c34a8cb0ac1b1ccc38693eb8c764faab05d57d005558265ba85771681581e1ff8526ac0b01442088029041914f6447853cac07048c1b0560183e207f40154a4586ea2912affc37514812cc61bd8b30abfb0dec5b855fb97620db461755f98e6e4332a1cc50725c543a6a1c90e90d5d57de1bd8b90abd70dec5b355e9abd240d2a87d50f172d52f61bd94bcaa0354045ae54e9a9d22e32a68d4d12bd545261679148abeb1d0482a9338abe7205c438533fa67e215aaf8c0a910521752af7c62b09ee1d7441987d125fa146419d55ed8d2a4fea9d1d3a307a9351e2e585cd1a8d51bea3795eb8c561abaaf4d3392bcf1f2441e55e58b7216c463f47218c5e1c8410c8666abc717d423985aaabc313049b88488abbf018c8cd55dd8052143aaedc683259d57669078436abaf158c2b284c30c01575632b80510411574e05886028fdb1d8c3f655d1817613b2ae7c41d20515736283905a981f0dd460755cb86fe28faae4c50729c1571e283870ca4bb119c92e4c958e323252ae2c2f70de1570e4168856aa7f54fc2d655c1839a19f2adfc4bf090556f628294d28cb718c432d53c982724f22addc01b0052103aadcc04504f14b8631892e0ab6f31c42dd8c8095032a04346868f14b156d6100865e94470dd41bf8a22950332143528a80ab6718dc0f9865c8abf42842af55b1982215e45e855af828641aaad6c5b90b6635baad4cbe30afa2f1aac9c37b292b0db4ac95447897e180a6a9c05d00be057a681cd03288e5254ad44d039a0656b46a94d039a0634942bb8c80ab5b15c42be8c90ab57139c2504d53996215bc6a955a99a1a15cc64555a78e221c5c3898c22ab4b15d459e55a38c5e1aba5c0d5a3171e17245c055a38b9a172c5b955a1ab421a7c3508a24ab4328dc3528b48ab3f1a7c5a2559d97521a7c5a3559b8b7616c45a95599865a0cbc01555978c6e077aacac4d3207d564e1bc8a4ca9b35364251559187c2120aac7c32d0c6e1c32ac6c7350fb9562e27a8522ab13173c6ec55878d0e1bbaac2c37b2a1d541e11a94d38cfa533e262842ea883173c3a653eda12608228c8c3ef0cad367e9cd9347207d331e39693ec996f00ac19693ec972b10749da4a298b7a16ec4e1448787c2121a424c8490d261a7c65b48499b3e1a64663434f869e46445149191109251045c485b117292b261d18ac8a8830d3c8c894d306f655d24f5c5bd13d546461a7944109fe16a4ab09190a8835104a6788492aa633c42de836d2592262aa71c9730b7a2e52a67d441069e13fc2d48393289611cc2c9907729c64562678ccf10b8627daa20c8492a0e533c2de9440ab070c0413a553d84660ed41b054cf8b7a25ca424d4cf069e534c4244d438b96350aa69c4c109120fb4a6954cf90920d3c27f85a9299e1c94a9e54cf869e212427f94d32a3e212485c834f1092533c24a847322b1560603a815eaad71cac9a254cf89fe533a424c34f109228a4ab5557f8c5e366a37ec6fd067555f639a863d0e1955aeab588492ae955ee023957981b6023aabbc5cf0b96354aabad5731ade16dc4fd55738b6216f44f7556f9aea16c46c34b5596aa16d45c14a2b86fe28aaab5c34f06f6)))) (q (q (ReplayFast.packedGroup 6 0x239cb258d111231241e84089070ad6354a483d43d120e23dc93dd27b1131241ea1e88992b9e5204392872b0e52241c1b688bca903231c48687372901573ea1e88990a56573c46389190e625202ae7c8990b9a1c9439588cb06da236aa1ec37b2e862264a1e87370e62573c45e574380c2017c1bd837511661cd439883611186232c1d488850d1a22e2ba0c6b909055cfe18d838a920716e448155cf8b9a232a7d4c34b1f51244621f901a91e3226448885cd0b962412472c8e50b9a23c248dc7df0715246649585cd1219241e46885cd11b523e6397806300be14142f8856891cf018402f87090e020d9a46bc0b50166018402f831f07420d841b38731078d234e1f988d69183055c454c11d0b2d226644c805f00ba42040ab48999152246c1bd88c1023a22642e088f8915323dc2e388e71152234c483858d25ed22a6454806300c2017c02e8dcb1dee112c77c48d3915223dc05a80b300c6018429c92c911a60d2c7d4939d079122a645492c911a522a61a6973f2b9e22a4030805d04fa02dc05589192cab1bd4278491991ce018c02e8023002e212c6e785930b1a104c483965512315cfe96488d3273a02d4059806300be0d241e48f08ae6b14e460e56558c62018c0309654ab9f0dfc1bc83731236230478b88d2a84f509c920551585ce4c8c9c454af8cf259ba966c719259943961a690e4939f54544e7545f8d7252ba9fac72b20911e4e02d87929b8f01646e3510580ae44128f5c2e123d54e461a493f4a463114401a80689b771edc3b68067000a087a60ed391088a425c4338011000648c25fbc0791b752f6627186bf09052f3602187ea95af0bb4a2548d7906a194a400d73b184e5cd4264837b1656235c2b585910b162fa45e68bf70e2a2b5ca2f8c2510f21b1c2718801183a2f6434683f708c1235eb9d8c272e6a235c7538bcd09922fdc2bb8ad7184a1b1c60e930b0d1a573a56bc7150d3e15dc3a088790ec640fc56b573d809e103ab9dc72520915cd646b97350c495ce603980beae6b16445f488d70c4217842d98c02ae4717b431056298eae1882a2fc74121961a7c60e86c71849235e46b97232e6a1d640d382ed2c52309ca2f973781ce44dab14d7232e6a1d640d382ed07820e84b1457358bc2262c2db8c02ae670784329572391ae5c8c6129731837e0704933572d8b221492b91c7030e1e1cbc3928c270e5a3074343972310f21d8c1bd8b2b2e5a5cbe1e686f0ae5b1c0c387872f0e4a309c3968c1d0d0e5c8c43e87ef03725cac56bc3a515ad5c8e3a0856b2e460dec292811d16555cae17b83d4a4cf1b34933572988e6169ab93c2e1261d5c962f08620ae472fa42b88bf6910b22149aa5721815e02c4372571f817202ec37256afa766387cb578e30ae3b53241b25031827a1594b5c85629c5f40c4813844b1c5d5c6eb3b968aae3304c41b35717827254b43859296ae2b1c0c3828106ae27101432b5711881256d2b87c6312e1b1cd411894d2ab3759fca1f4b55ab362d52b85c6350806195a7abcf571fab3f541e98f628107031c0415585ab0a2c92b84c65f0cb218d42075707881656d2b82c36104da1964b81c7090e020d92b80c63703e65bfe11481deadfb0d8c09a83c6ac731c44b1c56fb8cee1c32b7cc15304f95bde11686e89f0f18cc95b8f86a38b4e9c31882312d5208048e256f5836a0f1ab79d65302ad56deadb85b90b7e31dab54c7350cf956c6039827cab5356a4ad855778e6a410cb5454ed8c6e07d432c4d6faaee53b46b755178c6e545ab78c0ab016e13b2b77c3272bf1571e39b95c6a9cf501ca734a2786fe0dec2dd8a26addb0dfcb5154ffa9fe2d72b75d48717195ba610496e7839a57e2b72c31f25c55b8e14192a2adc30a0c15756df8bba4b1ab69c5c70ea15b268fa96d2a13f10746b24fb9880614042934f8b8e66427a7c3d6b12d9139fe1b98ad89ce739cc7dc8e8705563e2a739ce73054e0ab473f4e739ce60aa47c34acd875e0eb456656ddacee4d8ab6dc4b90c055b6605580b5061556f638195bc853f0b6c14f53638a0a4d8aaeac0bd2ba95b5e16d829aadab0ea482655d1815a5742b69d5f32cf15a1631986592d0a014432b56d1950215ec2be8cab0d1e297a8a9c0b922a55b3eb4882df061547d6af991f4abab02c418542a1839e0a820e8c70903a25752923c025248d5b361f0802aad970f842608480ad9318ccb439517803600a4a8b56c7a96a1202b62c3ed09015ab62c88528ab9b1c1c32e55a9ab5215fcb564fe19fc25a2cae6561d815a5872b61caaf06f22e9ab1cd4072c715b0609c95f9252e5afe174823aa88f511c2d656bd85da1ba2b5dc8171f655ae62618430ad1f5a3c58b56b78a7236eab5acc6f075630bab59c56b0ace340ab58c6330d7a073cb434fe1863e4d8a7eec4770939293e1bf8375149d382e7058fdd087e3f82b57c43d1c4d5496adf85ac89f313e4a928d18890b130424253998e0a4e64acc56ad97822f1c2bd8bd0acf359e437b56ab8e6a5aa6b3b870cad4f5a0438656a586f2299ab51c37b14495a8641f86aea7030f7c9c0569fa446055ab4ecb7f2d370de454956998b7253161bd94c4ad2f0eb4627569586ce5a4e080870cad2302bc05683c6ad1f36cc1418c6ead1b15042a49092ad171cdc84f568986f6285ab43c6bd0d8a0a6ab42c6330d7a455432c56838b22) (q (ReplayFast.packedGroup 6 0x23947d880170d864c3c7b780cb0d82496402882c311e223cc18480bf03663c54844818d23a63ff2479c6f724b20b0c10483a122a65ac47c3847b226923c692c81f303ee56ecb46968508f617ea472d32924b24b24120801b0052104a011c6130e91005e96880ab00c6008c00b86c1113223dc3a287270e52241c47888e52de259e4bf8841127824f3447985391b9d23ce48588f3099a24241fc868320355fc692c975b2db3080cb6c48f191ee171c381872924fa23c2bf7c5c10b86335abf6c4fd2ad15fae2df94bead4308c4b324eb185864e9a732d6e105065a843e34e61846209f26f8c44b279937060c38e649b7f39847584dbd9b7e37c46de82a71b8137c615482ab1be1508638294208c9338ec3248e44a30313f42c185649c03060c0de4def846219f4384836290db21b48c0937c9b7f36fc6f782ad1c01585627f852702365ec408a9614afd308c41828276a78710149e19284afcf1a6438a97e2afcb009c28597678b5a5d9c2d357e3aaba4d7abf0c6992f3d31264ec85b913f526562de85b913a1264e4ca85b70b66264a4cac9950b823122befd7df18ae16f44ca57df8b6e16c44cb57dd93e216f46b857db894a12841f9846726995f661ff847709455f5e23985df0b4d51a62059468afab18dc0fa928493d727ac4fb85b71ad55f4e233963296fb2df42698b3cafa34154a1d57cf96ee1a6459e569b86f65a6abe6c49701ba12d427750efa1de192abe5c37b16755f2624d9242af8f06fc2f4861eaf8b13a4bdf57c3860208b413e57c18afa296abdfc1c10c495ef639a836a871f0c6c141838eaf771d3c8949338abd30a0caf457b987da167c24457b7acae00aa3eec31f0fb95ed61dc94f0af6713fc29297b18b5a5ebe9f785a6a387006c8e157ad808e0252bd5c203274d5ea60fd8658af4f1014291571bae3600aab93c4c72e4d17e639785f90eb15556b3b9554a8ff1a24a3f57a580aa033416780a8a9af13fc193817529ad5e8e27e97a18e6e04e42b2453d8e3614f43a8527789fa49dabcfcf910afa5572bced33d0b065e6e0278522af330ec418e8388af2f04e40ae577d898e5df2bcac3090d7e08eabc9c0f701f616a2bc8c4e309395e3e1a494169cb70b9cb9b41898312060472d541785b2088a88dc2232236505abc6c47707e1598e3819662a107198c16c9082af171b7c37184c70eb15e2617382a29f4b12dc21a4f819f4a099c13082551f013e96bc4824704b23e92bc4cf8d049a3e12792c5a9090139a630d80e70c3d397e72f8187030239a272fce5f03123c92758ceb11c8d3a967528e3caf073aa40c18eb49d633adc0c18eaa9d4b3a940c18eb08d431a84bc15787955228e40f48a2083c7078c0f28b9e8d431a84bc38aa70d0e2a92bc3c6810d262ab2350c68f0d361a846cc5783af06299c554869515655e0ebc18ccb2f0b1a746d257838d464eaabb8c0332ee15e06134806eaeff00cc034577d85da1b926ddc24f1b755dee0798126aef30b844bd5777a6460a6abbac1ad073a4872bb9d32321593b7e0c98edeaee3096c033576f815a02ec277576d82020502ac8c4b52b215dae0bb976380325d8abb4c31d07155d9e0d78176aecb1954bab5763804e10423e0ce431c6a38dc71e87c11c7d5d8601480270662445abaac9850b6a25fa775c3491dd53ea61a68fa8aea3010c32b820eac5b07541718238a95b12f41f38436963b492c2118af3801a004c4414af187c256fa575c5e10b512b96175823e959f177ca5685a695770dd41bd8b1c943704e40af48af94362bac57a88af2ea22aec57286990d1a2bc4579884f0c620dc4567970d2e16471250dcaeb15ea5d4455d837d143522be5758af5115e1cdc56797512c5922bebaa8a1b15d62bd4ba88abb115e2b9434c868d15e22bcc9d3820106e22b3c118975faea659dcafc575d89521362babc05104215d56575975495df08d41044aeb8e922bbc2c98aea95df1d242dc859515dd5d46bab975115ea5d6c57887450e4e2bcc3418ae4aeb707fc95a5751aea20dd45675757aea22b3c50d975706ee2bd2babd0b914362bcc3488ae4aea35d449648af4aea35d44bab575983fe4e9ababca1b0d1e2bcc39a8a1b0e8a5d5657a86a515c95d4e31d842d0cf95b9e18f96e72d815d4618f88af2e9e2bc434c8ae4ae9f07fca98906d0cb20d141f2804f022600aa1f7c7070b5216b41f795beae9b1c2c3828562a68f1bbc9a3864aae974d1ca515749894a13c423a84a2ae8f211444652b5a56a1d12ba2d21f0b515d0e1758276aceb4c54894943a8abf423c2af564b80a25b32a0fc2d1283d5886610836d174d573e0d180e7221d459602a9164847b433c11e559b84de073411c5209869a48223c5c4b3270d04469bc80ef0f221e2c088495981c601740da8958a9030b8c05f543d895e0f74210527b81fa4f828ddc197024d21ae0cf91ba8ee702143b9886aa103038c30996749aa7037425a84970122007424049199232354c93d491986f624626a9d39d120534462c9907e923322642de8894921b033403549039206241c030805f06f624341ba83671165243605a806106ea22cc193964a9207241c44c8903117a243447b806100be0db446883670e162462481c9071206018402f96212b360c9c1b349039a22226447b85930b9a240a688c0b30156017c02e81c302bd246605a806106f6) (ReplayFast.packedGroup 6 0x207c26091430cc6107c71e82eb017e06340d481a71c9e390c304880b1c8245443cc873f104216028a1d0e50956450c21351ab839a4e528b6d0e50956207c21091438a663b5a40fc0df21ca017425587f90ff6447484b90ed101e207c8a88e412286136a8a8c0df00ba0b84b939313017e463c7278e43034638d4973834b10d5207e3fc881f21ca131c727852f0c121cfc2c044db81aa1bb426d51438c12393c0d480bf059a0b9c1758e3f1c7a072c3318251043d439622284411b6e42360aa8e4c9f8f4e4c03a4fb1897e5ee27cdc13506c93e6602c878711062024009846e9f0b01ec9004f6b84a239427b4c4952b213d0e12282a710a13d0602e80e321113c562558eef92b2392a76cc4951c893b5e0a48e349dab0d1c1e44e97a7ba38fa72bc0010016482a729c6610352130c03186791c7a394416882511c0648e405f8e4b01be36dc22e8e571ca6392272bc07d095245e2729c4c30352018c70180bf01be36dc33c8e3d21221564711d0e51c69380e1768dff879a390a6fed16d1c692036245880d1c8606640ce8e3724f638d2406c4bf012e028c0c6875723965af41e386eb0d521ae41c184d91c7e48344064dfb87a638e26f9cded1b6e053472684471ca137b62258e509bd741d41238e3a9bcf0c2437b8dd381c609fa672cce51c3e111480c4ce5887210fc7154c678b6e3392611d4651741294654483ad14a1306e63383ab18452ee660d83ab18c12ede1d783ad176d2b8e1d783ad177115362a685430e192b365668adb07562b8a2a8c5510aae433a11fcdd3047d3786b2c96b49bbb0dd460d4ddb850a450c9bd4dd79bae0aac1538e569baf394c1548eee9ba71b8413f4dd18aba1c32249d677252d04fe09f84918e6e158a246c48d1db21244725448d8926123472448f1819e46ac4784dcf898a52bc33c8029086d37260c88dc38a6604aa64ac4ab0c1e110426d4b278f224484142490b86f628c2484c051082923de023812091e7013c09048f1891a5d72472c37b14651f9e0d681068f5304bc08347a1808a01d23c6c3e108251e263c48f8504d637b23c4c25f04c237fa3bdc1bf0c451d0e0df861e822307441054017802e1d12018c5b90b7a24ea011c10302ed005e00b86c1004600c2079cbef07563142042c03903061ea2018c7290e0612e484686032ba206bc94440178e92165401880170d824cbc2fd90a70b2656da01ec71b192900ee1c9969080631b0c3608031035e1e8401881af0d861b049a188f10c0900c6360803b0b2623cca9f40178dee005c3608749010a00c4070908b035e1dec01d40318e92164c35f803d00620444079844308961d0c0d78ddd036a384caa186f7010a23946fe866305b209548e84743a65e550c3618749010a005c05f86c10e8504463c486bf007a00c4088844b0886374a088c7890d7e00f40188111088a375a3c4c749010a1b0caa180170d8206cc2a58743017d03ce00b86bf007a00c408884450d8203cc70c9089259258da079c34b002e1b0caa186f70d7e00f40188749261e04442228deb0322034c25586c10e8a1cac3948789035e378403c80f3220a0b5c16c8e05207637fa3c4c5950c0504463a480850d86005c36087450e5204440568743ac3a23c430141118d86550c37b930f21120442042c6bf007a00c404293a90b1a406c21f8e2c8b1b111421c8e20810b1bdc35f803d00621d2436180170d8203843a28729263e42240428111087216167fd83cf1ed9044680583cf1ef5021621e84431fea0f3c7b5403da5b24b5c2ab874280631afc36195430dee1b040189025007a212c71493cd019e16542c9858d11ca180c7da81b3036a06bc78c90031e860b643f3403d8062409436186f70d8241d492c803d202e1d143a487290076165430181af0ef500f67cd844d007a40a40a685950b1a054c78c86030e8a3b5c0da87050e560ce4801834502220d2c1fd8b2680631b0caa186f7002e1b04987803101c202fc84481af010a16143bdd07524b21d143a487030b264a2420645858b0a113c7f983cf1ed116167b783cf1ff906062279022810b1d2401dc5950b1a17ea018c0170d86550c37b930f0d7e1b0442580311c4a379c2278e1b007602149a1961d21120f3c708408581a618042fd940f036606bc29585851c2237446ed88e501e637ec042835109524dec71187910d721dec3ce8e031b86060c8f4403b8d821bdcaa186c30d7e005c9878de70b3223c43c48dfb265223946f985110b0a14843018dc9031a06cc0d7803b1ba2376c07981810f1a05aa478c6c30dee005c2c785e322ee422c18480db11e223ce23d9373021d23c6250840d24b24d4c1d096848f131b0437b95430d86005c9878de70f1206bc3d0d32f0c051e263548ddb2a7e11ec9b986b91c06072c08785850a42180c6e481b501e206043d08e10821f4adc20640858c0217eca0781b3035e14ac7088dd110de376a018c0170d86550c37b930f08ba3dbc9e686c10d52165404285110b0a148428e86030bf63b540d981b5035e00c478a8ffd0b5a3d0407786b903023f1c08791ed0f11021600b86c32a861bdc9878f6f0d7e23947d8825711e2103424588f31f32021420983e507c2128435e82c111ed0216065804f00963b5474b9151010923de206841307c255e425048f380a20b0c209802907ca0f84bab83a12d0d23c637b95430d7e))) (q (ReplayFast.packedGroup 6 0x68c0e583511bb638da8cdc2e9034e0174728919b1c8e1604b9b8e4aa337017406f81a705d2466abdcc05d098a4c4a8e7d1cf02555e5695f8e48aeff483c2185411834e37fa90dc4c501be01749ac82e71c8602fc8c782d90352068c71a8e4f06a24b9c90d879721da504471d8e5b04e60adc85b521ba43642328d1c6632346391ab78c38702d924960ce805706a2002c88f912d225e003c112400b8012002c492537b844a1e549bd47cf8cc214ac71e81cb0f9e38d264ace350cc214ac0e587cf8f9e0bb472147cf859a06741a893f704491f360c881930edf38d417dc3591c8507b603d86791c8e016c72880c1016202b405781ed1b6e038c06f94651c9638e472084ab0dda0b3c153825d0f960bec3e7881122da325472641ed8392078433c8e471ca2198406080b10066112c131806b1d9e1d9c3b4876f1c921ef4b7887af0f9a390416782a7050e07b417d86a90c921bb41f08e4b092a120ab78c0e91c965bc4255975d8cf2391ab78c0e51c7203a472580c1015a1e3c3f980330cc201ec33c8e472476215429580112de2028c16b8e430ce219dcb498e350a720494727834723115a4e1ac814101fe5a4ab78c05510fe201471a818f032638dc721835925b545c60748e4b095212ac2568e491c8e393c1f38559299d15460708db70066039471c80e91c96030405781912de238f48b884a9095615447248e4704760904a568243068e14ac9c78066a2e303040708db701ca38e4b788e3d032200cc03d80b1015e45c4723975d04760904121834700ce21fc3b382d70f1e390c095835306b614acaec517181ca38e40708db7032201540748e4b018202c40568445183a14e4bbf852b1c9e1dc43b58811241a390c8e587570dd645c4301575d805202c42184551895212ac2568e491c8e393c2a894acade3064416a87b49b9314ac29c8dc881ab067c0ca8e351c72052406a8db6a6ff0ba4012810326fe1c34b45873304814dfe0768027004a14ac17480610ce209041a381290f321ff48ff8e47291a42248e5937f2f2a1ad47208e4907a650f471c90e525e95ad63f9878f2b220d1c1ac812b1c695646827903b1c8e19846f68426a89b1564727417f80c605fa96ac7b51c7905feac8839d02fe130c0da92e9073a4c5ca2692d50032009c31c96aaab235ae40139316aaf31edc84b834d025554fe3318e50a8cb017407080bea81f0d1c1ac90fd1c694fe61dc93cf879e390a9e6c4450892392c3098e4ca78309ac728538780ca03940ab8e530272030405883db23b64e1c72343db81d2392c0728e39018202c40568e4525f648c422887670ee21fc440883db09ae1664303860b0bfa393a9c3c3dd1ca24b96225826b0846460e8c1806ea1e30d6472182eb026a017c26080bf21e239340a59200a4f70e8cbc4520d80f60b5c88f50f180ca15ac0b080e51cb70f347204e53826a017c1a384a725ca36dc9c38e4d24f6394c723920d1c7a0bac05f4e538272129c21a805f02724b949c381611ca6392c7268db7013604d41a386611cb619e471f8e3d1ca2318c129845f21e1394e04d80a5095612a42568e471c92393ca5697271ca639029c3d2e51b6e026c05384a702720d1c9c38e4b095612a47238e4923b652b472286610cf248c471e876704a643ec1115387a5ca36dc04d80a7094e04e409a805f220e391c9c384b3095e393c72486132782180c2fe8e3d0e62167c1ab82eb0e1a02fc9b986b50ce2139cbc55107868e476c7d2842f1c8a198439a920f006a0d5c71e8253220d4f062648135068e4e1c721920100be052c97a920d1c9945f616882d51c8245f471f539389761d5c3098602a70f04e409a805f094e12cc72787572112180c309927aa5cb04e40a492e51c964804721835506ba4e1c72382ed07ad4e1e907905ca5cb04e4972527b827249ec0b080e31c964b9625584a91c8e4b768488e48a4f7026c05292f501ca12ac25484ad1c82391c7248e4f1ca652b2906c09b014e129c22480bf05ce0b8471f8e410396093c905c21d21e343c40375201879e38e28f6d11725c947a6030977100ce38ec01681cd006a00ac88b8e44a2db06440a68e34a2a3110c72851438e96176278ac14d1c9903568728e4101aa096c019806b0ece1fcc26384c11c9e3924a1e85390a5e38d4777c14b1c9937260a08e34943b073471d92dd003600a40ec81d71b9207540f080b101be038c0708e410596075471f82a71c9a392c71c860f005210bc2a886231ca2097450e4dc98a9a10bc05880748b1342242c44821839a09bc11d409784b2025a1ebc4b31e2a393a04bc8211c7a025c77782cd0132028c05382cf05a604ac71f8e43212e07543b697711b6e0f5c7258441287a109c72486610d72130412096bd0772513a04bc7f90ffa425c3b88dc9025204ac71c8003012e06740cf80671c86393c6db82e912b239442c08e4a9ddf208471e8eef1b6e033422497710ece1e3c094812b002202942104eef9dde12ac22080d5084200348868e39083e3942777ce4b07ae12cc72782eb1e2a37fa1ebc56b270e39140228e51088e50f42108e4907ae4f3a410c2d1069a071ca0893f90f6e1eec87d90970ffa1d9c6e48129025638e40088003012e06740cf842100ce390c72790e51b6e0bb4777481f819e01aa405c2d31c851606846841f81be439402e84ab00b645b400683dd1c92) (q (ReplayFast.packedGroup 6 0x1d9c3b5878f2632390c0d881ad1c6a38dc29892e72375026e1f3806d1c7a095c2c480bb01724afc848909b0cc2026c722803508ae01ac3b390fb220638fc35c90a1263614140b993230545026e84892bf092a5744a79933d0c72043a007c06d1c7a095c05d80ad0136162472784b30962391c72483e7001e115c95f8e45092a57445ec84ee801f026c2c48e4f0966391c007879b8ece01ba2c4c06d1c7a06340d981b51c6a474c721400fa1f61e6c3c780a700da38f42c486612206087c1118e3f038a003c3e08e3506a2390c0d381b51c72393c43384b10a564b723e0c18d017602e40d581b31c6e393c2588e4907ce1ae41518489070647ba2c4c78f013601b471e818d0f82390c2c48e4f0366474c71a47c1834e06c40d681b51c7238d49738e4f10ce12c429594ad1c911626258979483af115c2258e451c8e19e4834406d83ae01b43c787c11c8209c42c48e431f8e4802915c0bb015a13c27e3c1a5083e294a701c0d1019a24d671c80971b6d1626036878f126a06340d881ad04c238d49738e47024e162497747c187a60f3471c81a71c8509860c681b1035a06d471a92e727a2393a036c1d70ece01b43e08db680db39440eb82611c0639041368e3b0066446c036844b2eb9380e49a80b9019a5e04bb8844b1c76391c33c86e0926b075c11889351b6e48ac1368e411ca20334701876724665e04722845d08963f1c725522b926a36dc0eb823104c238ec0198e512236380c3b3511b80ce01b406784570896392c7228fc7a0d2391a701c935068e1e3c5298e391c0648aa529c1a50346294a72dc1b1035a294e72d8e34926b075c3e0c09704e2446a3dec4351c8d075e0eb87bd1b6e04d47e347bd8f82075c0d28e39019601540d98e4f035638dc0d88e4304c2063405680b900ce1d9c3b587bd126a08e4b1681c51c7e0f4490682851c8212b4152830f0dea392a49ac13503ad1f060eb80b9016600cc01a8e3b1c8a073411d82390e6a0d5c09d91ec83af09843e080ad003601d40eb8e031c69075e13087c11c72069c72181a31c6e09840eb81d51c7e0e7c1c381bf14a616f449a4f11817602b478880749f8f02b405c8fc6a45704d471a4261a5be098491552df848602e411c801b015a01d49154261a5be08d4728826104ce390296fc243015a02e496f522b9ca209ac6db47c1a95e1f04723521b9c6a466e7018e388f8302e411c81351c6a466c29c8e4f035238e470182610f81466e05c8239026a38d47288347047619840c6812b0f32425c3fe876d233636dc225806d000e10928cdc09704c2446e3e08e38a11b14e421350838ece1e3c9154ed780f2441272dd0fd1c6d380e0dc8ddb8246055a6e1d1db1c8916260ea8e3f039a38ec0108dc30cf207b42c48e469b87075471f81cd1c7614ac01480210866391c29c85331c9e393426390890eae06d42a8931f272603aa50ec2cf1c82256607484bb22e5192622582570cc648f2130c0e104e20b7411d80751ca2010c022865b008a391402186491c7609c41308a61087a5d723d6c5bb09b106f6255803308ba207c3b387f30982131c7248e4f287a14bc29c8e4d1c6a00cc22e881f0eda1eb4067814b1c72065430581bd0b864e0a0b5c16b0b8611aa415c06106ae1c3488b81012086143a3c5d53f038e025c71c819100ba08843db909702560f4c29c8e411c9e038484446a78f16160472180971c7206443538e3d0f9e1edc84b812b0a723d0472747cf838e54fc11046a7812e38e435382710f830f4c72046a785d2038c04b8e390322435c03a89591c8a006c72783d9047614e433086a68f17098472846a7a7b204aa2c0c0972401107e1a58e34812f0ecc2c08e510f82391c3e781551c9a111c1d9919b1c86025c0a48e35069628f204bce5102aa39343e08e47083e392c86b8e450766466c721805d068e1a9c71d8ed7033a14cc6e180970f3239043fe82dd0f1648e472746a7868e1f047238e510f9e0554726841f1c96435c72283b32336390c02181cd02924e5471a8645033a370c3cb882b0d4e1984b3747cf8486394406f826123c238ea3e0c3b30f822874a5747c1876616068cd8e4304e2396a1d9d08d0b02090c71e8e5101be01743e78e4508a61f0472584bb1bb6391c1ec83b31c7e4d641738e432472463c7278e3509660d4484143b38f82392c25d85810486037c02e83b305c2380c72043b39c7a072c16a828109765cdc91c918f07651f062c082431c7a394406f805d083e391c262921b1c7e0b540e5911b017e463c0d483b3834e068c71a8e4f1c8638dc3e0853106a24dec1d986a90cc21d2c374511b85da0b8472d8e429bb73b5c71e921b1c7e13142c082431c0639048b482e11c6e068ca3247cf8ad638f472881491c6a0d3439f87cf1c96107c22c8e47098a0f7c8ff94cf1c0641dc7208bd12f7259923e7ce510e7e38f40a48e35069a15ac3a487cf1c8e198c223853319862f4464d94212bf11f3e25d81491c6a16041218e3d243641a49f48e3f0cc214ac70191032af239040c687cf10d11a9e229873f0d4d160671e85811c82376c72384c51c07037c02e94111c0602fa6edce5104a2055472682d1083e198c2238e4b21ae39140a48e350a660d3488d458182aa38f4726805d1ca25c9c72782e101be052471a8531062642dc37a82a51c96160472384c524364c4ca328e3f1c86) (ReplayFast.packedGroup 6 0x390c00f93131c721edc72582d51c7e029c04c8027004a0a8c35b83c124e60cacb4587570b5e1b447278101086638d4b9a8e46802b38f416c8e43059a003c00a83c705aa38fc16c83911c8500562608e49098a391c1ee84c71c9e007c3db8e4b05aa38fc1688e4105b2390c05380a30142027c16680ed004a1d2c36b829d05460adc1c1839d1c7638dc0e3859d26fa1e7c3d280150fd200cc2eb8db70c16086a3dbc00f097645f23c5ca1d05aa38f22d7c7550d6e1c32298c4c10d6a4c6a0ebce390182390403280eb03220d1c007826527f214c409290970eda01bc0eb8e508a6303b40bb92e683b300cc12180cf00ca003c728845d0a6201ac8b9876701ca209490d8e3903b24f3a2c0c2d71c7d0766175800f06b24624b1b8e4f0e961d5425681950c161764295969303b219c41204531898a06f47234011833a015c06785310b021d9c3b587f30f1e04ac092852b0022373c72384ab10aa48343308589a65a38fa2c0c0cf034b06940344531833a001c0018033024a38ec3cc93290ffa198442a975c89e34704726449f849e2432246c4c5001e0ece170946486ab0b8489b424b819601a210bc07b054e1f2a0bfc0971c7205fc7208f410cdd05fe02e84b901c6003c17080be80db394403683e71c920f7c722801d0986025c71c805d001e05fc725849f091a033c254844f042e4b648b68661049603848b9946522f601d471e82cd1c7e090c7c2424b80ba390413383cd14ae390c0399088842f392c22780971c723934307862518ed05fe03683e9004e025c71c800f02fe38d48e6855902824b8c1e783551c8505fe03683df07ce1edc251908080db5ae403680d38cf238f2036ce51042e01b472584c3012e38e400780d302fe0b3416894651c8105feb5c8661098610bc29585591c6a06440d58e43019e3e145fb8e3f02fe38da10bc0971c72130c21785591c6a064429596b90cc2029c72880d3069a473a0d5c35127ee505a069c24b04a238ec83a8e4080db025c71c84c3085e156471a81910a565ae4330805d001e038c7a08e4306a202fc09582e70f2e38fc8768c62801f034c6db80971c72003c72781b5279d003e0698db7012e38e40078e3503624f3a007c00f1c9612b40698db7012e38e406784f11c8e01b471e80bb042e06b472182d906a206ac3308435257e14ac724807d2219085e0368e3d01a636dc10b82d11c8241d471d81c71c6e003c72580971c72182c25684f11c8e063405d834d2392091c3cb879921da1fa41108661086a4afc2958e490b3a175210bce3700f24b9c0078e4b095a033c0368e3d031a0d3488240d381a6003c72581a588ba3942069c00f1c96034c2568e4f036a390c0d4920081a7003c72580cf042e034c71c81a51b6e0ecc72181b11c6a06b471b806d1c7a0d348e4879707a643b472090751c76071c12382208767034c90041ab80da38f40078e4b019e06ac0c682d909e2391c1a88925110e14ac1218f108357003c72580cf09e2391c0368e3d017601f403c809f1c9238dc1f381ab035a38d472189250a5610ba0d2c00f1c96033c0368e3d034a01e400080091c6e06ac0d68e351c86506c91341a5801e392c067821700da38f40c68e5104ae45e416c8e43036206b471a8e3700de1d9c3c791c881a7003c72580cf00da38f40c683b3034a069c6db8e35292e390a067c0cf01a624d210dc0971c71085e33082171b6e025c71c84f11c8e003c725806d1c7a02ec2188435257e0f7c1f4852b1c92127c03e92fb026e38d46e38e43035a06d471b85af1c9e167463a42178cc213c4723806d1c7a063405d821708624afc1ef8e491c8a01f401a825322c9085e0368e3d05b2086c10b8e430a62396a278c06d1c7a13c471a81b11c860b640078e4b034a38e406985811b6e1114255858904a61d6a2c4c06d2a7e38f22c0c4f11c6a05340078e4b09e238d40d28e390366393c3058e4d0c4611042978137192113c60078e4b095601b471e818d09e238e406985810a72393c0da81af1c8638dc97382d906a23b5a2c0c00f1c9613c471c80d30956160472181ad1c6e2fdc0368e3d05a239042c08e43001e392c2788e390956034c60e8db700da38f483a8e3b048e0d343c54581801e392c2788e390956034c0368e3d05b254fc49244f1801e392c255806d1c7a0ecc0d181a9034e36dc71b8e4f1c86033c29c886e801f01b471e8e5104aa16042c48e41001e36dc0368e3d09e238d40d88e43272241d471d44f189e2003c6db87b7812e048c0ad44f18b021624720800f1b6e01b471e80bb015a41d471d9391038e390c0d88e35069a08843e786611c8e10d437a858b09e116060078db7012e38e40368e3d0f6e425c2c08e35239238dc0d693ce8b0306c4721800f0b0236da337c3d11c851626007809b1b6d098617782768137025c6fd400f9ca201b471e8257001e032c71c81a50346069c71a8e371c860d44529914f0f2e425c00290ed0eda446c3309416801f003c0368e3d04ae063404d8e470cc6112c58e82d91c860984298d0f300dd026e04d8e4900fa01b471e82570b12393c007818d017602cc2988e4d0f8245748b080671c8a38ec016800523b60f7c83487330a861984337870d11064e34acc82d51c824c2471f47c180fa01b471e87670ed61e3c98c8e43036206b471a91c91c6d14c60368e3d04ae1624727845f00de))))) (q (q (q (ReplayFast.packedGroup 6 0x38dc08080ff002a198490b8e471ca2094443787b9043d088e2cc84891c9105ae04f80af01fa38dc00f819b0332393c8448e42813f220c00f800f02d602fc06085811c86027c71e805901fa38dc03c810101fe005401385db04461aa426c8e490f7e0d743fa870d0d6e0f2471f8347027a072c8bf87b3225e4484403911f0512059c237435d801e16041ae8e428f7f003c07f81010b02390c11184d91c92198490b87bf1c8d136635a835d0e19088e2ed8883003e003c0b580bf01821604721809f1c7a040407f80fd002a009cb5e86e50cc2485c3758e471ca21efc724886d0906122c27391891c960d1c255844309b2465c11147bf9106007c007816b017e030404f8e3d01fa38dc00a84af0f7e063c71c809725ea43943ad8db68f7f37cc58e45db9106007c007816b017e03042c08e43013e38f402c80fd1c6e01e408080ff002a03b401380250e961d543ab870d1c9e066c3df8e490962167405487850f0e43fc41490ed10124df42ed83830a5611bc1518e3f236a45fa237c6a90c7211bc21983dd1c8d220e0b5809f1c7a219c72847bf8d6a21b21aec75506ba0f220b5c16b0f4b1314723416b813e38f43c584a700b203f471b8079002a03b426384c11c9e39240cd859d07ba02a43c390ff101205aa2cdcf6b1c82094c6f58db68b03027c71e805901fa38dc03c801501da00940cc878b0f4a43fc2cd84a7098a131c26087871c8e393c72488090b3a4df41ee83870b0211ba2cdc7a521fe1e2c07e8e370332027c71e8079020203fc00a8025001e166c33092171c8e3944433886f1c7e4e243df86a90d72393c72484b30b3a3e62437c199002a03b401381cb070e3e14881816d095e1ecc2cc8e4922421224354828890cf003c12882571c8251946db47bfa7121adc35c870d0b5a220a2cdc01f001e02fc3d290ff0f1603f471b8199013e38f408080ff01da009c01287f510de166c72488672712423c71f85992de1166e013886f104a391c3c580fd1c6e01e400a8199013e38f402c80ff0202007c00780bf0fea1e1c40487a521fe03b401283dd0f7e4e2471f83870b3605b23dfc059001e1aa4237859911061c3435b87be91071d4c2ad860490df1e2c07e8e3700f200540cc809f1c7a016401380ff0202007c00780bf0fea1e1c40487a521fe03b40128e4f10de39242ce937d070e38fc9c486b70d521c3423783dd1c8e1574219486f9c6e219c436c5a90911219e02c86a90d721efe3df8e3e8feb1fd472784b30962391c7248531886614c46e847f5801e209472384ab1c961fd42578e488feb1fd427384e92b7e4dcc360870d0ab6180a412c55908651e963c580fd1c6e066404f8e3d00b201e408080ff002a009c05487a51c9e209425584a91c8e39242ac92172959209601380ff020203f471b819900f2005404f8e3d00b21e2c054801f001e129c05f87a51c9e392c97a897b101738e41e88e408feb1b8c37386b50f9f1d4c38647a58966391c90b91fe8f17007c00780c1019e02fc25d8e4a8b031aa49c48e3e813f04c404f446d8ce619ec386409f820203fc01280998142090200ac025059a00542368241013238d407f810101410266166801f001e027c012801508da090436980bf0da208e42c08e47014603b404c8073024f003c9e981271c9e14ac29986031c9a18546ed4099859a007c007809f004a005423682410da602fc728823904861b4433085811c8e029c04c802700321e6484b87fd0eda1a9c2218423211a109c00383dd07b2393c295806b1c9239143028db70b3e168c94484112b364e9a353ce4b01d2038c7208db708965e02236c5811c8e027c00a80a701da003c1a3832b08da198433886d10da60284728968b0202143471a86051c9e21ac91b87991c921ff435c908d1c7e110c3c58e4a88db0cac1a385811c8e027c3548015014e028c04c82cd01da009c00c801f004a08ec12187a51c820b3c1698e3f1c861adc35c835906b61c347248e35208604141ee8e370f9e36dc1378e3b24b2503c3c888070d4e104c23692fb1c951f3e09290970eda1f066f6806e8f4b003c99482711c7636dc0ec89591c95175e013802525de19e435a832b2d1610ca2d7c01f01c6461a2c0c015004e19e48ff426b8b5e04b204fc015059a03b4012809f0976131426384c11c96391c7278e4904d609041a391510b0238d429c886b0b5f4264a1e4581804a0054166826b048204041af83591c8654542c0426b813e131472384c11c920f742638e4f0976392c00a80a701da009c00c801f0cc2394422184230fea1e7413583832b324df405081051c6d09ae04f86db0cc2130472484c71c9e13147238015059a03b4012800f054638fc16b8e43079645d41a381eda46e38d204fc015014e026416680270032007c012800f017e027c1518e3f059e0b5c7208e4328ca36dc10d86610ce219e40f68e511c8e38ec86e83472d560d64972826b020a38d400391111c6d086e37183090475027e166801f001e02fc00a802700320094acc809f01420904371823b0dd20c241dc880b1c81028633896fa813f009c00f80192b320e0c00a82cd01da009400781010a1a04142848e35091238dc724809f0cc219e472380a110da46c472740a1874642ac1cf409f84821ba41dc93892a81005671e82d905aa390c71f83911c7a0b44720800f059a0054a328db705b2) (q (ReplayFast.packedGroup 6 0x7c012800f01fe049c050821d098e090405f8347225a0674721875726fe0b8cb0e416d848601ba093c0991c9e03fc0548e37020a040c04f8e35002a03b401281271b6e025c71c8191014208741118240824f002c723809f1c6a14cc726852b024e026472780ff002a03b4012828902da0d560c8819d1c720b6c72142e382ea0f1a16dc4c70eae4c7a144c00b1c8e111404c8e4f015238dc013800f00fa00047248069097e168c24087710bfa122c408860709ad05b602b91050f0e1df41a387fd000e09043308854824f026472780ff015238dc0058e47013e38d402b8015003e003c7259239097238e405f819101c636dc093852b0a66393430985fd0b46392403e88050ece1a9c72841278132393c0548e370016391c04f8e35002a03b488487f700fa10fc7248e450b46418207fc01f001e030406780bf0972392a04cc0a91c6e0414081802502da38f407f82e9024e0d1c04c412782da38f407f82e9013e38d40cf800b1c8e14e40548e37020a040c00a80ed004a21ac3cc87fd0f1644b403d807d001a38fc7248429073a1984a2782410d760d6c38640ff803e003c0938e430016391c076809f1c6a03fc435910b02da38f40cf853900ae0054896920d1c7e0b8c10e416d82da390404f8e35033e002c7238539002a03b4170878b221208760548e37004e009403d807d1c7e0874724416d813e38d40cf800b1c8e14e400a80ed1c0605b46db80971c724424012807b00fa38fc724828905471ae4bc44289815238dc1ce866e82db380c0b6421d89821ae41518175091105b604f8e35002a067c3da40fda4962bcc21440a98016391c04f8e35002a01e41aa8e411c0602a472784b32d6d02a61448e4306aa390407e801f001e380c16d80bf015238f404f800b1c8e38d43ab816d09560f5c97a8db71c723b5442f416d8512390c3ab83551c8203f400f800f1c060b6c05f809f1c6a065c03c816300ae0054076802700321dfc3ce821d068e0f2c1c1959902da041c2cc85092c3908761aa8e411c060872144c3551c8202a471e809f1c6a0d441444355815238f404f8e35032e005400782e10f160b6ca3287b51b6d0b6e04f8e35032e01e40058e4700ae005425384c1098e12ec3c38e491c9e392c3fe83dd0a724544210428981fa380c0548e3d043a002c723809f1c6a007c00784a7095602fc72580e325ea36dc9df8e3881fb380c0548e3d013e058cb8a8e35032e002c723801501da009c00780bd05da0b9c7218e3f06a20e1c07e821d02da12cc25784ab0b32393c7248e4b09121b6430291350a1244c2054c01f001e02a4093c0c1019e380c72583551c81034e25c86130bf902a603c809f1c6a065c00a805702c6034c09380a9212e03b401282eb04820d1c09241d78eae0d92093c00b1c8e027c71a801f004a003c25384b30956393c72582eb2e6e25ec12080bf0656038c0838db70a1a14240eb961c81a7058c0058e47013e007c012800f01a60ba43c5812704720d1c19581070a1a142410e84a7096602fc72782258eae5872093c2251c96034c174878b013e38d40cb80790016391c02b801501da007c00784bb1ca202fc35380e30ece1e3c40284b3024e1d5c72742258462034c174878b0cc2027c71a819700f2002c7238057002a12ac3c387fd1ca2110c84691891c9d088e1a39104843b027c71a8079032e04a607680152209034e721800b1c8e027c71a801f001e0bac06984a7095602fc72592f501c6466a069c09f05d61e2c71a819700f2015c00a80ed0152425c07f8124801704a4069809f1c6a0d3400541a584ae3942094c027025210c20b5c6eb239504b61ce8e3e8253002c1a3809f1c6a009405e8241069a38f2005c00b0986393c04f8e35094e067c25b8e4b019e03b400a84bd1c9201f4882400b813e38d400a80270032003c21784310a5619840058e4b025236dc04b85af01c638e403a8191048608bc8e78e3c825305ac7208027085e14ac218809f1c6a03b409485471c9e067c09690971c06198400a8dbb01a504a60b58e411c06009c2178e4d0252425c3b68e5108be5e020b5c00b1c96007c007806d81d20d52005c027086219842178015019e002c72785471c9a01b46db81a50252116c7208797212e05ac876876d1c7a01a40028224834b009c217800b1c9e151c7268129212e116c3b681a48017033c01384310cc210bc284852b013e38d400a80ed033e12b48968079001638dc71e810308d9069670197811ca105ae012800f034a0b748b9886902d6392a094c09f1c6a03b429581288437095c72b8886834b027c71a80ed004e069416e82df05b638f47218e3f085e10c4295866118821e5463141a5813e38d400a80ed003e003c05f886928ca03040728e4b1b6e38e40c88125220a425c000876d034905ae2548e490cf2175c10d40ff813e107a07ec7a30f8a1e7c89781cb06a20a14179821c813f0054076802701fa03fc0808e3700f2027c0b582e105da0b9c1758e411c8638fc71e8e03070e01641ae82231c8e209472785311c924df425890f88447027c1708e4105d638f412682ed1c860b9c71f91f3013e0bac71e805901fa38dc1768e4305ce38fc1c381cb05c23904701816b017a01e400a80ed004e1ecc89791210f3a447c144816d095e1aa4111435d813e0bac71e82e71c7e072c1708e411c060bb472180bd01fa) (ReplayFast.packedGroup 6 0x38fc88187bb21f61ff43b38425000e127a07fc06b01aa38f404b80fe8153106403580d51c7a0b4404b8db7049e380c00780a9088a12ac0de8e3f05ce02fc02f8e350442224c0e54221833a095c72141bd81aa38f404b8db700d6093c20c80a9037a390c176822104ae47f471a425785da003c0cb8e37278e02fa110c0d51c7a01ec25580971b6e111403582d1049e380c0e5c055044106f606a8e3d039606f2110c8050f3506f604b8db7088a01ac06a8e3d05a2093c701920b01aa0d2471e40d585d603547258061001e44da06ac06100d6025c6db800f1ca209a422e80bf0442131472380d5098e13041208e4f1c920d1c1ae81bd1c6a09461ac8dfe837b14e4135943d00061ff43b881bc84433944bae8661012e36dc22e806b1c06130472491670ffa1dc4bc0406b9c8201ac72841ed892a13ba0dec445103d033e95f84a28137018c05f406b812e36dc007806b0cc2026c0de8e3d00c20c549948e3b03da391c03680ce83db025c1aa8db6837b01ac00786631c8e0b84aef406b80d6025c6db80631c8e112c475806b00c6018402f94212a7201ac0318061012e36dc723844b1c7a017ca0e8e3481c3433c11d40cf837a392a04fc44b0eb501ae04b8db7001e01b41708e4b017e033c25384c50982131c7238e491c9e459c03e87fb223a43b4035809b1d9e00cc71d93291c7a4c648818e971c85026e04b8db704ae098c71e93291c7501ae007806d1c96025c6db84c11c92131472391670ffa1dc43fd90ed223a01f42638e4f094e117406782e10db6026c71e8677013e4f04035409f812e36dc0058003006a00cc7228e3b21ba07348f6834706ae07b204dc0971b6e003c98c86491daa390a04bc00f00ba025c070809b1c820b8404f86c9017d071eb498e4281c303840e340978442391c72880971c72097471e866304a202bc05880c101c2038c4338e411c960e0c16884ab08860a1c7938b1c84a308847238e5104ba38f433180971c720174007831304a2390403682e105f6392c05f8e490956110c26383dd1c9e108c838887684a338f41108e5100ba003c1288385017e12ec0548e4a870b025c1c28e388627394404b8e3900ba003c375809f1c821bb41ce8e4a813f027c170831284bb027c04b8e3905d62b94996966f10421f3471f801b1c7601d403d82211c8e016c72880c101c2038c7208e4b059e0a9c12e84ab2c21088ea268e34844312340e3c09b1c81027e02e800f013639040e380cf013d071e04d8e4104e638ec1388e3d038e03841218e51012e38e402e800b001e088ca3284a70766028c3db82d905aa392c7218e3f091a0bec26391a31c8e3924727844307ba182c21187f90ff620a48768221068e37242ec85d50e96167489e8e3687673944007809b1c82088ca3284a704e238f412180971c720174036848d098e392c7238e4f0886198c0ca8b1c8447026c111439d897602fc1c2c2ed0cdd0e0e16884ab0886198c26d880f223a44bc8ee42fb89820eca143c0971c72183c78a40a99c8e38f416880cf094e13042638e491c9e4544054953f163902a60ca819f1c7238d404b80a91b6e460ca1e4217832a38e206ac2ef098239242638e4f22a20f7403e81c500b6033c253800b001e08540e681d51c7638fc16782a701aa085c3c2911f22921bb43e2911d050e108421186ab1b9214dc29a8539248a38d41c282fa86bb067c0d0876e86ab131418a435189860c5496c8e4d0986018400782eb06a202fa18ac00f22e607669948e3b01d2392c18a81d928490c5672880e91c96039471c87cd265238ec02a80c104c61174037876b062a38d41ac8e431ca607649068588862b03040748e4b08ba4ca471d826300de1d9c3c780e51c720d1c2a890fd1c7e38dc1e7932d03aa390c181831486a33904032856b015e08fc1e68e4306b20572125c0330182092c0358e3904b6039472042e38016003c29585331c6a0d640a04289849e380c8af421d89b639420b5ce45006a116c127816b11e25e520bfce35033a37f2094d0691c89049e319865c81ff388c6db40a98a5e3bba04cc2dd295e391c11d83d90cc201840078e510132027e0368e4a8133033c25592e4802b0b7c85b400b801e007c013809f1c6a002c72380a91c6e040c0828015094e12cc25784ab1c9e392472585a30912120435a870d0ea641949f28e392c2e0bac17082ed1c7a3904721817f277e36da00ac0a91c6e027c71a801501da007c00780991c9e04a4144821d098e02fc07f8e4b25ea464c71c93211c8103fe14480991c9e087407f8129013e38d400a80ed024e0b8c71c412786a20a2404c8e4f01fe002c723809721ca36dc8c1800b1c8e049c71e90e5003e026472797271c820d4404b8db7283e198404f8e35002a015c094828901fe08748de84c7015238dc013943d0842392400985a3101a12021a8c1271c7a0264727801f06a238e404b97271b6e093c72043518512087404c8e4f01fe04a404f8e35002a03b4171c19122110a261448129024e38f404f8e35002a03b417682e71c8638fc0ce835123090a2670182228253026472781291c0603fc111c2e11c8104a60058e47013e38d42998e4d0a5602647278355013e38d40938e3d069a027c71a801501da04a410e9104825304a403d82e71c7d04a604f81291c69049e17580991c9e02a471b81050206027c71a801501da))) (q (ReplayFast.packedGroup 6 0x36dc02a8007018200048714013812e36dc01a806880030044721800d1c6a01ec00080091c7e004c71d81cf013e420c034409f800e02bc04b8db70486093c11c8e3c80d3001c060809700ce36da009ce43012e36dc004800d1c6a067400380c1069602a2008ce43002638f400880691c8a002c03d8e3f03aa01f472480070156592c71d8009068e003471a819d0182025c6db809f1c8202a609290f32ee1027e0068007012e03940ab4069802200240008347001a38d40ce80070182025c6db809f1c8203a47258451265601a204fc0110012003471a819d000e027c97a83d11c71027e1a3800d1c6a432404b8db70ece099409440118022001c72592f501d2202a008c00d1c6a067404b8db7068e00448898e4080d707348f64011800e025c6db800d1c6a0d1c0ec82310021004e006821506c100360358139001a01ac00380971b6e004c71e81d90e6602a2009c007001a03940358097013e004c3f98007001a03a4725806b0a56025c6db8445095654fc21340a980261fcc003800d01d2392c035852b015e025c6db81d921ba198471d8033015205a42aa8e4722e24bc2054c007012e36dc00681d90cc203a472580e500d614ac121923b013f05842a78e468027001c00680e91c9601ac06080971b6e1d9c0098e3d03b21ccc04f8e4d0a9e151472390cf088a02a40b691448153001c00680e51c72004c71e8359279d027e0358007012e36dc00680131c7a0764399876701d2392c06080ab0016116c12592311c76391486e81cd06ae47b2009c767012e36dc1298007001a03a4725806b0182025c6db91c11c9a153c723844500dd0036035800d1c8e153c72680971b6e027c22d80131c95027e035800d1c8e1564727854f1c9a025c6db8e41013e38f4144880f0026392c25686090439004e720800701ce37ea006ce41013e38f416880971b6e093c035852b01521d9c3f990fb001a54fc10f80130849003605487671c82027c71e82d100d614ac04b8db708923934a9f854b001a393a054c0971b6e390404f8e3d049e001c06087c0813f01ac09c809f1c8e15542ae90cf25dd027e03581391c82001c06080af012e36dc04f87672ee238ec0e6823904861f0204fc7f300d604e4720852b012e36dc04f8e4f096602a416795911c7d02a604b8007015e0034330823e801b12cc3f980070182025c6db8055084e10a4222800d25ea085c402409f80d614ac00380af012e002c2a9855b2446433c97a90e5048212ac330842680d7002c00781410152390403582511c7901ae0358e472a7e02a472082d1012e36dc127806b1c8e002c00781411ca6001c060809e815301ac723800b001e05047298347000e030404b8db701d2392c22280a91c860d6471e825300de1d9c87d953f247902a60358e470016003c0a08e53068e02a471e953f000e030404b8db705b2039471c819301d2392c222821b1ca102a600380971b6e002c007814103b219849c390f11c9101ae005800f0282394c00380b1012e36dc035814b23b602a407583db25b902a6005800f0282001c06080b10156025c6db80e9220e390482e8fa522fa0b4c31d8735038e38f2035c007012e01ac97a816080d7001c04b80a900d63902054c0971b6e393422d84c90016003c0a08e53000e030405882ef01d60704132806f0ee2204410e86091c9e180c3ab8dfe80d703940b04007800e391c26280071c8e025c6db80d51c7a05fc0358e35033a390c007806325d238fc07e876721f64822035c0a9000e391c031806b01aa38f404b8db7049e002c0078141068e03f43b390fb22fe50bc71f40fd815203f472580071c8e025c6db806b01aa38f412781291b8502a607e8e4b000e391c03180971b6e01ac06a8e3d049e380c00781bd1c864ba471f80a90cc2440c87d876702d6153c278416b81aa38f400780071c8e018c0de8e4325d238fc0548c95017d02a60de8e4302fe03f472580071c8e025c6db806b01aa38f40548e35033e393c2a38e4d0bfe05aa054c0fd1c9602a40038e4701aa38f403580971b6e153c2ac8e4d1c9e116c3048289101e08720dec17f000e391c0ce81a1044505fe0bf8e3f000e391c031800f285e001c3d2417f81fa392c05480071c8e01ac06a8e3d05a2025c6db824f1c06015403d8f85223e19843b5812923523912094c03508a2207a07ec0a9000e391c031806b01aa38f416880971b6e093c7018055001e12dc72880bf05ce38fc03d80fd223e3e143b58661246604a207ec0071c8e018c25b800f017e0bb407e40ff832238e207ece43096e003c0ce81a1032638d47278e39239a156483e86170d8e180a054c0fd1c9e01ac06a8e3d05a2380c04b8db7049e02a40bf8e43000e391c031908881fb01ac06a8e3d05a2380c04b8db7049e02a40bf8e43000e391c031800f095a12c47258e4905da443a054c0071c8e018c04b8db700d6035471e824f1c06002c0078e530282153c2ac8e4d1c9e12b42588e4b1c923944887845f2f02468417387671c8647ec71f40078016003c05480a501fe001c2958e53028102a606a8e3d2a7e025c6db806b049e0b44701809f813e3942003c0ff00be02a425784b31c92001c72740a980d6035471e82d1012e36dc1278e032a7e03f2003c0a91c9612e404b8db7001e443c003843f279a3b64276400780d6035471e80971b6e093c72882e70cc6) (q (ReplayFast.packedGroup 6 0x127e993846f07ee2982246c04f23bd11be9fe9326884f012c8ef4425a2524d7a211c72d0eb110868d28758883f0a0cad143db81f6530a1ecc577083a551486543d7823a149438585010a0658041a243cb8d5e1f8c1c443b3863e5b94b05439daf5e1f0a1c7c0f702f10e1602394368707483c219437d94d21a6c65e435d86f62e621aac50d0a16416a1a8c73304624334b3281392dde1c2c38485630aca5a4426181b5085a02fcb5582df00e2087413a4335ab0a543a18acb7d16e90c4e1d5903d0eca0f52171cd6f1b2d095612a8788800b0014a0182e30d321a346cc42e3a8060b8c6d2425397a20db45a542478f12094c1238df485c71914a01963085b7029434c955c85b300a416ac2e705350b4e3208096852706bc99b85fa8513009400c820c850f579c326426ba4b201448fb426989fa1404b864263826a0c9ca4c425d8d8a479a12dc4070a4d095e18f81190689094627e928f2f46148c08d8115085a59dc663424f863e4a042c583a12f8e0f1a110d395043b0134021815c842f0e841e341cb863e57e20c2c711030a35c438881cb06f62e3a0e5c7110e2635ec38b8c090e2a352c48b831f0272162c0e595f9038208d4338815b2b8e044c10b421b87425a4210bc1190055072e18f81390b1657e494086792112159a0c2c21b042e1b1c0e58221043a061417b8b05074a093a0c2c71717fe0ee462b83a90df61bc442c88610fbe1fbc1c583d5030a279210ec21d0436085c36381cb044235ac37c825104ae1bc442c884d0d5e0e8462b8283074a2c1212bc3a505ee2c12128c21704422e0c38a8d410e2e2ffc1be96a1152d093e1bd8b8284971324311422385ee5cac3f686f084431b6c36e87150e2e1c3c110824b0eae088c733861901ce4bdc005422397e224141df822284971d648fc85ed120a088eb0b8ce10b862772110c2210bce1d5c38b871517e21c3c1bd837f16e61f7454542218db61b7438787590c3618840d381c10e2a162c48280be842f1c4c6b487130e2a085a10dc7150e2608840e586c70435088634f8c9f0d3e1c54647934118fe087e2e089a6843b1c5438986d1043735a410bcd45268234542e089e883b316fc67341cb91ba35b20e3c06105d6546a0dec4bf261900260048e891cea0a9c74041a58b92358a0d0cd450b9a35a20c9cd6d1a8e36020bfc7030e160d920b6cce508a2389a0b5c077059e0aa43e541698cfe18a49a3412d8d9a5f1405f406b80c201aa094c2d51f090496074907a81ff058c1c385ad08ce4d2a07ec31b03d20e3c141942d030e0cea06ac4fd2f4d02a61419798814f20d43159339066a2192052c6990ca5028e0da8602813f0a4c35e409da6a20ffc04cc02b0c820a6404bc47b0d7901be04780af01ba429c14e4069989217049454035ab5a5522016c49d0027467c25140118c5e3992007c1fb274d003625681a11009002e1769310801300247dd82ab1f19002615682a91f11001e17086f50621001697593032602332a001c6df0dce130435e4001801a38d404b8ddb0002001c04b8db701ca390416882d31c7a390c002800904b6000c71d40058002001c0728e4105a6390c1678e3f05a238f405380a3001a38d404b8db7000a391c00587672d6a14ac17185391c9a0b6c727400b800e4bd404b8db701ca39040028e47088a0304037400580020b4c72182cf1c7e0b4471e80a70146001c06080b1012e36dc0058679209e0d4c1ad95d90a5647a4b5a87668003003471a80070182025c6db8001014a003c00292f4801f003471a80972335001696a80051c8e025c6db84ad1c9e19e41a84005801a38d4003809709564bd48cd4003800e02bc0e6824304761cd405580971b6e002c1a991ed04ca391404c8e408003001c05580971b6e002c00080051c7a000c121800906a60d6c132825f1c8238ec0e6806b01323912004c243012e36dc86f80128007003471a800301fe001c97a800300221dc44088001001e002472080c1012e36dc72886ed08ba1eb426d40038002001471e800f001239040068e35000e030404b8db700aa438c0168003006a00cc8828e451c760d1c054400f801601ec03c8e3f262e38da002c59b0002003471a8007015e003c0348005032e067c71b8e4f00221d9c87d91890eae0d1c1e3917f02590046003800d1c6a064471c92f5033e393c06080971b6e48c40378e4521ca116c72391c71c9900160088e410b36003471a8007018202c404b8db700aa201488f90e327721d9c89780050a5601bc10f841d0cc21ef2034c00d1c6a001c06080971b6e01ec03c809d1c7e38dc9ed90f48023003471a80070182025c6db80e51c7206443da4009801a38d400380e51c7206440748e4b018202c404b8db700aa20148718767000600d403791091c8a111429591db1c8d00060068e35000e030404b8db71c8606740008e3d034a474a000c00d1c6a025c6db8007000239040728e390022390c06090dd1c7600cc034887f00ce00248414069812e36dc86e80139c76098c72840018022025c6db800104b6093c04f8e3b039a38f2000c0070182025c6db800d1c6a390c0ce800123a638f2000c011001a38d4721819d012e36dc02a800701820004402876700263914034802d006638ec054c1cd000e02bc05580971b6e002c120866100565b341ef8e491c8e1d7c7284069801a38d4721819d012e) (ReplayFast.packedGroup 6 0xd841188b05945e00c41bc837f2ab12bce28285a7074648b4a7986390a9a008c0d6867906c12b4e28283a3245a158c99783a515a6161cbf588c495cb3eb44288fc295a714142d3932f074a0cd42dc8020835706740d54ac9a9b6584a010d32f074a52fc010949495170eb41d5899094d317c4a06872f0eb221bc4494a538b8254ba51ac023216a05da50ed4c7175d27961bd8b5692e72aa41bc8b9e92b30deca7e486f8a0a17c4a06886f0b4e130491692f32535158691285dd0ac124d62ee9528924b0db41ba8b36922f14142f8940d0e5e4db2486c46d06cd2416939944f06c1221e2829335110e1fac1ce87b9257d224e0d6842080432eec1d187f90a0a0e942c388870a46158401081ef0932224a478cbbb07461fe428283a511e252542c39335110e07bc291839d004212642b088938be6224c16581d505165ce413a48f197760e8c3fc83a5110e14143dc84310fd523aebb19766918b2aeca80489385fa0c0c05f48878b0e4cd442e8807120e3c32441cd930376284a2b0c505258e48b42b0487fa6e6169a43bd691038521be28285f1281a1cbc3ac94e1035a008a2a5c54b26b521b6b6f85dd243e1882435c6330cb24adc9a94869a8ce2e722a5c54b245a4b1a433cbb71771217e5a1837b19752176b6f85dd299921560b1927e904b0eb4b9f481f900e149240cd3ef243e188a408c3b1227d203e1d890ba901b1c5c3888bfc9017587c3918c2e901335bc6c14807822a55c2402c1c302ad1fee0989554818b063c062478581ce1e122edc67f0bb51636221858c8ff311dcbf247f780f65e923e0c7070f81020e0cc80828c1f03a430741858c0e06123fac2bf2179001e07480068fe71d5cbbe47ed83a65d923f5c5872f451f8e16f96528fbb1cccba947d780c252023e9c74b2c711efe39d87be8f9b13f4bce47cb81ba5f223c9c05d1799091612287928f8b0cacb4a47c18a1656f23dfc71129cd1ef639b96488f7717dc94847b9865255f23dbc69929b91ed66478ca70b9a327a3d9c6bd098a50ba3d6d4bd29d11e9602687ea818b031470047a385ba4c3a3cfc1972ef51e7602583e1093210420f6c4b503d91e6e2d1908e8f1f0b9c35c92548f171c0ca0c416d82da33942248441087638720b6c16d0f1611542268e248f17404c22d8e1a82db05b480a47878e021c241c14771872645323b6c11d26691bf627386f68df708ec99486370cb117fe2ff94e28df308d40ef45ff8df617fc5d586f90e4a1c9c36f46fb8bfe41245d540f5aeda03d429245ff8ee217fc3b68b7a8bff0dd4595873b0cc6164437e86fb118a179427e83510bfe5e8a3b6c6fd175a1bec2e386f9168e56742bb92a88bff17fc29146ff898e181237ec6fb0bc21db45c446fb8f1e1be45d486fd175a1bec5ad87870dfe2dec2c5861b09ba1e2c5d196670e32529c2d7478ba0ee2eac1ba8b2b2a5a04e482986628dff1bf437f94a7175a1c6c3c3878f0df216bc5d447878df24b44ace8baa8dff1e2c37e8bad0df21c6c9fa8bab0f3a21c4825879b0b9e2e243c389730f2a1bfa3cdcbad06fe1d443cd8a348f3b1bf45d6871b0df22ea45a3857729551e6e5d68ba907520eb459a94f117461abc56445538b22154a3cad2c31ed249b23c7c4c90f1725cc30d85910dfd1e260d6817a8dfb1bf43c3c5910ee11bf637e861b0c3e39a446287858976002a37ed44b0eb21bf45d5477f801647e22a9d33d09fa154c291477d886640a23b8cb6b0b8225ca3b7c04b234d1be637d86f916b51dae8e2884e8df325cc37c86ff8b822daa37cc6f92ac11bf639894448df31be42718b5b0df7170c4b946f98dfe2eac2e388c5098e1bf42b586fb175a1c446ec92a9111620648ac876b0bc617a40da8b8916f613ec29d84190df228d41ba8b2b0e6a37ba3b5c6f70ed6422a37dc6fd0ad61bfc5d585c7118a17842f385ed0d8e499c5c48b7b174613ec37d868f0dee0c2451a46fd918a1bf23b6c5b712e51bee37d90c3168d1dae18486628dff42e43a4858f16d616fc37f8b5a8ecf18a495946ff8c26231437f86f70bc217b4933876581b611c23afc6290d0619923adc08b08e11c8634882191f691bfe26391588dfb166c31246fba6aa2eb42f3942916f505b60b690228df31a945a346bb89fe54648df46b79cd213bc30d46af85ee1a1c42e949c8d57189486b81588d4f103433bc41300961282337c64d0fae1512331d48906f60dfc51a4649965a0db41bd8c2a8c3b2cc4afd460f89765952305c7330ac9182636b80be8bfb49ec16545db8c525274ba393b48bb3527c9af45d78d7a0b9c37345afa67e1bba2cdd7270ded166603d90f68b131864880407f80fe375c72a458189fe4cf42c185dd244a0f847b4861d0ac115761f989b3138e1014501869526bd1566923940a8aa7186cad7861e8aa318c4ab44261842a09822a7c68b0e41151618d833a8a6f0d941b382e901c114d618f8fe08a6704e486c821d2cee5ba2298c5f126b914be2f8850524f913c656992c91605136e0f488350fa61bf432644d9812e1c1c94444d7875a44fa12ad19d0d79091e12a8246897b1a0c20e902a895b18a438f86fe895713fc23d97b10a4d127e23d97b080df18cc04b812726a2073c02482bf00dd11be0bb817d035e169a156c46f093e29c203fc07f1bae3bb41568efa8953483c21744a7804a00a4add92750825)))) (q (q (ReplayFast.packedGroup 6 0x27bc2d989d887cf0dec4b3857d12c507260e4837b0b6e2d8c2be8b3e839316dc0e443dd92920be450941c99a32042c5c6403f874600bc2b5805507ba179c0e483a5007e031216fc3a322962b4a062c2df06560b3201fc3a3005e15ac02a83dd0bce07242f28139038203140ae8429059a04e439b870b0aca1c240ae83a3039200840bd80bf007e00741f387b300ea2414121822d1d5e3b0c75191691d7d10a60e083a3005e15ac02a85e70392179409c932f017e0b341428709007e0f7c216865700090f761d18055027200bc2b592f72e9a0b321aecb8d0b6e25da17fc027003a0482142c73705090b7e09c815b1436010409042cda50257e4174835d078d066eb5c93a480cf4e9c31884032cae1e92017c3a30b160154017921100ce066c0e4c1390e6e018403180b50aca0f1c38593c8833701542c5802f0c36189490885e50382019c0cd80c502721cdc0ae926b03920a162b2817f05d21e2a0e4c139007e007403a822d03570bb41b0403f82720e8c07c821d007e5ae411b83610fc62b4a0cdc1390e6e07042c587cd24063c343f583df017e03e6b3b83dc818b0e8cb3f83a5018a1f8c1e3927305d257e419588f728160b2a062c139074a5c0cb32966b0fae23dca0587a30595019e2c58021074a0e8c95787ad00ce03140b294528193210c4b040c5924a2c641bd8bbc81872a2c3c040678b160e8c02a91a5004205ec79d80670586030a033c58b0746008402a817b234a3cec0338e63058e030e1e68f3480cf162c1d18055234a00840bd8f3b1e5a0e9401792af1e8e525412187ad0c4a14ac06480390b6652fc99e814f0286377c7708067069606749c7402f8746008402a858b074a031401792af0356162c09c80c31cce057c0ad914b00824a5c1958120818704e48ea92f70ace5c5c25b9312805f00bc1d1802100aa05ec2c586070a563cd4061834702723b841e683d31e763ca40e091d525ee3d242b3974d033e57e4249812b05d23d143cc83c709621fa48a140c38b16015401783a3004205ec79a83cd234a3cea02ac58b2f8d00be2c5802f027203149578021085100be16f802f0b1603e43a192f71cd2181c010852b054a159c25b849303360ae416382c30baa0b3417e82ff0186015486b84a30d6d030e3d5900480ab058c771859d0fee0724142879f1e3e39646ea80c300a90a163c8879922421fa4142855b201917562c58567096e4bdc05f42df805e162c07c874325ee187c7348607004214ac1d191a1234a159c842952d096e124c9ac86bd03360b7c91786f520a6526a0cdcfed1fce066c781402f8b1603e43a192f70c3e39a41d1802f2342159c2ea877f85da0f1a2eac4b70efd16767e68efd0337066c2ce402f8b1603e430f8607004214ac0178d5305820f342ea47f79f3e3bcc2cec59d09624ef43cf47ab9f963e7478d81c9164e1e7a2ead00d200a3efc0cd859d09621754413882922161fdc3cf8e1502923c2a017c58b01f21d0c97b861f1cd2058c30380210a560a941e6900d033600bc78585670f3e124c3cc90050fd2156e2ce84b10ba900be747814302923acc70a8265005d155e0f781f90055124e88783e721421b549024083830e020a02ac0790b3a12c4af88bf700aa375207cc6170bca17a4062858b01f10cc685288f281f300841d292af0662056c0af805d0082038c090802701f202fc1ee8429874a06aa1eec73721d6124a198c3a5255e008409c81aba97e16cc3d640c58b1600841d283a309fa4cf42a99203022a17a43e580c500be04e42ad976121a2201c3d29323059625ec17e9494818b162c90185530c2e4cf49f785e9022a4d0427e852b02be435c12180c51dc23ca40c883dd0aae41a433083311e5e06ac1a68f3b132e473a1eec7eb07860f3c79d40c58b16480c99e85532682185c830815f21ae434407187cb0bca17a42e3811509fa14ac0628e6d1cb23a743cf87990ffa1eac3f58e990786187425783dd08523a3cb2c83d128b63a1c8b98e788f57090c295855720d219841988e79035647444cb8e8e818b162c90190d704864cf402e90610aa6185c2f48115268213f4303852b10ba155c8348661066203141a8896c818b1e7c3cb910b21da1eac0628f512f1e47447b18997859a0f1a198d0cf08da08c4198485da1a2162c90185530c2e4d0427e86070a5646043f58705078625b43cf879922161ff43d580c51eea3d8c7b8885d07ba50f4214861d2cb21a347be496d87863c2c1e78ee6921b030c998485d895e3dc490b9068873b1a54509435da4221e1475340218042162c1d180212dbe48b42ee92250a0a158c42e861b0ace1ccc1f3906302b90086486851107460d7439b932f0a0a0e9419a9335073a00841d285bb118924361ae8737265e0e9448685b9297d24361d2932f06ba1cdc19a435d86ba2c72478c5bd29d625da443c98f0f7228221aec3a3074a0dec1ae8a532aa62d943fc888716490d761bd835d0f860e8c1d28a532aa616f44b387f9110e00821aec3a302c624342e393ef163a0d741d183a512da16f42e0837b265e0e94aa988f116c925b6596896d132e37148918824965b16e41bd89670b0e4ab21aecb1d074629a41d294090b7a0d72595ca150b7a365a58ed32f2aae23c40344af398ba16f44ce4ad3a4e60b2a486c50515a60e8c916935b0ad2158c99783a515e6243401181ad11e2) (q (ReplayFast.packedGroup 6 0x3c2088a0300325464bb397e908ce284c34a934c85bf0b7c50744998c5618bc501800f14110b7e05389c7074a25dc1d1899d113a00844f184b105be282438f80ff093213fc25bc5b513dd126639884b10a4a1c344038637238503fe317831b142a0eb49a583cb0e9e11a444489ef0fbe13fc07f882485bf0e8c118873506c60d9c09881350aae126416f96912485126636d849889631c2c194881e89331cd4118836306ce0efc1de8131017e155c181846380e609d2053c293113a0e944bb802113c60db41bc898f12921644053870f0e3e1c6c5048a150462157436d84b1080e0ffcb3b8363077e0ef405f96172f7d029e14983a50b2225dc1bc894906da263c2318a030746267418d889d0042278c24c8a13014e283c2ae8a090c5219fc2b983ff096e26cc2198833083a40a4416875d276a14b427d8a15205617844f745738a4614a42808503100e155c148963e8abb08c439a86390f8a15cc29185290e1614042ae88068ae7101c1ff9677005615762ab829103bd029e149846314060e944bb83791292164424c8a1306da263c24583a3133a0c6c44e802113c61aa431580a704621cd4258840707fe1574b3b883306ce1d7427a87fa89634b0c29185290e0e1c2c2808503100e53642ab82c103bd029e3158a09014e2104a3f89b2814f282433f8835014e12dcac54499860a4ac2231c293074a25dc1bc89490b2207ec230d7a70e0e4a12149c89d2aae0a4cbea846103f64a149e18635100d11861d2950a85270e944bb94e52aea00844f183a3133a27ec230889109ae28544298831107a280caab84ff05260ea41d5898f0e621d642fb8463141e58cc23385ad245a008c95d8a3488c712ac36086d109610a4eaab83a30ff213fc44e83a512ee118c916836d131e1cc424c8407052659dc507836706ca11ec93e822d035a1824bd8808b00e6055c8ea84a089331fe427f85270baa1e02149c9b32aae122c1f9855d26be284c34182931411118eaab83a30ff213fc245889d0b5216b494495e30b8e17dc2338a0f249e0a042b984630932157416583051425118eaab83a30ff213fc23189fb113a4b0c293856b0c221324252880702a60b1c0458275044e02fa2b9c1e103de4bf41f988070a4d1186501955713f60e944bb83a3133a0c6c01089e30fca11845098293141226cc38f8629083a1a0c2b989ef09fe1e64b9f945302c6175494483f3141e18349af47999412280c4ce83a907560eb44c78a150e621b043ac8a0f0bee1d7c51a88410b5a2134be945738ae613ec2e488628c1b107438f8833105a1d7a230c7e50fb2555c4fd889d074626741d289770042278cab984ff0ff21184330878104b6149c306973f06da514c0b188872cee1fec2d681072d991e0644e897706da221c40344618ff2280c4ce8a090cfe1e041f984b7136620ec2b984d308c11e0627f889d12ee4b0c293810906da15144c78153100e0784379c22904f517f6195918c88c727ec1d289770746227423185fd1406555c1498a1306da0f4c4c786f3023604549f5957509fe1fe4b5546f3891622744d9869509a616c437989ef10b213fc3fc883504b6149c2ae96ab0c72283a306c89d07520eac4c782312cee1fecbde4293874a25dca7285fd140627ec44e802113c60c1436386f7142a1afc36486cb09ce1c6c2e68a0f017e18ac9ab957308ce13fc14985a68bfb0e944bb855b801e5392231c3a512ee28241b68379079e263c4a495750042278c4d9841d13f615cc0dc83a512ee22741d1899d09fe555c2ad8a030d0617541f985fd141e11ec94497b102c648b40ab973f00ca1f843ff84628bfb1a0c2b9935f10761834230c80308c1175627f889d2586149c2559615028e5ec450783290452119c9a583670e6228522adc3a30ab51676148864103bd156e20297d52c2912de37584b194120fcc2028a03000a4c72017c5b7171500861ae802f004255d4017802121a2273a249c2c10592197495c86bc87cf16dc64f43dd89fa4cd42c387eb100e0f7c291435d805e00841d282cd86f6558a142c0df23c107ae3d781ea805f00bc9a18021074a0a141b6835c850b0dd401740c583f60c1432f94ed24b21bdc3e585fc805f0e940178021268603120bfcb230b6e2582062c7ad0b6e0322033c72f0bce1d64753803f834e1082017c3a3007e0a14363967f005e15ac0bf8067018a04e4a96861702b504fe2f4813e818b00bc2b583a300aa1c2c166406780ce00fc14286c702fe13a427184e10e6e0e941c2813900aa0314385850928160b7c05f823706d503160bf83a500ce0154017856b07460314a964067807e0a140bf84e30e6e00bc2b584fd0f9a4cf49018f0d02724604033911882ff00bc2b582850746186c90885e90efe04e4b32867902fd0a1609c828507cd03168ea80c4850b015414282eb07b90f9e02a8737005e15ac1d1828507ce179c248c77f06c10a1639b802f0ad6159c2b285e7092105fe39b856502fe0a141e34491874610a63bf817e87bb00bc2b58737007e0f9c2f385e9078a0e8c1e3842907ba1892214c4e901350f9e30d85630a0e48121e2c4b707890f76017856b02fe12442f485e50382026a01fc02f0ad600fc90185530fd60f7c2f28431007e1fac017856b24060f7c99e81150e6e3c343e684fd0f7200aa0e4d50907b900fe017803f074a008499781c907ce) (ReplayFast.packedGroup 6 0x1f24b70426784ce58bca008cb90d4a2a9a133c26719965e145594267a7fe500434b8a6684734e9c209420f8b7216c468a4105990a16cc651402380ba010c0e6826f00ea08e405780b11042008c339820f07be59dc4fd842e80470734021826f047201d405788210ce2008c08283a104cd060621e818084cf010c03a805d063e1cd443189250e1a410c07180b101ae5a44368820f26d2481a107c0430181072680f9029087240b2082c05d008607341378075047202bc410867100460c7c4fd873510c620ac060c6572729008e1378043039a08e4964826f0046021e043837b2d49021e5a5803786fe2892011c05d00860734137823900ea02bc4108671041e20b401b82090746008a01bc4032aed008e0e6826f01ae41d4021807501c602bc4108209041e20b416f805d04721cd43388b25054a25ec1a38285004600dc0438e9f1e3a48d47bd4087854a0d1c04383d30ff9021e0e68f551046099c34f83cd150e16cc7b08b1d153500de021820f04120a941a38075018202b40579075050a035c08281c91dd23dcc73780ef006e0d4c043877722164f4c9bc8f7f21ce3d9a1a9c48b091e043c7bb410580860824152820f068e41d414280d7020a072622186ed104e3bfa082c347020a48d41e98e88820b0f4c7824023839a09bc06b9075008601d407180af1042082410782df12f60a14011816303920d4c0a981051d760f4c764435380ba010c0e6826f047201d405788210e6a19c483a882d164a083c104897b050a056c59385d51efa445c1e78353201d0726021807501c641d414281c902a63fa41e98f7883933ae41e98ec6820b110c6df81c91d89008e0e6826f008601d407180af104220b411c87350ce2008c02e911723da1c342ea81051645008e021807501c602b402e967700460bfc5914b2788861bb47f14b239d563abc2218eac92f7017402181cd04de08e403a856b015e208439a8671050a2c8c4168b25041e2c9c88b897a964f15acb3b832b02b65c2ca054b2586ae04e4431882a964715ac39a80e300ba0c7c4fd870d20ee410c3128d02963b0d4c43148279fc63d4c7418153104d2c6629c899e95a7167c25f96c495174144431838e93df28544f785cf13c5291e7ad8e8903063cda521c7370aca4e9438589fa94830bcc17c8b14901b1c54406492f85f20bdc4974a1ba086149a4fdd5c72e35267e4cf837506e62a4a4cfca4306fe2fea4cbc37f148125ee2ea815a92db060c4a449258e6a221a482c17b020d221e18f836490c71c3442ec50d0a1600aa421c84318320dfc523484386ea0dcc554483190620dcc1bf898e906324cc1ba8948905b010c10786312ea120a61f696e4904f48d476246ed8dda208e1338ab306f641022bdc5710af62a3240fc1a70385200e55982f714411ff678092351d091fde12f93e681f703eca0541a98c4a06a430d47e98a3e421a3f1c7590c3e1e1430d47d7a81623cc32e40eb80e6070407547d1999606761bd8b4883330dec5c94197ace638ca0c7c18f032e06440ce8f22831f1f440c781991dc91f4676f8edc8f9705e41cf47b3a0ae084c1b147af89825d021cdc1ad0736008a3d5cc7919ae0fec67a40c381862a2c4cf479f9732173c5ba479998a636223c0c5cb0b9232723aec63f0c82201a308c6810e265f8a306c34f24d9067e1a68f828337066c8424059832a067c774405780ae016477c423980ea02bc11c4609869a3c3a2eac05d00825eda2b9c1710be64b1a2adc5c30b7e268a296c5050ac512660f49674892753bc2e085bf138d043623e85df0b5503c601b80c7055203c40c3810c8527138c146c6f70942036c07f428785e6079414340ff89424f8c24e40a79366124c50480ff14060a34053862b0d7e283a053c0ff1406029c4ec83fb092628241468293138e00844f184f7074a25dc1d1899d063601a4271849921de1c6c3638a14893303fc501828d0d3a1bdc1828948892703fc501802113c6029c4ec84f7074a25dc1d1899d06361c7c314875d106626cc34192b281ff0e944bb80ff05190b7e9d382c30ded0a3614989c70042278c053828d0e1e1c7c38d8723141228544c782df0db6276444e85b313de17843ac82ed077e585c9bb80be85bf029c624428d814e01a405389d9051a0a462d989ee851b284c4d9802113c6029c4ec84f7074a25dc1d1899d06360a34501869507f60b7c8778629141226cc34a8293138e189c3158a0f08f6025c16086d10942285426485ae851b0a4c4e380a7074a25dc44e852d0c4e0a34507849929c90a36a3583a30ff2124c23d809709420a44146802b2c2e14340b892888a5b00844f180a713b226cc27b83a512ee0e8c4ce831b10462114509947f0ab62822149c0a70b7e276207fc0c529c9029e07f8293250e029c27f84b7896e271a07fc3a512ee539405389c70b6a03fa16fc3ab0a5a263a07fc29313de4d244f784ff01fe0a4c44e83a3133a0e944bb802113c60424027836d131e14b416f87d10a8a078408a976707c25b34b3b855d85221904b7f452d87520eb450a84b18e6217843ac42dfa256412c27f973f02c62bac9f88a150b8e1c6c3a840ff874a25dca7580a7138e0e8c07f80270a020f84bb384b681ff029c4e384b705be147450780a7052603fc2f0951f0b4d03fe4d9851d07e6029c4e383a3133a0e944bb802113c6285438d80ff1412))) (q (ReplayFast.packedGroup 6 0x210210fc01f0bce47e42c583bb24ce13a40e08622833f087c460821f033e5cec64583a12f95087e466819f122e170410f89630bc253dc476491ba90632ea48cc5e124f9245e1d0819e922716cc2df8c74920f178457596470b55067e48988db033e156c4d189070b7a3202489c8db033e156c48388cc92231b1c6554907803e1784b98952a92071cc433b454b8e5e152c48b419fa73a067a47fc6290e3e586a26dc51909b523ee90e85aa833f067c47ccc8b11c717044d9419f833e32242e089b0833f067c46fc8c1119b17042dc89a8918332042de89a2833f236c3088693033e237c47188c10ad619dc39888cc91c7178438787130e2a1d646428c7d07521b44282936f190d23063a088790ec6571446048df91b6237c2b585710cee1cc439783751785237e46d819f0ab618442e088df0bc21c3c38987150eb20ea44d686d1135e355c4d248df8b82237c1ba897c91bf007c2f087310eb20bb41df96172e4a237c36d926a91bf007c39885e10eb20bb41df96170d261d04439883511be0fcc98e89ac91bf429c3718473243a578a461c5e111bd156e461855a91bf19dc35b8703159d156e2ad8c709183230457348c38b8216fc4d04611990617044d5419f833e30cc46d88f903731c942ca8676833f30dc46d81b9187e30cc4618c31033e23e400f87310d9a178427186112a561d641f986cf077e492425248cf863e12a2308c6770d8e1b042b58c390c2230ea0dccc3f11c630f461f88df1866236c4678375176606e447cc5b9186906e600f87310bc21d641d282ed07520efc56e82232c2e06e4b9248ed86da25f23adc01f09c617b4360875b24cd23a62e089ac91cf03fc473808e81b3138ca94862508e203648d380ff11cf007484748e386f62cca1a9c3532671237e61b86931879236e10f8c7f0b6e268a46cd25d2c65087e2d9821e91af0dec59f48d583c20d12468c37b16890d4e1a9883c919f230c61848cd86ea2f02465c0252bb9231e36b96c4918716fc61948c186f60e9459d48bf8b8616dc63a406f917e1c0c03748bf88f618cc35e8399251122f61ff8407013122ee04484a0917313fc8eb88b7873216b204ec01f013a101c9a848b3812e18e48e548aba526169a451d27d0e0e229a037c01f0c66228c03748a788f6025cbba85aa9147025c2048299072a218a1fecc8b07fa32ea450c5e10e0e1ad42d34099803e10449448175013122761bd8b4291332254386489786f617fa44ac01f233920b627f85e10b2239a4567852324da186c3ca84950d8213ba33bc01f0bc21f8a1e7c1c12e490d2e00f81f12c0218fc43143498386505218bc5e10c3d067e5d98375187d02de33b90a6816b0ffc29140b381d245ca055c62f28fd018e0cf8eeb1de10186aae865280bf10fc7b7405da5264a6a01ac70b0a4d007e02f806106ea00d405b805d003e16442c380aa80c302dc02f801f016a02cc46c88ed07420f0446f83ab06920d2c225882c80bf235c00f405d803e235c00f805f00ba057408e8061016e2282030c375006b225c2e088ce803f02dc031806100be0f3ca1f878b003e00d418b8919120e159218bc05d00be02dc463815f02ba01841b083a912f622f42bb88952cfe232ca9d8316912b225402f80610f164e849108aeb0b6e22fa01ac01f00be018405b943f0f1601741bd815d02be22649d0803524422bac44e85b71225226602e801f00be02dc1bd815f03720de44558061287e0d841d4967f125654ec491931500c2017444887ef07aa0bbc13e401f80be018405b943f06c20ea41e7801f2cfe54ec1938367120e22641bd8591114323fc2e0889c913315ac46588c7062f230c346904c803f02dc1e78063003e231c1bf831712321fac47c947511750c5e05b88c72742018402f873106ce0c5c2b5897b114222dc02f806106c20ea4473834700c60174b54827b04fa230c9eb93090d1a432c7e48f191f6a21cc8b1891a803f02dc1bd80350b2223fc44c806100be4e843c580b3003e05dc57548998b66244a01ac0b706f6018c48c87eb11f200d21e7c8ed06f622e205bc0b71e2e24421a4c06300c2017c25e40b7816a02cc9ce83c900c6018402f83cf016e0d24416834b089612f67d48f088697018402f805d1bf20d346e6434980c6018402f805d11820d2c1a48dcb08963bda05bc0b501664e741e480b700c2017446a84bd11460de41238df72db222ca25ed39d2eb61d24997859512050f3e05b88cd11d20db41b988b92eb6229a05bc0b70e92164c2ca88e2816f1d243a287270e5202dc2c9859511f502de9ce80b700c61a0c4ca83cf1182236c468841d1ee64c7c25e85950b9a22624cac063105a400c20e88d092f7017c030878b00c65bbc94e85e72cfd24469fa932f12312306030805f10930d2c1a48ef8905b018402f86098c123eb2055c0b30156017c02e81c31182057a34ec6290cfe192a07ec833107a44ac3e487d901f91a4627f90468d0b20b43428d9b0d3a330a342c6910d0a32ea416ca6715521a0c557458d8b1a38b44889024904f1af4173977690470fe416d458da76216347144821880a4f123fec175074d1e7e06f81550f4214a23bdd58f2925147eb2b851f0f491dde31b81cd0cb117e61df85f887230e44a2746ed932a34742e089f28ce7162c3bd45d598da1a5461f448f90923684a6a8dae885f2e043cf8b8286a7) (q (ReplayFast.packedGroup 6 0x9a45b344198d261b1c1bd8ac917425f3c39d8231083225bc5a088d70d322e125a0c6cb0d92324411886bf0f822d042f18c7d12f52d062d385a9069e5322134c2310e6a31d4134496f86f62b244b78b410d322e424b7c5bd12c61a644b74b6796761a645b34ba1969a1a645d04c6389fe318a648c2310e6a37bc1b084c5026a1b2c05f8c7d971e31060398e60959308c439a8c75188126ae0da80be8d271cec002873b04ce2b244d586930d3208c439d81cb0fa12b2639d80050e76099c1bd89ab0e7608c439a8c751592310618f8bc71881223e07b817c883313ec39a8c7d0b9e1c2420c426984d25cb4291811b17165c341ef96a88a772374b2044198e225aa420c853b111e3762647c1c10015321e2f387e2990317749a749ab8e7626ac0024c49822e00aa4d5c9ab140231242db8d72989326ac39d826704621f0463f8b9c9357312434f873b04ce26ac64085b71941320611887c10d3e1cec42f8c7f8e6a08c463a8bc7076531f62e784fb06c60d9c1d481230a7931de2e085b313cd31d6195971898e3140c0354c63aa3246ba5bbc37b16ed315e1bd896e98a721741d94c498e760012620cb8b2d52483cb864c3b826200aa5cec37b17392f1e0fe825697372cb44fd4b8986f62e6a51ec37506fe28f24d3c3db2ad126862838b88917f22fc4d089a6934b25f44d28bc704a530de23d9790978f25f45e8837314ce2f0447c497d86ea2f1c1ba825306fe28f44be8bc18b220f5a4bec97d0b822f0261ac583240514b62ee852c9863119c9124bc38f6a172c2e78c909767171ca954bad850651ba59fc7df22752c969558580946b04749a449b5991a17044da49a3964a268a0cfc6d30daa02fa030c0611a22067a48dc1ad27e109462de89aa80c30184128819f1236269665885bd1365018603089a5146a0dec5a085bd178528d61d08060934b09440cf891b8b222334488c6cf025923362f6874280c30184466837b12c616f45a048cd833e01842c88c3706f62cfc4b1406180c22eb44668375033e094408e876d0b7a16dc5e38c91193e1b049468715255a32b40f0856b2bea1a0448848cd833e047448d8c4906fe1cc418f928d14c207f40f88a1b16f604c4bb18367146a008c0ab4061833e04744d5833304a20dd41bf8c4112fa24dc2b58587251a26940f081fd03e21c5450d88cd07e601825d6c251033e0e9408e859126925cb429487030e16140c36080d9238626a65bd834491a71a3c65a43e7906a4ce2128c9a920fe2eb43e88bad1352067c1f38c310b7a16dc129873104a2235c33b88d31961235e46b8ca491a7094c5d988d298632eb442f43e797860f9a5d6c3a107cf26a483f89a9033e30c40cf89a906ea0dfc1bd8c41186a0f9c1298251033e26a461a837b175a30ea1f3c11d255a16f41f34c41926e25f44b1831f023a31041a24c35986e0dfc1bd8c3506ea2cfc08e85250b6e2f14281850114ba2c9c9464b3f8b6e2cfa61ac93707ae258a618c9b3186a30dc6184c499976217c48d837f023a4a345308c4183fa07c461ec9170a4909461289324986f13fc9568aeb0bc25332469c69306f6234a5e1c9b306f60e844b149a18b6a26824d4c19f0b26067c2c38bc30ad630dc4d48c351877067c61b89a906ea0dec5e3873111a6099c0028ac904d208c408e831f2dca0d9c9468131164d234e2de85b719222d0464f8715023a13fc3a0928d0a4e21cc0f088d29873047494649a9936626a44d2945506ea0dfc1bd87150e8225f449b896310e61cc408e928d063e16c441a81e103fa07c44d3864d0c4e218a61bc9ab0b7a32a261ac5bd196130c62db8ca4978f25f42de8bc6983b041c5fec25b00552f164be85b717892fde5fb85c30b7a31da5fbc9a90b7626822a5c5f10a952f6617e8303017d2f36bb7862097731884bb78420946b052c0a8928d063e221c1b3909d034e07345dc80e7094a128428e840700d64e54083823102f611ec51a48c1815e41e2129c8c104a52f0e2c8819e977316440e14bb78bda1d625d9c37b175b56945a04bab958649b2134c70704d12ea613b946504f5298e34d868114c52c964d985711349024e06d8092850f18a40408286803f007c592451f803e147a50dc01f14352e8e00f94309733007ca2e4a43803e290a545c01f1515218e00f886290bb007c42e47e3803e1f8a4fdc01f13f51d7600f875c8ef7007c3bd43dd803e0f723d2c01f0f491e8e00f87a28aaf007c2ab4807803e201a07cc01f01f11fee00f87fa8a67007c2994785803e1e122cdc01f0b352e3e00f936084ab007c12a43d7803e0f5a128c01f04a10d5600f8354837b007c0de44a7803e129a1edc01f07b52e2e00f93ea9713007cb064351803e0d425c1c01f2ebd2e0600f96a68767007c1d9412d803e04b212ec01f04b92df600f910e96f7007c8f64b75803e592a036c01f00d9002e00f800a96e7007cb554b6b803e49ba5b2c01f2ef12d6e00f95ce96af007cba74b47803e499a5a1c01f2d992cd600f96dc8a6b007c29a4b33803e5a02598c01f2c2d2cb600f9676964f007cb004b23803e566258ec01f196d2c6e00f927495cf007c8bd4add803e4c4a512c01f22ed26be00f9248932b007c928497b803e4222495c01f2115248e00f905a817f007c05f402b803e00aa48bc01f208523b600f9044919b1a0436389ac91830dec58d43bb909a) (ReplayFast.packedGroup 6 0x220632f865908162daa40fcb6b16f6195a24dc7011a950e460158b6b04df100432b41f5924618d429a40fb8cbe100458d404d8e7600dc44088210b2e01342008409165a07d4a98802b02620e4407d815d02b601cc13794430f16041a07dc391093641d437b8037009a102420081f5072220845968b57289203ec24a85ad139d126e39d8037009a1024410840103ea22042cb9531005604c40af849b0dee207cb82449b83ea00dc1c8873b110220842cb804d08121004a98802b0262057c20c96352f862cb45ab944901f6340c24a91d50aaa16b40d39705093626d424a85ad0e76340c2cb8bc31fda0f34806449b9c5e0dec2174391806e0134204840103ea54c40158131165a2d5c39d88811042165c20c86590e025c0c63a8d4104e2496441086f70e76340c2cb849b07220b2c7398b090d1a2ae2584cb090b722bf26a0c27f02be207e184881e83eb00dc026840108122cb420c88812c6a1cec41085971a8219546ab8131026a248c01587d703ea1ddc6b1873b0b2e058446090b70aaa35ae6fb884b2d45355e5968d411aa6355c08989229aaf354c410855929da35ac0af8cad1aad35ae460823b06c20e8cb294d418cb22c6c38387011a81358e86b8d57a0ea1bda6a9c15d050a056a6a5c36706ca1ddcb5f404d8e76220401b88210b2e197c32b87090e020134a5095b516d631d4098822d0046057c1b2815d2272069c6a2c5550949013620c80370cae1c043848707009a2dac6a0c1310a6d013620c8881006e47dc32f873b1042165c021804d043a058409a95f3038534762aa86f690435c2c20288210cae18dc4034881806e220468ac58701a9220601b8419027222040cd86570802102468a953123fe290a68acb2d19ca00da0cdc6350335220601b84190e6e1cec440840108122cb468a95312bf200ac11692810a1247fcb3096f5098e5af4319877a9a2b00dc440840108122cb420c8ce5ad821ddcafc488182721cdc20c80370e76195c8fb87070e1218d41b291ff2cc2131cb5e455589ce137c05f441988321cec01b884f274e155400fc0510c621cd467280510c621cd4add840f0b2e0f7c9cb80231102007c0ae460b816202ec0e14555806e213c9d3805108021cd4318841929a608d40158b2d0e7610142cb80232cae218c415815c88331cd401b8631109e4e9c028813908325c2c27e858724ee2cd459695d7036a4a0220cc13908321cec01b8555109e4e9c02895bb081e4a4c3ee842d29ea08dc30596612dea4a6467ac35d04113396b858bb7a9a608d434d4555909e4e9c0288401165a18c439a92e12cd601ac2aa836691a71cc41df8bb68c232d1c5c7825189d21bda01bcce50c220944469803717821cec5c4868d10bd339601b88d304a2184434c8681178223425b4c5bf138127fe1bd8b688c2333944ff868d0c2127fe01b8ce513fe17046934ce58d3200dc34088e91909335e2718af9052532f61df85f70eb132de36785f90d9a1bf65c786fd017d32a6859966a84a332dc6548cbd0d1a32dc1284ca9997a1a346544cc797ee03fa65eccb7006e36142de89fe997336142dc8d2696f30dec5bc4cb7806e1a0434c8cab0d321a0401b85bd135932d6014801d04191e663cc8d6694c74fc425f8ca291a700dc3dbc7b714c61edc4698a60995b056c0af804120cd329e0ab87a10a4d3296952976b27e1328e27f97b0993f1b2c05f4c718b7216fc5374bf7815a574a52ec4ff0e191a6e48b8b728d27052c1b3467194f215d453e437d826a0d82134c2890a1d08861da83b7017d085e285850d0906487c2d5403784d21cd43498037063e31c4110811d074a4a3414486bb0d8e1b2c35f8217014246ac035850100925364676869917ed088663880370ce21cd434986c70d92088405186030366221a110c2690ce231c401b831f0d261b1c36587350d92233c10b80a10d7e1cec2cb869b07420dfc11091170a160df4813901d087a24dc2db8a5c844308d439a8c9f124a0884b29969104ae560264fc31f026204d4916802b0a1e02fc12b85ab00d60124a658482842f0c7c39a836306ce06c410b4c71806e0c7c39a8693193e328c363811d0b223294b96928d18e214a2651c037193e1a4c3638269194a0c7c1bf86bf074a02847d882931945329618f873506c6086c4bd4c9f806e0c7c39a8693193e04742c8972d251a14a45a0850323862dea624c11f1891327e01b8c9f0d261b2c3648269063e1cd46508365191e54ac1bf8ca38ab61a6453885bf14fd328609a814b1461327e3498e690d921b2c3a180be992b3244649c5250a460ffc4034c918a02245c40384070a512d9e31e8b669907180c0d785ac96cf1c1c31d88070a490df61be8bc30d4a1a646a18a9c946349a405f4427893a109c250469b96ce28c434d8a5b992615c46414a3194b615c452c46718d261b1c01b831f0d96072c11a867113f604e494c811904ae0e8402196f286fb0df43528c90806f09a41bf837b006e1a645184c918d322aaa63ec6a72f211d963b292b0974319e42b349cd8b8616d44e64ac98f9a2b225c8d79b0a492d9e35286990afa29fa134c693083209a25a0c4e32a52166c94149138afa244a564c4112405155638385552d5125be3d2852691af0144adc441984621cd409c8b832cca54ec03886c70d9609ecb29804d02ad09a61bd896f15925f3c20c856b0ae2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54c4100802a803f00542bd8015003e236c53980370c621cd4b8586fa94e700dc27e85830f9a15ec291863108062dca46dc01511b615ea532c1510c35236e01b86310e6a299432c81f7063e081c4318a730d3e236a539c37f002a251c2e08a8494d7058486b862494cb005452bc37b2b4125be53585c3127522062df8938803f005400f857a90ef05143c547778c6a18dc624468f9a6216e46c5467186f62e922bdc57b0e764eac532868f198115ee352869f0d1a2ab224dc57b0ce1013663a8922803f00dc318804d29da195c00f835dae16126a00fc73b06ba00dc31886590cae1ddc200801e8eef1cec1ae8597006e18c40268659040a53b439a877686bb0d74026477780562cb44da46fba9a608d424d86568c03213c01b4507ab6e1a9434f8c711509126e318840b0d35013601b86310e6a4e9c32b8051093602c405d91e10a0e082418f91170099141e39a8777098a4e5a24dc037274e18c432b873b0df6007c0288601004e141c24d460180a22cb42078b352502180493b46fb806e4e9c318865700a21cd439d840508022cb409d94d30b2e08d44da802a827700dc9d386310cae0144200813b0a122dca09dc0370c62195c9d3805108022cb409c873500561ddc1b3404d924604c408983a1110e21dc0ab4015806e013400a813b027f04fcb8594ed0acb245c2acc8072e5904ee00a8037009a04ec2b282df0df61e1c47285588f0f131c9324559827e5c2ca98802b0dee0c24aa18559017d0b7e09f9531122e5c2c16f4565809a04ecaa186f7002a42dcb4141d18bc6188209fc01908160744440413b806e0054b85804d09c613a4270813f2a625c1c4728917165a00ac2b286c5017e0e9c09d816f100e041a2b2c037009a005409f84e311ca5c2cb839531122e0b7c01585652e591cfe2db85c319cd1596270878309d203dc2b29541074d159611083a685bf18c45b9413f809a138c01b8015027e159416f85c314ae1a3c63c42df926e1a3c4d642799672170c4b141d1ae16195c383870112dd04fe27084e92e161cd442793a70c62014436580bf176e13f42c1813e802b00dc00a80c5006e013400a82df0df609e439f86f706124ca40e886c31f0e0974110837c83a300dc026801505be1bec39f95430dd2131c260929303a11cfe01b804d002a0b7c37d827911ca13a4270873f23ee3e1c12e8331044204d41b0802308611cfe39f87868f7b156c34697ee8f0f00dc026801505be1bec13c878709c25af4374822d06c209f40a681491ead1e1e2708037040223949948273171e1e1c32b83310ed51e1e384870116d604ec1b34279806e013400a82df0df6197c92c9709008a1e1c37b827909c25bda3c3c0370cb2013400a82df0df64964949878722b24dcc26381d18b4e07423c3c037002a0c04184865f009a0b7c37d9709008a239419884e1017e1dae09a84308df754c495882932e22335c18484c10722496412e81ff0ab30e9c09d82212e090b7e39a884f0c6208c43b584011ac6534a00ac04d002a00dc02e8559006e4a4ca768735109e4e9c31897ab214a0cc402886cb0f0e4adc1ef94f5272e008c36482df0dee13a43de80bf2ece20ac218c1bf02ad0b7e758803680bb4ac4271805d05be13048ac82c324b10b7e27182c70941017627182de802b00dc00a804d00ba10c42ac45658d4a1a344a185c314e515662ad86a50d1a5fbc4a14015806e013402e843116824ac466b829305c24964361847b0df641d42b28015068615622b2c1350c0a328200ac361002a055a218c84f274e0144218802707c6126e1d990d88863213c9d380510c621cd4a698787165a08d4958829310c61afc36482c5284d017609c805c83a3156c4dd868d2a99017601b804d1ad6126c8d4805d24b207446ab81f483a3496439b81d11a950176218915919ae179402e44318e6e138c27092930aca184c94d843120d249e26b5c737274e1b2c6b1842d0a0e53d486c8569063e5bd494b4d63a74e1ef437b82c50d7e213c02886310d921e1c59a924105251ef631886cb0d92138c27492930f0e02fc21687bc9aaf18ccb354601836a18026a0c65904ae297a672c6c30ef12c6e09e85368937126c32b43b7826a0edc1b04b09aca60d8252fc49b02622daa4dac13106ce008cb2b815c91cb54c418f81ff20da19641a2863518925cf22b2d2930336159432b83df0f0d039e39b9030809b039c01b804d0f4a212e1bd9552900b0f7c32b47a5863e2d5a3c3c65723ca196220cc51d0e19039e01b80e72e1610643c3831f023a0e84946892303ee59bc2818131020e0d840d6877e8f0f10640e1d6ed0d4a1a3447241a7aba24312073c04d006e4a4c20c873b100a069c0988139026a070c38086350c6e2dac3c380e7040e095a073d2931096197c3d2879301cd212eb9e804501cd070e0d3873b006e10640269293100a19640e1820307423e1cb6441c3827200dc32b96352b76196409a96d125260cc4073828520ea47647ab40e782c223040e1823b01ce03946b541a78e7600dc20c804d2526201424d86570cb256ec85280511aa6502c207820307be26d41b08d6302be00540d38df70386039c4258a5f0b7229624dac23b004623040af48058b2e04e4672849b06520cac193831f0cae19643eb805117360f7cb3089b52cca5a440da91e1100926d611d80231182055a24dc7090935) (q (ReplayFast.packedGroup 6 0x27b654289ec8d0f00545e58687179d2a163468125002a28fe1bd83751651049609289ed802a196a4e2c503124526d64da89c50b6a27b24dac5c30b6e33a21cdc5e10735049600a86a50d3e04944da8699182e5d6451f477b8c621ccc27e85830f9a480c201877a91bb2374616439b87361d62525c6312e2528fe34f81250e76005432449b5802a26d24b2c5e90aa5049609280151496003cbd58a22926737c49d48e1b089e38923d4c58709fa02d40b7c807266904960928a4b109e4e9cb85840b02de1ea40fb85648f530054511970b109e102ca9885648ce325942da896a86e3170c2db8bd482df28fc1d08a4b0c620494b89816f06e2554a0b7ca4b0c62049451f97130d4a005449986c9024a5c2c427840b27324e9c37d9531100e245c0b786cb014219c405f416f82de1ea251fca4b024a18c4b8993a70d4a00541d381ff06ea24ce49985c3147d29ce2e18bd6949704945258a8514e526fe4f385b5137d2a1634c86a50b2228d45e08b4114e216d454c4a73802a1a6452bc37514a726242de8c0a9497005434c946c936b0dd452549a78b8216fc4e24125824a4e9c4d380150e7652fc0ff8a3d0d4a57fa4d6c5c10b7224fa4d3c125274e269c0ff873b002a170441849a78e7600542e08375019123a62dc833491cb0dec590482b8b82551a40fc85d02e216b23d2c5770afa3412092c12506ea005409d465b8e762692262cbc90afa2f920facb8b134d04ee5f285c11311049600a80378e761a644d2401f839a08ea00ac0370276007c00a81252e1608040f989170e621bec59681f4824b04ec01b801f274e1e9400a81250e625c1c32d970b2a622cb440f891703eb201c098870d06ca041c32a882a8277007c01b84c5027607d418f81f7040e245c970857a90ff07dcb37482ba54a0efc1dc817a8fbb1b3c46985910259106632a8418898b007c01b865f08164e9c52f8658803f131401b87a5003d1f4638385e110fd18060588310803f131400a801f03ae180409241d791a6075a1abc2e104f9007e01b8015098a180439d801f0b2e0d5c092468f860601cc13f43578e62196c100835716d604c463a97032652008c37b878502bd0d5e32d82010d9a54c439886570fa21f741c88b7b06ae1a3c1df93050eb11f7619589b48fa3196c10086cd2a621cc4431832b07220d5c65e868f8d9a2d1c338cb8f2b610d5e994802306ae1bdc880815e8cb71b3436787310cb2379c38480bf0c230efc7cd420f8f8a083a300c015098a00dc3988231003e070c30044c5827615ec00a86d1098a00540fa8037003e4e9c18f92e106aa1cc4af087310db6233c9cb831f25c20d5410381f70dba18c44698657252620ac59884a1135e58a41b244c5827613142bd4521a3ae141e36b8480898b00dc0fa831f002a18c400f87310e76195c2cb81c3274e26d4035410182020d920fac13b14ad070e318939707be534a09dc13b0386005401b86c70e6207dcb378207063e207c013804c838700dc00a86c71a8204ee00a86c70385007e01b801f264a13f4318813a827b294ca9a8966803f04f400f803703ea0dec3d28670827b007c01b81f506f600542fc8cb703ae04f4472929323524a742f88b5486d71cc41b5978a83eb04e4290801503ea00dc39884c51a9600dc32a85350652141a290c1f5006e0b7e16f865883eb0dec00a80370c621b1cb3595a103ea4e9a1b5c2eb06d5075e366861081cf1424073413d8e62195cada87090c6a2dac8ff813d03ae5232283c05119e9131632b82df8c6e1c24b60413b8f720d7432b401f806e18c4b35801f04621f7437d865b0472011413d401f803e005439881058b16321a00fc0150d8e04ec2834015898a041400f8015006e148416f86708a4307fc946906d11ca148423046718d1e1a1cacf44c58ce2131434f8687020a007c01b87d1080a100cb878c790d3e1a1c2e189ac8fa300dc00f8105098a1a1c34f8821109e31e42dd865f195608040f98591122e148a338c105003e00dc46d9324898b00543388105003e0b7c01b4105806e007c26281050fa21a1c34f87a516891f4601b8015003e131408287d10d1a1e945a447d18f4a2e92262c7d1098a1a7c343810519091f4626281050d0e1a7c4744105803e00dc39a8231272e18c408288052e19131626287d1006e47dc00f8633020a1cd4118939707be5c32262c4c50fa119c619986708fa30ccc00a86708e7b21742d344c5803e005401b873504624e5cb90971f098a02fc170873504624e5c3188c7504ee083e40286fa820b00dc00f820f02091a3e5d2868d169115ce91294f31901083e39b863324b247dc6ab97a92a621bec5ba8b7b07c60c9c4134105803e00dc08281f3040204e446d820f0b16066c521865707be2e6a107c015006e007c46d820f0d0e1a7c65585b91909083e347868d195e16e464441258ce21a1c34f88d0820b007c01b810511ca4a3408980fa820b007c01b95310cb218d446d81392e06066c2c587d10056197c39b8709240e049410786870d3e0412107c015006e007c46d820f0d1a5794657420f841e362a092c73d002a00dc09c801f11b619640cd858b0e1257e41168627177615cc9ae80bf0b8e01cc13f812501b6128433884670d0e1a7c6629357197d1f4632f8071009e09fc0ab860b15b919c639d87d10d1a19c246dc63104621f74b3593a70df7) (ReplayFast.packedGroup 6 0x2eb689991390f6250523b2c76512552e0e137892301f52d5627f952527e12d4e2018b328b0316041b842dd85ba09021b8c3712ea92cfe48b828f27151dde942877727852b6e3858be4833718c40cd47b78e5e321a3adc5e10eb51a163db868490171c54405439b8e0a0e6a3f4c4e3094919ce2f4867287c70f8c3f447f780661fda137c63504dd2b36280960687b31cdc5c1416b818e05aa122c68d07b100e601c8244894f006c2534aad8aee5f9a51fca3f2c41298e18f96c081571c7c0554a0d8b6e2d4a4f0c58b23f2179c8d281b12e9925f639d897d06ea15f42bb8bde93af4084815843f1c6527568018e19087e3fea4adcca3090602ec9628a6287cf0e941f3480d85fa09da1cdc70b07362baa38bd117009e105229dc0bb19490f9ebac853b07ce1b1c4ea453b87420f9c092873b0d8e14ec5e0897d12b615ac2c5880d156e1d0495888730d922e3c38b92a9037e2eca4adcb41156d237620885288a7729241f386c7023a1db45399567024a20343a08873106a0dd4529853b0c771c2c2818501164e0d1229dc5272c0e2f941f9973306890f9e31d831f0e6a08c463a95f907ce2754bda87b311ba14ec0308be1134e28044eb85c10b6e305468b48dd97c22eda31dc3e7024a18ec5aa88dd13c21d0443987df074258642e0895a93c32ab4b0c48dd97820e845aa812511ba1d0443987df12b616f460748dd823a15ac95689e08c770f9c092873b07421db431d88dd141a2694b0c85b30afa301460b87412dbe5e7c4398163184a36c459f8c688c771db431d4aad8ae22eea506c58b00cd275e09289d72f3e2832500cd2b0b82280231dcc0f0b72586220bc63b2b910f9e1f389d5082d27f60a2827493ab1cd4118831f06c60d9c0d883a10efd13164fe8c9d0ae2323220bc3e70e76269420b84c48f7b34842de89d4898b0e8426281250f7a15dc2be8bf32acd27f62bb857d1a1d131640684c51bba27f45e0837517de5f8461449fd824a1d0443c876306ea304caca8ada898b15dc2be95671782343a20bc73b134a0f9c0928bf50742131420b87bda09a4be417b8acc882f0e840928ddd0f7a0dd420b8c28898b2f241d0857d0f7a1c441ba84c5176a2b445f487f3875a2eb23decbc906ea2fba20bcbbf15b616cc1418c091862105a38bc8351bba2f5c38b8f9117dd1c5e38b87df17963774bf08bd68a175f742d885b713f90f9e092872d0f7a0c7c11883630772084c1de83bf18161b6c5e0823118ea0c7c1b3836318fe02fc606850b03821fcc7348621028e1324598928d0dde270c4dd8aad03c20f9c42c4c1b8ad615dc2be8677139616dc6804c0b8f7a0c7c396823106c60ee41098c751816273ca898c158ff230365e3823118fe2c9c9c5802a98171ef45f0c11d251a07c45e3891718fd2b5618f82312bf11ef61d087bc93cf16c42de89e68f7b1cb40928ad517820dd440089810bc2266c3ac8421099206b437785ab10b2119c3ef884d2c661ef24c0c9810b8216cc4c2498197c216dc4c04bf386ea2f045ef4ad5820a0dd452480612ace047456a92a507e6294c5f197e717e616f44c14ad5823a0494aaf896f17c62b54bef82f706a60784600c34517f31c2cb038be4931326242db8c00820b1cb40828bf58eda292256ac94d0b7a2b525f2c3231892096c5994be3981a16f44c54bdd875a41325ebcd390b8228425eac98b0b822fa24cdc5e12e4a00fe01f87588f7b266c3de4a29945233c25b4c22b16d1277e6a685bd13bd2f4e4cc85bd18b52f3e3968862979734e462893bb16012f2608e933c8c47179c311499b8b8251ca4adc98d141a256c9dd899a97770dd45fc49bf937e170c6334b69851e077a5a7c72d0ced2b8e2db8cd0950326042b8898293eb2a042dc85c113e92a0668f85bd13a529c654097ef16d126f653889bd12cd29c62e08b4e938729c44ea85bf138529c62e085c319b1269e4d38ae293f325042e18a7093c327844fc85b71ad927862ba85bd13c12ede5db89d70b7a348a5dbc5b90b8227e25cdd26123f12d5638a871717f12b8e66d85c313ad1b9625d86e48d031a0457147999a861e625a4c1730b592ce61a785aa95c72b8c60d423f847e09f2594c5f724d9062675281891b823c8256ec31d247d27b64f68aac8f7b312c5f28d2927762bea2e5c7130f7906860d085cb291d2ade1ba8686955b33544e84a81afde274a505ca0b0b8234d2370c27f04fa0bac3704a7da1ae197a1d5c0f30b7e2f741d58c448acf06d40d8856694e70dd44b7c96f0b7a29ca4e4ca7d13b616fc4e44a7d8b82170c66f4a4986ea20ae4158be30b7a260249cc5bd0b7624e24f6c5c119a523b6ae088ec935b15ac0d4497f8b8651424b7c97f0b76261a440c21d04211a961bd8ab68d0f1a1c5e985c313011a1e2e085bf12fd196e4b785c1110100c64d6803114f9049632d86a5024a0dd434346a58d3e196c3468125002a0dd460f465b802a196c4f683a50d491ef638a871717e91a963de89ed155a5c2c35281ff2e0e54c45998c4906891a9634686a5024a005452447bd8d1a049454087bd16d2274a540c68d0d321a944f6812515ba32e454097112a620e441928b56950326b45404add8d1a1a94092801519ae4ac43668a49171e17b40df952a955b1a3434c8125002a2a661ba8c148aa717742a94a858b6a16ec6b44a4986ea29223d5c3f70f55))) (q (ReplayFast.packedGroup 6 0x3ca148c2911a3216dc4ec4bb58b161582247d2fd091d03ce07983ad075e2ed216ec27f05ba09ea60fc85d2ecd305e16a86bc87ef0fdc1fd8cf6982b0fe41fd8cdc89a340cc2684c1380e659e21c5c5c72a460e2a154cfc31fb20aa4749468190ce1a046f04c0f88723fea606c443087a3fd2605c0b917e208fa343c6050c3d0eae1d583af0d0d30265618ca29807019caab4bd58b6e33aa190c32116660b645ea4bff96865a1a5fac02717912fc605c80ad062110fe70a843f1ffd2fbe05c80ad0d7e09048f5827497d702e4188827e97c711fc6514913922634b25eac70916e22cca5e7c7f900552f2e14d8002979311fcbb34bc59a762f0e2e08a12934f27b44d38a712cea2722356d6332afe1ab25b8c4790d792d56a2385a88bdf11f42f74b4d8dda57d43de45c9834235ec2e48d5a901306846c742e39ade0b8c40485c91ac92b266c985b91a750f7e2c18c3507be2b22592ca030b6e35d2576c2ed23f91f9e2a4870c88bb2a6c2db894888b71bdc27384df05da46843f380be88a7116c22e845f08a6116470e4ad1ad5e4ecc9db89dc81073fbc7a58fcf201e3b6c0418ea095432a84568843f08a23ff2550cff51c1e11147f949a18c7226820c1cdbf1b7210fc72f80011542060c75449a19f1626840154ae388a211147ed4aa19d6a10fc75b4a758c725fb2153cdf51c1a0a9c702445b88ba116c22a844d1c59116e710845b203529be24e92bf0b19133653784cd09a629d2537caa1099e29ba22ec45d15c6113c2288e3095c738ac22b902c89a3332c63d84d119611b9631e81df05ce1b92568ce110872384a556ca0f0b6e35f254bc271284115e68198cfd1a7615e46c94a858cea4c2a22ed01f2032117470f4a81809e104a33ad4cf0cea483a506d30b07e127de50785c11a6d27a680f8e312d5e11447d2902c8f6b483c84a84a88f032f0c3da8781196524ce70384391c111636499858c93bb4ecc9d748ed8e0e1c0c47649c19526107455741a5834a1a546aa8d750b9e369a0d2cd611afe173c6da4193834a064a4dcc70907e1262e1418afe8523170414849138b82280a0c9cd511b2a173c0c941a59a8e06940c9452d8e6e162c09c852c8ae715c42be856b0b7e244c2b98c72917f2e3c37b473f917e262c4e0873f292233842db89b8936f26dc9e149d189c61d6c31049cd950a339c2d88cee938316d42e189dd292227a239fc73f138126de2028fb929b2012450d97d5011e02c406e84892151265e4e6899195c626da4c6c9db0b6e346a488c8d3122119c633885c3141925464a885c30b6a25524a8c9510b6e2bb24c5c715030a16dc2da89b89313234c4be85e111f6130424189071307009c0bb4967930625ac2d9896693071704aa7497992f217045b8493b927a16cc49d497d877212c246cc835109a23649af494d98ee344c2db89d0879f234c36d86dd16620f3c05f493589fe2d541f085ac8fe329bc2e1893e88d717143f8846a91cb24fc2db8a9691ab0c9c3fc8b2c8b034b8c28bcb8b16e511860308b4c80cf145c1ba8067131611845ea85b7146a300a28bc37500ce2f8a230c0672c5504ee2ee92250a0a2f3a033c4610276019c1ba873b16ae20c42e0899688c304ec129c3750e762c9209dc06711aa0dd409d89c5146a0dc209dc37500ce235409d8d150b0230d209dc8d500ce16441ba873b08c203242e188c480cf23541ba825311ca04ec46a825312fa162c033837511ca04943438981126a48942338983074a26242e0898d129a0bdc9a6851725f126261ba88d504a623944be858b00ce0e944c18711074226224c1cbef0b8226424bec37511aa094c472813b06ea235412988e5024a27dc4be8983074226242e08a811322030c826498986ea235412988e515a22fbc3f98bb493070e94129497d93021a1c1cd83a5130626241a281e112fa57d24c4c1510cee1c0c57583a12441260e2f083172e4a54ac2b584c900c21d04bf0887917d62b443b1903e91cb164451a8bc9023a14a41f98989178a2ab45f885b71305094ea3688d506ea1cec12988e5164b52fc2e080c891cb1cec61a80c90b8616dc55d8b252979094e46a83750e76239438a82530e7616445e580c897cb44e404784e50c49019e1d0806691ab0dd439d8a7311aa20ac4e28be8930f261c2db8bfe94a74f0c942811502362daa46ac3750e762fd446a8be52b5123561ba882b17ea29cc1ba81250eda04744fb8acd14a657d456d88d4980b0bcc1a94bf586ea2fce39d8be9866a16f40644be58eda40e24fbc7150e76267c1f385ca806b00d41a249e1879a5b823dec7bd0b7217044fb49c5823a2712473cb251869094ea5f97e104a51ede2c5928309c624d4a9481c111ce11c22b3c58b0f6d087e39786cd0d8e47e42c5821f234a2784bbf8566979f53cca5c4b3d8c622f3a4f9cd670b6e27ca52dca5b0afa15dc5b04a5b967a15c459d4461977e1184bd38bdf080a436427f8a5b0a512f866198577188d268e39d89cb0aee268a5d6cd0b0aee322252dcbad29b11e963d28a5a805f00bc4ba4bdfafaa3244bd34bbf880a5e9cad98c9094d75c2c2b2479f8b2214a45df879f14d52f5e1378293256213045c78489037e178ca954bcb84a62ab41f992c30b6e52f25dfc5910a4a05840ae8503037e05025ddc62b21dd2d5e5ab81ff17671c2432c49c5880a1ddc56689c50a4d) (q (ReplayFast.packedGroup 6 0x64c22283c300ce37840d284b5067a0d0c37280890ff21394593822f08c91b963999371176911160338290834b113ca7990a1212212942ee909d0c41010605490b9074200e40338de107864e9c22a8041034a1b9420683a115020a7e3fc8290834b10347b483e10f3a2a04209834500320114385870507f206fc90f829f212205040ae8615088a16a40d28aad2fb62c9214fc58b10da157a020d0b908aa0e8401c806700820a7c372c3450e160c94bb38290853f010422a803900ce42e41d2829f0232467c2518492853f12742494041a172115401c8067074a0a7c3d88041068a1b9425a80e309de01c44288b328dcb019c252849280830a7c22a80a921720e8401c8067067e01040a78811096a038c08984ef05221fe4015822b0dc920460a98624853f02a485c8455074200e40338de107860a7c1a2832510225f340298b330cc2214623b829090232a84850886d21210a7e22a90b9074200e403383a5067e044c08c8b8b0cc20a443fc802b0456077c14f82748cc3019c2494455815204741a2870b2e5910c608e803486af18ec293422f845e008c05f812f08610d261548ae480730e8405490b906ae064c01c833d03e207f44d083a5023e0d0c044811f08f60c8634c82908557115421d8e1081132694061909107861034227976f096a13bc8ab80e302ae058491681412eda184c0138f2480730e840548639074a00e41a2870b0e0a0c9441382ab064211d423d8071011241841fc81bf03820d221fcd69f0c410eae807843d1ffd0aae1d083a500720d141918357032602a485c89a50d5219841e18243081a0eac40883f91f4e0b5415543f987f22692408c6d325de113cbb784ef00da374a1fcc3a1074a18e43858705104e0fe4848867c87f3015491496df07f10aae7c78fbd05563d0c0498fd080730d5c0c983a1015242e44d2863907860e94061881109160b645408113023200ac36a822b0e8e09d43d88145029e054c9a884a50946223c5988fd5031e0154848885108763e3c7458fa700723f42428cf5f07a63f4a408c19321721f8655b849285570aac4288fbc87f327b41fc83fb13210d5e0ff925883272f04054411f8c721b5498386bc8153064c05490b90dbd02a60c9806700d20e9408f81ff03260e840f8806706ae0cf40fe834303c22b3450d8917164e0fcc62d87a918f630740b180a90fc21f944178891091e2f4c4ef8c191b4e20446c340a980ce32042de8b0b18ba365c60880a91b213206507899d12ba5b8c50a448f891e194a63dc12f245a2d5262dc0672ae9110e62f82831619064e1ab811f067a07f40ff83a50742110c0c98c5b23be31e6209870105b1316e62d88de98ef4d448cf90a698b7030c57883c3089e467c5f8d351139d064e1d083a5023e07c41ab844303fa07fc1a181e1159a245c50d8b270a4a0fcc3008593122e14941e180050b0e219c2fd90110326142a433c47b24fa207cb6d8cc68c0315ac2c9860088870cf40fe81f107420e9485c89a10c72305c23d89cf0bf642441d081ff134a0cf40fe81f1068607841e18a1b122e0fcc24a85250e1a15ac387886708860b8c28582db0f31110e804900108864042433c86705b637821abc3570dbe019c85c955686af0e9408f81ff03fa07c41a183a106ae14ec50d951295e3316c985453b88225d8c5a1863f188d0d5e0ff81fd03e20d0c1d086392a26286cbb18b430d7a1b54851411f86ae047c1a2853b17f22bc436f4beb894a128c91580e316f92bc603390b900d10d5e1d2853b023e0d145fc83a10e0a1c2c3848357104d022623a805301122fac1a4c0bf05c209fa08fc11f0dbe047492c834886af11ec4e74349823e14ec1d083a50226046444a8af106ad047e29d83a1074a42e408f811d18d24e9c31c834915e31ec4039974905b22a021a4c59715e20d24a0a80e504fd2bc65f8827e823f42e419f853b074a047c5788c6980ce01a2578c733274e123408c89a10daa08ac3a382750f6201cc25284a324562df23a3d57b062203a4252453b8a76319c1a287050e8e164ca89453b98d2300a243c48715e214eca194c6998ce0d1419283230e121c1438583a1074a209c63495130a4e2d0c02282dd18e71b542938b43008a09fc8398bf118e305040ab4c6998ce0d1438593332a25047e19f97ed023e045c5c54c67823a544a62dd2bf23fe0fac21585d698a3483c84a95d885573ef47c782ab1d15303e622966d04ed30366c185b31a7d064e0c985c92cea1e62332c6290cca4b2c326498b9a6e262c62749b98e1626e2227cc0f181a3fcc2278ffc981f400c607900a824f07fc0934c4b8c7e0b6616c8b70988f175c05e8bca8dcf02bc05886e68d0318fcb4346018d021802622c2e1062118064338de10ca64154ad343578c020bac1ab46018dce180411f4c3389da4404618c07302c12a66259816a9013038c568478180e607040af469986ea26022e4c5c9101106863a687810f32068434186290c9d1196003827c889b1a3434c8d2683930724220c68d0d322a620e4c465273e1d020c0c18119e6113480d8441202d06060e481812032110c80a444d889a10ec8124c2d88fe0fc2614cd250b7a27621a4c5970691111670b9001088a402260ac5971a0617ec171900c87ef30541fb8d2c81e71a643418c1501e530960408e8a81e73a2c67c8b1101022822061c0c30b82) (ReplayFast.packedGroup 6 0x54c3a140d189c612943c680fe819f00e401992d100b2019439c83a1074a03b406189a507864c2c224840d053e033c1158cd6819f0cfc246406580b20e841d2803901da00cc96880c3078601542c58065019e01cc12e8660819f10344d2844908a61b841e284e90602026a032c58b0f6e138c312805b8382097202cc3a5007203b401992d10d7e019c02d87b100b20a7c054405987420f0c01c80ed00664b444d283a501861afc033805900b61ec403283450cc24ac41499091152d01960a9814f2506187c1fb840d27de3a2c7fb8f3913c615bc4ec405b87420f0c01c80ed00664b441d280c300b2269402d833d053e19d4224405b87420f0c01c80ed00664b444d283a50186016402d86bf068a379c13d83250cc2138c14983f9037e071a02dc3a5067e0d0c08c827b00b6112420681910471016e33d920f299d01661d286bf00ce26943db80550b160fdc2068ff71ff6117c22c8e0f1fea01cc2708c9e806703b446f83a1007201943a2870500660d141d2812f054207f485c975b01da4cbc06187490dd60f0c12180cf0f6210fc83a802302aa053424586f7261612ec06886e900b602e4b6d8057087a04a420983e10ff2487472e818f08623f048038e911fae12bc0b54057a022016402b40cf874200e403287450e0a00cc1a281fd21725d6c076932f01860f0c37082c50266033c20983e10dea1282067c0cf089104ce2068a85089104be01c80650e8a1c14019834503fa07c41d083a521725d6c07680c30e021d241e1844d002e5a1c36280ef2146090446f86eb0486113c8cf86f50dc201cc21f8155029a2df4245818d00ae034421e81299d963a2c7838f5d1f4e0d343b940d19d9a3d7c7848e8d097a1dca02bd0031f863a4c7ec805715324042019c3a1074a019485c80ed265e030c01c874907860ccc1218343023205440a98de705ba09ec0478029038a129c81d94cf00660aac46f406581da31a41d083a5007203b40fa81a50186269422a86eb0786090c35486bf089a08ac0f881fd067a03bc22784c9233e139c251935108f200ac0999075004609743c786b5031a04bc032815b23aa5acc1d58ff680cb01944d283c30ad6165c0aa850917021c3c2a481c9185255bc1fd8ffb1fa23fe47de8ff31eba3e9c34180d1096604a20e4c44103923f0c7498fd900ae0d2420d816a826708bc2cb81330a1259ec08388c116b508ae1a2870b0e0a1c24191832505b2209c015847500e22fbc5c782750d8a09020facb5701da31a407683a103ea0e943d88119067e11540778bf083eb0d0c0fa822b2a620b72115c1f507420e9401c80ed01860464089833f07862694634844d01de08bc225859683eb0e8401c80ed0686030c08c8113067e11541e186bf04f6019c1158bcf03ea305222ac0ed2a25113695f91ff00521a02225c8950a9a112615589d481db10ec5e080ec8877164c3a440ed823a4cd422a873908960e842248bf9068a07c40f08357074a1ec40d289a5080e0fcc566848b0a220f0c31d8b2717021494076864302aa180421d88670bf611042264455823a11241ab803908960e845fc834520ea1bdc24a81f1074a1ec42038acd09164cd428883c30d7e1b2c0338de10c762c9c2aa852501da207c0aa85fb089b0b8c7688f651cd63a42225c039023a06942248357159a4cd41d2844b0e7218ec5fc8525068a1c340f88b270c861ad4226814b0ede041cad59442889b055c09786e106020c242aa80fe889704742248acd00720e9435f863b17f20d1459386c9014209f42328b8f058a04bc9b48171020d112601c811d034a4cd41d283a10892470cbb1863b178214942c98c030d7e1ce44d48709067a2ffc413844d008a112c0ab444d8c164c7c90f93f10ef1112e5f78140889304741ab443fa0ea304a21dced31d2639ac7b344318b921a0c3cc8a04834b07fc0d242d1868a0c8c16e42ab8556383c2258ff28557115c21e8e1083d70fdc226868d0f5500ce70c8f671f2a3f0c3fb8033267607ac3b4429f83fe07f4206841303230f8414940a98fd2124a020cb75112a311a01cc03925a202a201cc9a500721b7c14f8041067a07f40ff8343007202a41d083a515e203bc0c882d10e9108be11782ab087d0b461d08041074a00e457881ff03fa0cf414f80ef01520d0c2ca81918786030c00280c7818e3b4a077d1df18f21032063d003089e3fec4ea919f0876008c1398e93201e3eb47ec8077018e05540a6861305a23d9c787901101de14e40c893de853f02a4020834303e207f448b972c808302a49688040845f3fcc70784491fed0226b3e9414808300e402080890dbd06965d983448327102c5a94089a4b2115401c83a507421034044834518962a020c5c11d0689010601c86df086200e41d08127000a02241a28af1008102261d283a10e120c8c5e580af181d01061e180c31ff6400c4ea843b02a6403a01cd0b9134a00e403390b9074201040ff81fd03261984044829f082502261d290b9007201040c9866103fa00b402081ff015242e40c983a100720e94150833d03fa07c41a180671bc20f0c0d297cd096a111442e808901c613bc3fc8b27045e041c0b1818b0b82280c507899d131e25743158adc8317262c4ec8ec1031639ea117d22d029216a472e85c7141e280c4ce898f12ba2854315828321d1022602083a1074a02a485c803903fe)))) (q (q (ReplayFast.packedGroup 6 0x14e61a683a1018e07ac18f928d178e047408985388a77001c13f45398a7212f429d463b800e09da300c54d2a251726b0e860512f60df229dc6c32f5a005429d80070af300244a8453baa2615342e38605135a14ea2a6ca650c4114ee95489c88a73415c85696d713fa0d8225ec89505ca1c0cbd8847f08fa00ac11481df052e12bc1b08145026a2e3c13a44afa9925bd42d443d7805611fc12a434d8d82031a1a5c6c10065092e0a9827a844b20cc41f97df139a27ac20f8950822f2f8c62440c7818e045c2b583d6818f045c0f580c707ce08c439a86390f8a0c7c1b183a92a7206c42b580150e762f1cafc86d1094e0d2c68184c5069a1c44369819f044a323c12585ae894f0c7c1b1928d0742452c22b43118ff2190c9b140c7818e0c4436f434d975a15c42be8c98862307ac18f81ab0e62031c1a681f104524a3422b831101621b8a1a6c1eb022e15ac3988241178e0c7c0d580150056445c90784af097a57e41b38363094e06c41a644af83d61cc418f81170ad609045e3802b241e445c06381ab251a5e2c1df834d094e0f6cbd0434d8fc617ac05f806100e62b42120c31f022612bc1a241ab8e620ef48a040c78742031c1a18538818f14e40f881e1069a07ac5e38241022e15ac0d58895164e0b644c980c7075a269a29cc1eb178e09049468113112a13bc5e5822904f6142e13b8073188913be11682e104ed0d360f58241022e15ac1a6834303e22f1c0d584b383e221745e48b26835704c4257815d0e02008c0d58bca869b07ac120834d178e045c2b5831f251a044c44a82e50e065d9c23d847d08fe00ac11481df052e129c35b85e31751129e39d8d0285cb218c11482e503bd090608b81eb0e762f1c12084a703e20d0c25944bd8ad6008c4ee806089671cc42b5831f089212be0988c7500460572253cbc70e620c7c9468113094e072c1148448894f1cc422cc89508921c34014908688af27f41b34449912a00ac9b886bd088f1b6414d4241978e0a7c4378d02822f07ac18f8241022e1cd41f386390e1a047431d4117874207ac1208117088e00545e084568083245c18f811d14360104098918d02f602e40d697031795111e22481f103c207ac1208117002a0c7c25384590e1e1d044398835109a047451a92a507e6194c2238bdd17a5129e12084ff089207f40f8811703d60c7c5fa8c49094e11ec944927d182e48b4380836706ca08b4b7a44a78a76286a243c4ff17ea00ac3b68bc110ce5d8a22bc50b17ba5f7a08bc3a103d6090408b844903e207f422b445f8c76286c38690b31351116627f8a5d08aa5414bd844578e620c7c08e844b08ab297495290b316f5114618f834503fa07c4225444f8e620c7c27f847b2f620aac1a24117822e11240fe81f103d6090418f811d08971cc448b8a1b16f604c48c68365077e05ea08bc44903d61cc4120831f03fa04a408b835709fe2fd41558410889307ac61c8240888f36746308b0f083e368a220c7412bea21cc41a92cf1aee16cc69741d9aa9a16cc0ec443d8c4e305a218c215078b18a43334241874209021d5c4c70bad09060f5831f04820eac11894b12a720f9cb4881b1033d0eae12083ab03d600544e789930322357406382f726aa0eb443c887d110a1d8c3f785c7207e0f542649262875709040f58015069a1efc3a0887310e220d482583ab14020f1469e8d312c9a31321e2c5c1140e4c741fd89b087571efc3a088790ec60eac1e285c12b8a2bea1e2ca0517ba26621d5c7bf0e8221c482588790ec60eac2e083c487571efc3a088790ec621cc1d58bdd109a20d450589c912be4c7481f841f07e613248538a10875757141d5424184821b441f34241886209044e781eb002a4d943a081850b6e16cc4e94431848207ac00a88790ec60644ae28d5c883701cc05f424183d62f1c120829f853e0b72120c1eb002a0904a8986ed176e27d43de950d0e2621d4bf1887908ce0fcc3b190d50ddd09060f58bc7002a544c37689f52a1a21cc41a82412639031e4c685c1018d0f16ae28adf15fa593458043ab929e170456f434da532072c11696f529924b1a1a4c4c911b106460c885c10b6e2bda16ec4b111a617841de924d11f50aae23d81f1182e2f1c18f834b10ba04c4b81927d2ee622ca14fc731063e234c2f088a111f6218ca0981f12dfd09061f98c76845f171ca8141eb83d62f040f586990066019c0c78ab684570e6c18b8677068a07d6381922115d507ae524806700661b44539873b023a1db41ab8acd134a172cab383f315b6295c1a281e105b5072627f8bf500661cb431c8a5d06460c946249767164e31ca0dbd2c524425dbcb92419192a616cc4aa418f8bc2228448c88a7163d05ae140816309b104ce56197b2825f4afc93696b925fe4b5a094c89514b9017e6f293ad08a2017a079cd3301db170450440cf8dce03fa063c5b313e1019667185bf1a19016630c81b71661015e2bc83f7203100e624388ea80672d5c01c803325a203b41d280cf0f6201c403980d10cc20e8401c803325a226941d280ed019e1ec4038807301a2103406183c300b20194985844f0e721bac1218129068641d401186c52146015c06381eb1fe6111c7fb4057881a113c3d88155029a420402b844101e607ac67b8a03184a2c32094c07300e21bd413b86c5207609040128323219e097412a834515a6) (q (ReplayFast.packedGroup 6 0x4642b487890ff2031c034822b0bc2054c0a886210056302c598822704f51e36ae28b0a8a17031c370829085a30d14191966d0a160b42370cbc10dc11e2608e8c008e7f15a406381ff138a069439f80690ee7044c08c822b0bc205445b586210cba1254bd8876991f6496c2d5473f8ad2271438bc0c705211b9659884708dc3031caba46b58e122ccc359c4090cb91a3606380688d0f2bfc2d98b068d032b5c371467b8b1a018233ad7b1090656fc05d92c50b5119b638182ed095d199620e86648ccf33dc2e18a0288bf0c7c94681f103fe07f422f457d96d619622b4c56900664b24063857d09250ff61fb83fc8afb031c2be4651aca65bd45e683c68c0351ec6d345f9845208b45e541b78bc2230c0db85a90e0614e22c4c8d30d9a2e3c05f84e901d5110e2218da0807313fc01c92a48afb2f04aab45698afa15a4a894057881a0184681859709d6015a2bec569018e5cec2494569978234442b445738d7a1b6498345398bc214e22b4c0c72aad00d641380350dae1de229cc5391771141e28386bc8ab71a0c6c640019cbe5e0c000453b8ca24bf43148da88a73185401f4509941219fc50143eba386111a1f3c70315d50f6e141831285772e6c8fc80bb234907ae0bd81ad035e1d62063c3a516ae031a07cc1130272072c07c822907b5011ea6c8047233e023c24e80b1297506460048190830b26ec4cb404f809e1c34b2b863b045257e422b81df0a1e311415d80e9218d016636c87530eaa0164310416da22e4f52063c0c702da1afc1f3416d874206143b6816c83430c2407f416d830a06840f581cb045208b40b683eb251a0c4608983da82db07ac18f81a102da06140e5822906222f1c39b80c70d9a17e49ba91df045a155424e4185830a2f040f5818502da0684063850908b7047494681f1159a2f1c18f8917164e04c48c6853909ce510c0ab802304e6116c1b04539abe62be407f4509823a06840f5928d03e22f1c18f873108bd0616063816d03d61cec0c2856b1a064a0c0e08bc7011e0342262c8d3168d0616063816d034207ac18f8bc7030a0904248c4412be60342220d5f3011d090627187310d9e234c36691df093a02fc9b881c1034f5c94244418583d62f1c0b681a1002a0c7c06381850f7e1d045a688730f7a273c37681e1109a18ac9468113179e08a425387030e025ec435981de830b1cec2cb8bc7002a0c7c3988241030a21cc41a87bd139e1bb499c87f90d9a0784015928d0452115c1b3836303622e3a0c2c74126ca1c546a785b91a0d05b60b6876d030a07ac0b6856b178e0474292850111b906160c287bf03d605b408e928d03c2068400a8bc119da57d4514418583d605b40d0831f023a4a3439881f1178e117a0b6c1eb034e06840c2816d07d707c494c81cb027208b4011965302ae32a41ed41a783d600540d0816d03c20614a8987bf034e1e942628c97267220cc2b9904b290a2f820d3c1eb002a06840b681852a26031c29c850908ce07f40f881a7045a09b486941a7834e1c0c2d397670bc604c424841a798ea307a0c2c1eb030a031c0b686cd0966072c011826d02720d0c0ab81a70ded061603081eb0e621cec0c28c1b1a0506160f581a102da00541f581e12a26110438a8713030a16cc6834441888225321f5c9892a250b9626088fa82db05b40f5928d03420b9439b8ca9094e08a411683db8e6e0c7c5e3929902725bd44fd83db00560fac2b442e5834205b40f580152a260b9429cc5392c86156c2be85b7134514e63df89c30e7e19b43a042e585ca156c2be85771396170c66742e583d64a340898bc702da0c7c0d0850908ce5d9c381870705c914264e189ed28ae29c20b6c1eb018e05b436695130967179c2c5966688cb2b44030416d83d60c7c946873102da0d361b3814504f505b60f5928d02262f1c18f80c71bce1cc438b86cf0e7608a4628806102da234c36680be82db379cb3c82710b2e14ec0b641d98f120d820d0c53903fa07c41a680c703d6005408387bf03b211941d0811d1782245c1ab8525090e15ac3a0887310f221c441a8845209600ec1f981e1042a09b437b906103425a1c313864f0cce3672232c1d9069a07ac29c80c70e760e840fe81f108ca0d0c01dc63b026231d4b8a8361007606b412e4465820e08b413680230686113695886f70b2e155409a815c83b307ac1a681070a7207f40f880c703b20e8408e8a1b08225d8c5a18680820f0c7c94c81cb0272180411681130a12041c1d094c883b314e41a181d8887f217461641d9869a07ac29c81fd03e2031c1d086c50d8607642c4844d09661194039843f0cea19ec09a81490d0d19ee0ad800b06c119d600a856b029a2724b6a836088cb119400a873b0ab605b42b5859713924aa482685c7075218840a58360896707f40f8885d095e247c2594589a32a10545ba868083b30e8429c80c70d8a1b0c0f581e1069a09b401186f703b20584619815d0382463a0ecc6c3002a1cec2c4859702ae13a43098135245a071c2d5856b13924d544398835129a4b3c0ec44a7863e0d9c8ad84a68a7307ac946831f07420d340638bc7023a044c25e86010a72225431d82d90452077c33a84e3139d19d6a2f8413093918ee44a82d9005518065e3831f039608a444a89fa8a730d341d080c703d60c7c9468bc7023a044c25e8539045218ec30086c30b91) (ReplayFast.packedGroup 6 0x1c10381a7050a138c14982d907f217841aa972508e6115c2d443f98d820b4216cc4e3004e0f843f480d707f10a16003879f08be0a14003879f0d82019c10c4285800e1e7c14284e305b217841aa97250b525f5c22bc1c12a862e6216cc0070d82019c5588aaf152629345108a55150e18bc38f831d277654dc8dc4285800e549c14285e106aa1b042d38067054252b4040c08112910a1600386c100ce11720d3c007068a508c18682d908ae116c1378df70f620a148f080af015a02c427281a7009d116e22b80070f3e116c22fc5e106aa1f4495b85a688b7019c0f089b506960be41b983e5184200445de4457800e1e7c319935308ae1e7c1bf829085b30d140f0800705b2019c18942d9800e1e7c1a2863326a60b6422bc18f256d0b66003879f0d320b6222ac49b15462a4c2b68a86889f48b42d685ab0bee5db2226d1d50b350fb61b98c1081032ac45108a5514ee299c4e08283010239f21f5cc65177a315420e872087cf2a8c2de89488127019c179809307ca5b8414187c7225640f4b2785b118210f961b98c2686af2a1c2e0894885b32a6c2d98a8684330b641b985b3180d024e6328bbd18b2310c635821908d202047d180931ced0d2e73f8a20867f5cb42c88707118e14a41f586bc862313ac268831086272ac45578a2114aa200c008431185f23fac351965085b32fb4155c373150d0a7e90f83e68483581495241f188f64d4a0e4c9e713e5031e44a85068067517c29040139f7232d2003c3a1002642e4009800715aa00cc0038a6903e2031c0e4806883e300cc00380c726820a420e4c033000e031c9a09574836347e4b6f81ad2349001e00990b90026001c019831f0e6a08c40d2d53901f30d8c02bc1b10efd001e00986c7034a001c07c81c903e20d0c18f801304625d640d583a50e5a031c22b8057091a1d1a0f8c01304621cb463a975903e24a320e4c01309fe31fa0d2c0c7034a03e408e92a507e6031c1d28b57000e004c0e4803917f20d140f086c703fa123c419883d22561f24579803b03fe4eec1419035185507fe50785bd1b2107f65018da5161a110c6c38c5f183206ec17b8312839303e400986c7039107c6063805703e22f1c18f83a500261cb42cb806123be1ed40c08c7f0056467c1f684a2834b001c03440f9818e55d4003c013000e0c7c39a823101f22f1c63a8107094e07c442e8580820f0f3c368898881f32f0438b400781f2004c01983a5018e1cb45e08291169e0e6c4cd85e10ff2001c2118421035a2bac2868b27068a054c13f40d18db61cb406840f9818e2f0424940d18bc2241c449842280bf03e41e9805e80270344964801281f3382c571893281a300cc9ce80138742004a027cb310941010650985bd1b2500ee4ae85bd1615004e2b4801300660e9418f803b0082013c06881f103fa0a7a068c0330e6e0344946404f806615a40ff86592e22069431a80f88083004c01981070077090401d804f0082004c0638b5700d20e942b481190921090601d804f0ad201040098033074a031c94681a503fa1244034403b80760d0c01d804f0082004c019831f018e044c08c84bd052100ee02785690082004c01983a5251a07c40fe803b045a09b4011844c809f013c020801300660e942b48bc108b5013e08e8569009e004c01983a5251a0d5c0f881fd090e1b82113d09f1999049e13692b081a3129c114822d062200ca027c1ff0eed010602080130dbd01062b4801300660e9418f8041023a013c0898119112a17e416c8b2709de03bc3a38276809f004c020811d0ad200cc18f83a5018e07fc09386330802013c381849f052101060098033074a15a494681f1008211ec60b87010555010638b801300664a340fe81ff03e20e941ab8487002600cc94681f103fa0e940204013874a0904068831f0e6215a411380130ff21b341a181130232011c5c7802b0452115a009c22701a21cc412085690d82047418f87b316ae044c08c83430025011e398861080271cc418f91df008e00ac9b88013084d011e0148229008e077a120c0d1063e1cc42b48227251a06940f881fd067e0904360829f99520a7a19fc6c10ff2190c431424181a24a340fe8227034a1cc418f85690d820cfc120859723be01841c18181233e53649b884a284830c7c1208568867f1cc422f40d1867e0344346433f8ad2089c4e2811d159a0d5c19f86c117f20d140f88b2708aa0d2c273849516522d1a1a5c6cd0ea64fc40b888be867f031caba80d18ad2089c2718bc116ae0cfc2f0839b2e4a15341a281c103fa4274068433f96ae2f04271834b0a9a0cfc36087532bc2109a1a5c4e306960f94bc887e90f620b44013801d07f3469c1fc43e596ae2f0427183e5004e0f8425087b10ede0fe21f2c6a705a31b342444227874a089a14fc9fb005618eca8283e50059089e1138bc7018e0b4414f844f0a130474034444f844e2f1c168829f063e031c94f8069251a07c4398831f0ad2113c22a42d1818e0b4408e829088a305b432e42d1818e089c2288290844f089c1a1822703c2142c39f8569018e0b44034818f0f1a03cc33f85c11406284c4ae85092bd2283a33fcaff1a5a34ec69b82f70cfe0d4a3c6c99d0b82313a168c0c7146a4a94030800507e60b44329883510b21e342de8a132b2a25723c6c78d1b250b4650185bd1b0d089e28582d10226))) (q (ReplayFast.packedGroup 6 0x45c9c28189049a291a188c14d0a3a19ea019c7312d5a1644b0287e300661b920e9c011251a0134003939503a61cc41d282bb0d420c7c009830d06c60ef4983804718ea05dc19980810a0e10cc3ab806106220c8401980f12aea15dc2bf837f15190c861b38693029a14745378df7233e0c4e0c181fd127d0c462c88e68809b001c008928d074a004c398804c85f30734b3742d9ab56555c1bf80c685a301a41bf80308577001c8df42879662013c4d7862481e33fbc76d8fcf1e9603c4750428583020182134ccb504d108f63098b31077a1d6210fc48d15a108660308ad1240a114c03041f589d619ea008c3a1002107ae67b8d7508d236820d8c113023200aa0d3c0610866165c0d391150301069e0308d030b2e27a2082c30d1bee0c4a07ad0932429020636c86d7017d00e61b98c208023004439780390be21d6421081ad258d00e601c8011043e316c36080398072004407a876d00d100e601c8105002100e61d28011000e00e415d806701022c546158c6d1566220c6d782f307b50206003801100720aec03383e700ce39fc1f283730102308201cc1a7007200440d8852f2ae906c60d380392aad069e1bf80110a96001c049876d002100e601c80f580224d040d882908073001c00881b1268200e2008c3a5002103be25b85c317a903464b78377018d00e604983771301004600886c7007203440778c6881a3001c186803900221cb436d86d100ce416407a839b0bc2266c0688423084206b42548aeb0b56125424b81a703d6099c47680091cfd07ae38383550cb9069e033835681eb1cb4368905900ce0c340f5821901ea20c473f82f506e620045de81f5180d03d658a8c6d142636bc6bf828302ca0bcc798403981de0044396800701ea047495281930d761e2401c41938c62064c52e40f581ea069caba40f580221b6c0038591023a233407a85290d56070436e80be84330c345108ab114aa25244018a9b03eb0a0c0b28f30834f03bc0334197953e16f44a24117953a16f44a040ef8da20042063c9390fe100461d28010806b0dcc53b4011802200d406380ef18b61fe456d8c6881df00441cd80c700ce0a440088035023a2fe2063c01106461c1401a8709182e11ec6258adb000e1b04186870b047a0cf41434035806a300c01a8197000e00443858705047a1b0406380ef2a26001c18687050d763e041f340ef8b96544c003830d06461c1435d8117255a3e042b58218818f00d40039557034e0ddc1b84035832e0044003839b006a019c4df845d069603bc179868503ca0d4c063403580220e6c0cb83230e121c1438580070d82111c18686a103ea0d2c14280352a950a7e0b28a9a850b0d04bd6800883eb2adc0cb80110d82001c350830d06460e6c38284470e161c2401a83412f5a15e201ac0070a4e00d40099434832f004419e8bb280b34a844db401180220164034801100b22922040c68b010103be03383e4802304740084059850a004400380590bc206dc07786c100ce28d42a6814702a6138c4d286851f4a10341fb89d71e262c6480b40ef802201640db8285000e03bc0cb41b7862e07d433b41978d420c342f0814702a2054c4d281b72e4a063c3fc8fa500ce2a044cf89d7032e59c4132880281df28d402cc011023a11140038011050a04743f089a5023203bc02c80d7233e29ba02cc0110232044c08e8007050a1f8422c8c4b086603bc4d2888f094a139403a8ad1028e054402c42879f02024a142c011050a0d0c3b9811d06410a16008811d050a1982115c317045648841aa8aea850b00441a1925883fb16c449e41a791ca16c42dd8a6c818f31944ce82871885024e49d85b70b8229ea040c2f50de2216442d884d106e107c2a78bbc80230d140d38011010229240344081800e0a240408093018e13fc9529767092a1bdcaa1915320ea42dc63840c78d82316a049c0072846078412086c100ce1214418834b01261172040c007196a0a24a1181e10d42031c4d28433010213fcbb3847b00ce0c4c0fe83eb007630140ff408181020dfcaba40c7800e09040638c028483001c12040c7861a32d41449423010237dc02193f3018d020641885bd11c900ce06b91a702c100460d3801100661b04634403380220d140d38007284607844e28fb92a4e10cc36080670542547c0408033255a4a949368753083100ce033834b012620c2008c1a7068a07840038033138a0a141ab829f03e22b2417c837315b230845de8011184d0a7e1b98c110b62301a142c06703e2273a019c033034e0d1400382850b2e21ac6a9922d089e0fbc95b42858066069c1a292ad254a1064387856b000e0c3410c837f06220fb42dd8cfc8433001c10c8aa30b7629da10cc0070af61d0443c8763147a0dd42668a19207e40da019c345000e069c18681e10066019c1898311136900ce9a9886b1f7200ca0d3c345000e069c1448cb5050a086427182d113360a7cb9242d189c61b0406c82d10b2231f210cc345034e0a140038cb5051208642f086c12a3e1da4bb34219868a069c14280070d82019c22e879f04310a160038cb528460784186828505b24d240c78067062637dc3d8948b23c2139425242d9800e1e7c1904285850a4d2433087d10bc20a242b9847d118614e43818aeb243e05dc05692d2850b0784142806706260dcc1b84285867e2adc14841a7868a) (q (ReplayFast.packedGroup 6 0x217445b40df8f42037c0ad418596460e9a0c0c47b0bae1b9c25d80fe82c348b48a392c4825b2a24528874e821b08d437c95392cc603c609a927281a303c4068410589c61532068c73b01821ddc06640c18182124c06080ef146a555a060cab701821c2c003811d2e5a0342066c0071062170405040c18316124c0c58ab681430dfcaff40139482200a008c3a100261b1c008403389ce109a008c007002200cc3b6831f02721cc4066404d84ca0f4c6f1403380261b1c1d2800700661a1402680110e6200cc18f8007020a004c06086cf003e0d9c05086bb03c2043422a837f00d1043603489f50e262d32082c6c10025028639885e10d8219dc4c4814b2a5501360088731063e004c36695d900661b3c023810501424d9c026818081430044398831f00264a3408286cd2bb200cc1b3814501410416008873100260304946831f008e4b1445486cd0bc21b0433b890702a254aa060c03300260044398831f000e03041448cb5020a04b40098033018204340088731063e001c3678047023a1b0429486cd2bc202fc0b090d728ca1bda0b0c161213a0b62096c0130066030408680110e620c7c00386cf003e0d9c65a8289008e0534360843301ea143c188922f1bee1554063410d802224440088731063e001c65a82890b22041628786c101e90306019801100260c7c398928d021a0d9c0a381450d9a5764050c465009b0044398831f00664a3408e848c8067004400986cf0e62001c019801f18ea0134008831f0e62081c0fb8188809b0284008831f002600cc0fb82070e62001c367801f18ea1124af080c1020a01341a181850f6204b20c2c161213a04b62518184820b07dc103811d187903060088731063e0d9c0a38597063e07dc103844a814300cc1a18011063e004c3678047025a004418f873100261b3402380070d9e00cc00f8c7502ee081c0fb84490d2602842f0952b120d02860088731063e001c00986cf0066007c0508c75009a1cc463a80c0814300443ee8012806700cc008928d023a001c168403380224a3408e80130d9e001c019823b021a1dcca8b403380220c7c94680130e620d9c0a3891080270e9401980130022072c09c80a1046a0c7c00381050326008c106811900a208740ab860b294a0644030419380220c7c0198013039608d420b81b1251906462c6854308d90416008831f0066004c0e5813901421db49708505139d02862f3858b1741004e1d28105000e004c0118191231601440d38dcf08c9004e0038105032632d4008873118ea00cc00980a1061a041c0188df70f821e4a0d3c03300221cc408280130142041c2cb419380220c7c01980130f824b820c8c01100660414009831f06aa4b82050c007023a1aec0c992a480270e940828343020a004c01980110e620c7c00380a10cf21b44af081a704d2004c0198011063e041401180a10e6219e436895e1034e1b6c0c88131110e055c64789ce834f008c00385030a02248c8d5804900a2128c294859103e9004e00983430209004e008831f00661cc463a8013000e04140c88cb50a1e0c343c981d2832318c402686568027001c008831f020a004c019873118ea534c383863d16f6149a082c03300224a3412b8113020a064411a8c52832300441d2928d0226095c398831f06c6064418f8b8b0766077c42e41918da2084a0c0c46501c60a12082c03300224a3408e831f04ae044c1d28105034e1b6c11b9057000e0c340238731171602fc0b6806104ce12a40c88809030106460a9858d233e06420d3c011063e00cc946811d0e620d8ca9c81470286273c3ab861e820b1cc431884510da21ecc37c8b3c819b14dc28280cc806700cc0088731000e0c7c09c85370a0a1db4066c567139d00ce003803305f204140198011063e1cc4946811d074a04340d38903043e1fe4066848d04321ec45f5421f802200cc08681a71206319c94641a7802200cc086928d023a001c2cb82dd031e124c092c37f0cb50436946811d0e62001cb3788cb219d0416019800710fe0044078d28d04ae044c2be40cd846606c2019c03301e20d0c00386a100221cc418f8367028a051c08e8347048e0e94186810508aa3e847f78fb71c6203341244105828a051c3f191cd043e0182078c0110e620c7c1b38033028605140a38119023a31d400383a5061a03c4115810d03c207dc6fb8455089204140928fef07a63df2086c033023200443988c750af903c60038011074a0c34398831f06ce00cc0a2811d03a500ce008831f008e1cc463a817706c60d9c003928d074a00cc07886a1196a089408682ad00a2069a156c413034d043665a830d0e620b740868677031e10cc647814d2a4e24240308df703060ab44a3892f1fbd08960038011074a4a340788cb500660c343988c750a1e0aec02181d39bee024a078c011063e4a343988c7503ee081c078818996d6218a078c011063e1cc463a928d00660134060d28d040e07dc0038b6b0181013632a816c806700441d2928d0e620c7c003803314ba1aec32a92a48067004418f8007074a0c3494680470e6231d40bb804d0066010c02480511bee14a4349859107060c4c03040338022001c18f80470e620d8c1de928d074a01340e9803305761a84009830d260e078463a817706ce0ccc21995e10dc602c430584bb011e03fc188852901e20fccaab82250ca6) (ReplayFast.packedGroup 6 0xb343fc831107e65f8c44b81930e0214de2328377045a31d215ec01510960e8c0d382850e8221cc41a81e1057a1fe4188852f87e6194a15ec015034e112c425828503c257d415e83a3112e07e448b82bf0aae201c09885fd02f606b405c97030005112e0d38285002a1cc42258329045207bc2ce836704f605140a685291db63e841f983392fc617fa225c64500c2112c34780c100a6245c649848707460cac0158acd07fe054c537860f04fd121e04e88d50356011c05f405380e2014a195c32b0262045402389048897069c00a82850e8221cc41a81e103f2212c24383a30895121e3988015013a235452e81ab008e189c05f864f01160fccbec83108897121c1958115089514861bd8b588a3b0dfc541450b8b7e0d52283d0db06cd13be388871506fe2a52275c7350349134609a877e86a31cdc2c5813920a6158c2f38350893f0fcc9a64427897a116c213849f0ff20ed4a78449f85fa08c439a8c750aae09d403888d505da5632213c00708b6134432284b7166202c424f832708e6109a24fc3c72cc6127a26dc6d50da612da268c0b9076e04d41b0878b095e116a266c37b28f112f6118837d0db61b7425bcb31017e2f6404580ea89530edc09a83612ca6057a24fc45d08b5126e27183050936129c1d1877f06c204c424f8275029a052494144a7817202ec374449f8aae0b2479e84a08937012c361805b092f1724a9544918b2202d4118873518ea2d9c2ab849105da125c193835719221c3224bc3c72ca604d4118953902be01c4596449184625634b3183290ab1122639a8c75050f0e8c248410784620df436884970b22041c36d86dd016a12241434497af6a001c118873518ea1246166848f89fe1fe43dc880717f9121e00385570ff20b3222fc0071096164406081f903de08c439a8c75000e19142ab891729ea117a242d2c302a64a921dfc3050d9e1cc4360837d077e31d45a3855503de07e4164802b01625f649b4446d87fe3f72029c08d0236101c029446987fe11e45064465922e0ddc1958131022a5c742fe4377922e00ac44c83ff08f24c2c4dc42bf86ee0ffc23c82bf09450efe13a837d00e62d1a1bec3bf06f9117e099833c88bb5f5c05f445b86f6259a22cc3b92855115e1bd813c88ab001c13443ef81ca2e621a4c211039e46ca085c74f0b5e0d24444409d89fe17d4b944037806e0dd439d809d07de00440858bf2888f5f449b2410b86ea1cec04e83ef0022111c033818f02150fbe39d8a4f000e18720bfc47b2f6502761ba809d08a205fc160809d0d310b06003876d023a1e7a0bfc375013a042e1bd817e81870c6c0f4810b0675027622386450186019c1f782c109fe0e8c944809908a605d408d919f01390fbe1d08a2285831cec00394bf11d2001c39d94bf00ce030c22392ab07de0e8c2b8935510e60dd416086a4849b093496640cd92ea17045b640c3888e019c23d80c32f6649b42b585c72551030e39d80cd00ce1d2c223873b297e16e419a92ab07de15c4061904c858320d42e0896109b64e6a04ccacd09fe4a9412d80988097138c23d90a70942012c04582c109b209540b8825c88a713fc45e90a6887b13fc23d84ab2ece0fcc012843d0c9502de23d80b688a3261c2de845083fb23942de81fc88a316c44c2444988f60a4a223c449088e001c227c3752b95112639d8447000e170c418444795760dec4bf4445a3865d5a060c22b01821114003837f13f11116060822b083f0decaa843d3845257e213cc021074d03060608279000e30e4092427984d20cf41e9884b0b224b0c27f8b910182240c2968015045604cc20894f506f609e45af43d387a6212c2dd85c3000e0dfc49f43d381821cec1e985c30b7e107c0088c3913b5107e134833d0b22240ca0444198b16188a20bc8d301010f4e06083d318720f4c209c0070249093e94c824f05d2072a1e9c0c1002a104c1938269067a13fcb96859129ae14b408d858106f609e613c83d2882708ac13483e506790f7e1ef87ea8567079415943f78c722dca060c3f70182288a1fcc2812cb90fde1bd873b000e25fc46243ef86f60dd459043edab0e10e49da43eb8c5220bc41b94b7259d0f962c88c0926910f6e3148b9487a74d5433883d310e64b0c314883524e10f4e5ac85c312e1030639d80c0849f0dac12743578c7a0d5a073c02701cd0ef60038a628737001cb7343838a56202a1bbc63f16e102d628080b486e33444008436bae7600421aec70b15150aee15d91ae86af0cb45b4435592b253fa07bc0f71031091638a82448697260ca7c4341ac3a501219fc4ff25861ee41ae431396861cf216cc5df08fa49b2156c37b04f30ab42bb8278855b2d442e1896884570344115884a834f0dec0d3422b855a03442c882d924b208ac19e42d981a20ab418982d9067b0dec33842d9a4b20b62191c731064e0ee41b5978b02620b9c3e54321ab9a148a16cc40b05b215f2189c65d0e0e4a1a188c80725490b660ba893485a318cc67286bc855b034413442858e2a1c4c5bc426986f626f2124c1390b160572115d7b3255a4b0c1f0895a844b18842a08624843f09fcb8480450cbd084e09c815d2f4201149c0420d83565e2a0cdc1390b16066a0fad22d0a6d074e52c857714f1069eb04857f2b49064e23d809f0bae131c05d88fa83230dec52d405b837e016a0c5c3d71686))))) (q (q (q (ReplayFast.packedGroup 6 0x412c4398835063e1cec00883a1251a095c3fc81130362065c09685c1126e1d9c4a141978b022e2c08640f9805e0c7c39d8011000e090461c83a1023a065c2c8972d192a354c38181cd01f1065e120802f023a001c0528c3903c20e841ec801503320dfc0cb41998ad64ab421741978e8257d443981fd106a10f40cb402f805e090405280150c8a06440cc81a7050a1d04439883506f606f403082bf13fe2d843148244837b06441bd81bd047a2cea0dec37b050a1d04438881710f21d8c4228873106a19140de82bf87f61704329931d0ec106f614289ff16c257f4b34931d2bb652445b183f3059230dc2ff41a7833200bc12081a7079e116a0d3c01503221334439837b037a069a11ec5c112c5069e00a80a50322133443c8763034e0dec2e080cd2b8a252a0dec4e30d7e23642ff41a786f6589cae28abc8333115c017c0a50c8a0664105802f034e164411e41a7833228ac38a80152dda15dc3a080a5034e098439d8a2f10e620d432295db0b7a255a0d3c199014a0904217842b29ae0e9a0ccc02f048202940cc819d8b221f742718c95250654a40d481c101fe12fc0de860526920e9c0a1953c833306741428015034e1d04052819907e60b340d3819d050a00bc12080a5002a1914952811b057e092c0f082112bea073c1698896857f13fc116822906223f743fc8477169215520ccc873106a0664329424ba586092c952419990e620d4322931d0ec216f40cc419d84821cd41188c75078a1152017c02f14561c5412080a5002a5bb42bb819d078a0afc20e8260833b1d0443c87630e76109c517402f814a09040ce8591192a08a41e28413005e117a163c591192a08a4194873111a606ac1b38b31058d00be120859103c202d4219801506f600bcb22844707e60cf2223c6450a461214b318ad107522d14b3a8460867b029400a8653106a216419e402f805e111c4b885b7170d117e13b827b062a01cc29292132cc5104e1148591014a00549a4882d25860fcc18a81e10ca620e441a887910b2133419ec37b2c8a0cf42bb95c5157d0cf655c82f70a410c5613b827b028a01cc9098360858f16440a18624833b117c0d38015050a1d0443c8763108a21cc41a80a5062a0b1c0f0819d05990b1e20982c6833b067419e8629263a10741f9866925864a9410a824a88bf090439a823118ea1156166842b89fe123c21594f50f72201a215c4ff091e096c1938580884f0dec1bf8a372b2a285a209d5db06790c569b5837b062a40fc55f433d86f62e4c563959517490906120841304d2090605286450482164419e800718720474b02852887db1894b1e861e867b09042c88645014a030422292c30679090605286451096001c61c811d048210ba1ecc73b0022001c27740a5874a0292181c735165a0d8c1b2823518750b6e05a873506050af610a9602850f035c8f080e30949026e09c95f90f165d34bd096b90856026a0aec22903de09da06fc0df02b9041e3e683d9046a0f72052c021020e28ac38a80a5002a0a1cb7685770e8221cc40982bd078a53141fd84f70a36170416d833912610f1639a8591016a0c0e5b394d3046a325215ed6ed0aee1c5439d8355104607840604287820e1cec5179699002a041c51587150e7628bc2ba874110e620d405282bd046a0a1c00c8027022a286c1f9869b26be18e43314287814a041c39d8a2f050e289a15ec1070e7628bc513848901490ab68b48f3e820f0ab405282310e6a0af421382bd020e124215ec45f08a90ab622b884b014a08c4244423d96820302052c021047a098451582bd014a0a1400a873b0c8a5bb49858577083a40a42c894c52fc20fec3319017081a012c22d423d857a029418292b10559029614282bd002a029451596ed0aee08f4130841d2a120afc2e094c4857f164405a877c84c30dec1bf8a32847b03040f082be814b0ab414280150a5e064411e84cd10e621e441a88450ec602940f0819d04c20b2632383fb2bfa27fc1f6962684c35f8c325862708b6064c44b419d833a23441e282612945029616382c907f60292164d627287627fa163c19d2876234211ec2bd055a1cc4469823d089612dc59885eb0fc61884260815509420b1c13f423d857a0ab432280610a5e064414281e10a8208f416483f305b50b2616484a4847b234c398823c81d71394045830301d5150615e82ad0a5e240c22d452f8a5e14e60fc80528a5f0af42378591016a159459681ef0aba1b7a290c19d11a25d2c34e44858a4621dc294446f8b2202d439888d30fc617ac25b81ab089607e459642ad818207bc0fc84550182078414282bd002a164448b852307e6194c41c8879055a1d0215ec0210579112e116880c857b0af439d8a2f0b7a5422195c02b122e0caa217c37f03f90bf62dd8354857b0af422b42bf8e8221cc41a92cf1046148215ec015034e0af4182844b099a21cc41a82bf112e4ce49af81e107e609fc24282cc857f112c42582bd057e13fc944847b24fa0e8c237817117ee097215fc0150896212c15e83050bf60afc029827f04ee0e8c1148537122e0d6c649815506f610bc7f842bf889600540d384cd10e620d442581e103de07e415f8917100e14bc29342bd834e0a1400a874110e620d442582bd065208a40f7859d04ee09ec44b82fd26be0fcc1638bea857b0054225884b0746069c14282bd00a6) (q (ReplayFast.packedGroup 6 0x14e02393f5005e16443228053074604cc07740f189c21e1a029c02f008e023402982290c8a4fd42c880f10236045440389170a462d0c0b840538c8a0f7c3ee80530252164427f878b026a050c1f641298c8a014c0ae87dd0b2204a4291415d87be1f742c88073029e051430f862506c206d4270815f0c0904a63228007088a4fd413a9583061212a405f8acf01dd0236023808d025211bc29c8591016a2cb464a816109221b7a094c02f008e02349fa85910c8a03c408d811502ba201c48b81290a462d0c0b1817181de08b42c8852302662eac5a483270bbe445c05f835f0f01058e2c893f50c8a09f4039814506c203bc0afc1331756177c110415d805207bc8e1963b01f904a632289170a462d0c077813317562d242ef8bd881e34d24077408d808e00bc04680f1058e04a42c88c95045202340ae827d029e05141b091b709ba18920aec591192a04a40d3815d068231120aec4ff2fae41ba094c591192a069c1e240f1805e011c9fa808d000e19142c880ef09fe04cc9618ac3175603c42228b490bbe0c5413f822d083503c608d8591000e04cc9618bab064e104422285df222e0c541af82710f46057a046c5912e5a1c0c385808d11a61f8c0d585eb017e0704618408d8b2214a499e972d000e19140298c95078a08a422f9663039e1b7c38381fd076a000a029d34927ea03ba023c053022a046c023802f05d203c4964808d07460efc114802b0ff255d2046c04701e24b24029808d05d24c9408a811b005e55d418288d5074613fc5e781ef045204a413a8701028a077c1b0828b095d03c60238053011a0ba404e811b005e19140788d1101ea55d207ec11b100e2cb4114834c81eb121c07a808b2fb103c60238053011a0ba436f809da64a1d7404e850108d1027608a811b100e155c596855c811b0cf40178053022a03f404e4053808e1914029873101e206f41d1808d159a14e436083bf165a08a43218a5d065503c601780531a22011c322808d159a03c40ae957501eb14e4596873109fe121c07a868e82bb3444398823118ea03f6215957481e314e4059c3a30e622cb40b0802b0656245c098927d090e0d9445992c10d1d02360298d110599014e02382e9159a014c05992a50a4e5364281808d0aae00ac1d180f08167011c1d1802f01fa4b2402982e9008e06f41099575080e0fcc02383052592001c01784ff02ba2f3c2fe817102c602cc0f0853b1066412c89582c915e6209459540b3860a112c68e405385d22b3402380fd037a084c18292c9005e014c2038b2d074602cc2fd82e302c200ac48b85370bfa04bc0bd835b03463d62059c4ff01660f4a0dec3050e6a08c463a82771cc2155c0398acd2cf103f602382e9159a029407e86de833307bc1148b3f01e103f602382e9159a014c20380fd165a164c64a816183de1572029cacd0a4e1c2c281855700a6157450d40fd805e011c17483a3159a4cd40528407165a55d427f819301671c040cc40a58e6a08c463a85570746014c10e8516813b00bc19e9556808f191407e8d1105d200bc0529575022a046c0308731000e06f404e8c6311aa121c21595d9008e06ac0398ba904fe08a4059880707fe1632052c0fd1a2200bc32282e92aea2b34398800709fe318c952825b11aa121c52e807302c202943798642814b1fec052416181320e9a07ec02f259203f4aba412f826207642fe40fd85d2074c0178349264a0df408d88d5025e03f2094c36302c243049f840fd822a046c27f92c9000e00ecaad80fd0e020f4c0ff812907560afa094c62b03d213fcbd88af308ce0c6c14187d528f903f646a80070c8a318c09480fd04c6183415f96db08d903f6964800701fa2f3c1f9822904950df627f81d325920ba40178349264a001c3228acd254a096c1f9837d0e020f4c15f80fd8076556c0ff8af303d203f497e42bf800e535c306802b17ee08a41db82bf2db61e6c07f40fd906644ac07e831b0506597450a43d3a4fa025c9448bf7035e2e8a1bec4ff04b62b3459692ad264a001c6318a5d06fa08a4116802b0c86535c232437d86c60d9c09a814d057e560c1c994c883a70ba401781d32ad655d20e9c34909fe0df438081d30dbd0eae1ff978c86fb0d241be811b11aa045427f88990dbd089e1138dac86fb191400383a701321b7a1a4c735046231d42159575067b164c83b430f99c6107467c42e9aad60b3601795568427069c27e85871bd2039c10942c997622e5c5bf84d7166d0afe27f8b54848b156c658424198b22e346a48d79063607a411ec71f224d0876385905309a256320fec5030e161c0c203806b0692598c3c584752d222bb2078c2292716598c078878a8333066438641d3a4fa11ec1d541998c8214da052c2312a71015607480bf09c20c3a017c02f0e76074c008929903960ba41d083c700aa02940e9802f06fe001c32281990061074e32280a5005e06640e9852d08b5074e32280a5005e066422b41bd8e6e14c4a0682312f6a31d41be8176834f0ca41e9419983324c943d48329046a57e20ccc4fd0b0e04e439b80c1043a0aea096c591146a03e6941805b01b100be017800701f204b41bf81d30ae25f02096c0f9005e001c1bf809307b200543a08873106a09040528645025a078465a948b2bea193431381990a3a17044a24199a6a21fd404b412d800e024c00a874110e2) (ReplayFast.packedGroup 6 0x17c2e08645000a28245098a15136607f44f1405f8c8a001469f8d331a76322c0fe8d0c807b00041d1816327ea011c017803d0496124a01ec02f008e058c9fa835104620004a7883a9007a54ec2e0807300be0e744d9405f8b820a44032805e80e74fd40038baf1596074c5d8406589ee278a02fc123092617044ae81e913c6170450a89b3075215bc38d853d2f76171c45189f6807b34fc69d8c8b15fe08b4686400182c6011c322803d00020194182809111a6018436786cd0b122d1c25b84b301ba26bc039840d2616017a048c03d00ca058c0008047005e030c9fa80071a7e34cc5b78c4f075a0c6c9fa8c8b0d0618a438c8645016e192c8778091106613d42c5904b2da654b205bc3f307fa5e4423382912696012c69b40918c9643bc41984f509f2412c895838b0ea10196000803d02c6011c017806527ea0244075841701370b741484091a7ea124a032c001007a058c9fa8007005e01940488b4b187e33346618ccb06361c64314964d111220d443285130d39024601e800100ca00bc0b193f50c8a0014003802107f602446b08c551aca35640b8964c81230fec27b94070ade024407680b70136210463283db18dd03b65d881fd174d026e18d80b721de222431494851b5902465d78c6d047a36aa032c16327ea19140028047005e34fc6998d3b1916313c1d6871903fa5934b3a85af1a1a222c0f084c90b1620dc225868f0ce610c404d4001807a058c9fa8047000e00bc3228735046231d403283052fd2092c3638e6103f210341fe86c90d9601cc05f8135037e0d84a64809102420004053406582c600f403288d30db61b745ec8c41017d030e9fa80c280cb00bc0238163007a01940b193f5005e030e2e080a6816f20d440986530672146a032d3f506a2191469f8d3b189e5a5c03283fd27ea34fc1a88d0d0e36322c34a96970462042c69b84db017204d48298361095e0a42032cd0d0e36322c34a80651a6e10943a740659a1a1c6c0038b6f0636322c34a88fd054a1aa42d7874f099e13542658889111a337441a87df0ec6136c325965d0de2063431682f10b3100f60b180470c8a02dc01e88d300c21b3c3668589171e02fc06e89af00e610647308435256210342c6403d82c64fd40238007005e096c017804702c602dc03281ab27ea0d1c1318007007a03b461f8c9b19860c6c27b84ad0fb2030a076c68301d900f60de8c3f199a326c6618ae9007a0c6c27b824183d2449a0dec007037a31546b284f11ab20c6c3e981e90c52449c28a866e837b0fec27b94070ade16fc0de8b1115c208f6314831b21dd06f62d981e927360904419883b2256205428d8337177643bc8938da90c4e36b46328cf907f2025a0d5d3f51a7e34cc6458aff189e5a5c341871903d20c6caed9127106613d4131904b225613e43a88855104901969fa8007068e0d44125806516ba16fc5b740658d7e08f40d580650b7e33fc4578cfb037a310a125c23125621b245c78135037e0d840da952a83571afc11e81ab07f630fc6668c9b15d206f466441ab8d7e08f42e0899d047a0c6c0d58d6509e2357c1d6862b05060f2a0d5c31b09ee06ac58b8b130e362eea0d5c31b03d24e6c419883d20961f240d592b105de0abcb47871b290906ae2df8cff035633ea11ecd3f189e262c69b83ad063618ac1e540b782c64fd40238007005e191405b80610496001411e825b96de17044bb423d808e058c2b393f5005e001c12d823d07f64fd401785c104ee4e6c41e87d9133a07a42e093f50636151428a827113c509de9fa895c84e34fd40f488ff141108f66d5962318da0c6c2b38d6109ee08f212dd3f51a6634ec57f862903d209dc326424b816e058c9fa802f008e001c1258b6f0b7e16cc5ae83cf1719092e0b18645016e01849fa802f008e001c125825b0d2a0fec9fa802f0b7e16cc1388ac1079e2bd213bc83510b2571212dd3f50b7e16cc67e83cf1afd092e32280611a762bfc627869503d257a43688d36816f058c9fa8007005e02dc5a58baf15962ec459b83ad0d2a074c5d387190439074e00393f516961a541a88b7f0e36087205bc02f02c64fd43228047000e092c002825b03a602dc131c52d27ea0a4205bc607016e098c6328c3f03fa3152131c7d304fa098c13b8b0284fb2ba413bc3ad0439098e27b831b07f615bc87785bf0c52098c58841d38c8a00140e98db51b56588c63686290e320c6c337851521dd096e69f8d331a762bfc62783ad0931092e017816327ea011c1a8824b04b609dc64d8b0305ee07a4af64277805e011c0b1835104b64fd41258607016e09dc47183fb0d2a15bc2df85c104c6257213bc5d5187e2b841fd827185ee07a49fd42638e3613dc0f4939b106620ec41e904b102a1fbc3e4851b075a0bdc3a883d5056a174c8f140b78c8a333458b8c6f07f61a542df81e92bd2367c6068cff1b66132462580b684b74fd45e1824b9a7e34ec6868c8b15fe5a5c116c71b0d2a087699f95c481872d2c61f8ae9018626ca109d2c900d106f60f481bc82bf4b240af41fd87b6211441b888d10b602320ecc129254d074e6848d3a837b0c6c0d5c71b2bdd05c6894869c82c74b24023815f805e01a20aec5bd014d04a6ae180aa811b5cbc98a40538e621162023c0470b22001c04687dd00a63254941801b0452069c0ce830503de066413a814f2e59))) (q (ReplayFast.packedGroup 6 0x1cd442793a70386014457741838e36060a054c3790151060ea4e9747292105c62de8a02820b01248d340a9a5920f9c9649573259202a4034d557020a01a2054c5bd0151058611881c282bf129c0e3414795fe17044ae4105880a56cc9528311023604120a1c6332e25048e27f951927d9041e318826f2e19041623b802c81c31a240ec40a9a59200045014085864e0ee410640758e6a18c49d38231041e19f2009c72b0025017e108975717cd015e5308183128100ee11d88cb01c100be20084091659004e9a286ec80071bb4000c1070076093c08383a5000600ec08392c9000200bc02b80130c8a00441a1805f2c0a5ab4249405f86860e8409684e3196a522c252828700921dac3bf83028027017c009830d07420d0c03a8493146a03ba03ac3c50542191465a948b04ce3eec7648fdf0a32262a02fc645196a0a2439a831f0c721c341d0811f00be2b4c2498a350b22417c30d405f88f60f142874057a592041c0178003063e00441d0928d1872095c089819718a60a42001c107074a01d40838343000201d49648107002200ec1d08003005e0be402f80af00ae47d48f08df680bf129c37483c7098e12ec1b086210296186a001c10700ea00ec9648001005e000c362801107420be485180410e065cb402f804900a202a202fc645051232d444a825500b61b0c02f8043892e1202020c31f2dfa058a001c02f00024b240838011007601d41d082f90d52191414481e10d42004c18680411d9237dc3d880431d124e549f98895038a000c7dd82ed01723f640bb83691e6d01d601d92c9020e0044000802f07424a3412b83a5010a0414057812300ae01d4123405780ae2882091c2332cdd041637484c709761532042c107251a044c1d2825718720e8401d92c9002200040178645010a1c0c091815f020a2f24336976708fa11ec0d88361082a0a5c0a18135028e02fc30f86250d0a0ff4074899500263f7a082c88f05aa00a414b8161020a5eb420a805b0d86172434283fd0a9a3a547b68f3f2a3a3e044b641058122172408241618d42004c1868f811e6e252414f8a5482bf191401780012592041c01d80850246095c9468113112a0e9461c83a1063e004435e81df295a2d0c260802b0c7610fc44785c902be02bc17686c506c2050c969415f9796016c2a6861f0d0a0ff4a8e81471f023f147d782ad1e25048e0838257251a044c44a83a5187200ec9648011000200bc322932d06b659bc01482330006016c3428a8102460ff42c241238fd255ec9584085a51a044c1d2825718720c7c0088899010a0d8c1b3821b0286051c8d08624810b2254303932d2cde1af401488cb0466000c23d859f0b4a105402d81d30c425eb41fe81f52a3a408479f8e951eda00240ca808480bf025c2494057956a048c55887f314a9010655a8949155e017c2db8ab31536170c2248a768077041c1d2815f0c8a000401d81610e6a4b2401780568077000401d92c90c8a1a1201dd2c9020e0044000864502c232d401d929903960e6c0e6802303620e840d5403b80020584964802f020e010403481e100220e841f38af32aae55d401d82f306a613fc0de81fe80af1aecaba4041a59200043228267020e0e94083816106864b24322800102c201040838011063e0e840b881870086015c0d5c23706b25bca0c3d18b00af015ca9c4171820e0c7c1d092c9005e19140008013061a05840208735124a0d8c916918b20ae01247448ec91f763f6479b8387030e2672020c001005e4b24083801107ce05c40204161a59200bc08385092519041e01792c90356041c0b0897703fa20b42db8b8c82c34b24000802f29ca00bc00092c9044200bc00092c90356041c4168264820f00bc96481f912ee07f408392c9005e00040d581f9049a25da083d2c9005e00040d581f9176225dc51c8baf02c22e9c2e18b5d020e07f62e08b6e83f300bc00092c929ca07e411080010c8a4b240d5802f0d0a096ca7241f9805e000496494e5044207e40fe81ab005e000496494e50c8a16441d1822d026609962db948683fb00bc00092c929ca28eca63822106f207f212dc107047907f60d592c9000208f49648001005e299c0839325155e07f4b4d41078b22041c16d41f9805e000496494e5044207e40178001259253940d5824d845a08f62e18354845b16445a041f9805e000496481e70c8a082c186801303f108862e0965a83f3099c7c641f587fa10347cb41d38d7e1a120dec3d325121afc384870103e906ae964802f2ab600049648a2f005e000496485bd29c905c60b885bd142a058450441719b2e05846c64163863e141c44341618d2e1c641f5885b0de2096412641238e321c6c548405f80be4b3a06bcf8d04ca37d406b814d02a6055473a80091dea3af491a8f4e81db0ea415e40dd96aa273a061cde304ca3d3205bc32902c102c62ef847311f50246058847509ba03fa046c58f217d01ce31c842d08f20ffc1f840478d06199201ec74f0d2a1092000c16327ea011c0178001007a25f4148405f906620d48258859011900f600083a3007a0004193816327ea011c003802f00be01cc09c858b25021e0411085e509c2186a039c0730b8225dc4d98a090d06257450a89b313c628240f487d30cc901ce69f8d3319162dbc57f8d0d0fa6019634181e90cc9017e01e8163008e00bc131802f27ea) (q (ReplayFast.packedGroup 6 0x4fc01d40eb832e25ca070c65f0cae081452f4069801e4b240348b04819b28acb4e406980d2003c9648a2f10420bf204dc09b0109013612c804c816f5314b2d40b381e65baa054c2612d8502960e98a1c813b354c32e409b9182052c11d8b0880eb2cb403a408d880200bc2048074810b055c65380232d220d82038c7070c6a01c203ac02b026231d4b5f836480e31cdc5968b1b005501a60078001032e01a2007c03b004200ec00780c50076003c0428075002a4b24000808d00e2279404d8c230fba16fc04e409b93ca217c2bb935510e2412c2df95eb0b220e8c0999589037901c603a8001001e4b24046803b010a217c2bb8715002a092c0758071098a1074611935510f2211433582150935021601d800f018a01d496480010152021203ac00f0076031403a800f259200ec0008667259200042718a030b8216dc6968d750b2203c4b419349192a06a425b814f045207bcac140758076003c0628069a59200ec000815d1b0d003e01d806903f6003c03a809b0456294c05280b701c202cc01d8069013607ec1158a53019902de05b82dd08b5038601d806903f6026c1158a53041d02ce01d8069001e026c142801503f608ac52981910e8221e43b181fc814b00ec03481fb013608ac529807501d6003c31984170326116a04dc03b00ea01a400780a501661b7c9fa809b016f234c4be83228167029403a93f5007601a400780b3082e03ac24940b3892618cc0c98290814b00ec03a93f500d207ec2c881f9014a0c84205840314d62cb41149701051e0a2c05981992e5a19d407740b38b221cc43f1836306ce0ae42f5846323f9029605b863328d229aa03ac07508ae084c03ad2c9007601a40fd8a530456555a034c07500d24fd4000841f0002199a04ed5eb1a5901d60008ced00d301a49fa8075000202740b68c56813b00044894075807601a403a84bd092101d601d80690b2232540f78229065202d429c800127ea023442f886908de112c13d8c2303325cb407e81450e020d840ef83a9051e12bc5928b890aee52a2038cb891b3501a6000807510d21bb40008075010a01a4611873100e208c463a842b014a05c2038c00100ea01a46118085007614e404e807101ea02962d881bc813b1cc429c80b70166009c1bb4069800201d4046808500761d2c03480a507461fe40e4408d96ee3552042d5f71b0d01a603a80010e96217c2e68075000200ec2698069015201c2034c005074614e405b809d00d214dc56680bb245604d4380802b0bae40bc9f2971480eb000400940719b0e355465d8d9b01c23682034c0b70a72245c04e8acd005617f40bd927d098e180a029c1010e1900ee000806900ea00ec2c58053032e14cc9d382de80a7014c034803b0272162c03a80c1034e22041a8807080a701a401d81a707ba0d44296858b0002039c4a6819b025100ee0428075007601a40008197045643644ac8a2b002a1cec04381610aee16fc1308433298a10742c89028807702340008075010a065c0b08069020e1cc436787dd074e25f401d8052820f01d4042808d0002065c0b0826114561cec043857700d2138c00a8a3b032a4d54a95968310e2171cb5d94c481e70dec516408d80ea02140e98a2b0e2a1cec04385772956073400a88790ec65712042c069010a01d404681d72a6203cc1158201020d02360468001083e01d2046c001010a01d40348c57033a05b2042c08d00ea01a404280c1040207cc083ca6b04d102160468075002a01a408381f9010a0834107c37b12f108360c884cd10f21d8c0fe80cd86f603320fed72f209907e62c88bbe81db1c542bb94ab10e2205c43c8845002a1074a54853f01da19aa046c00100ea2ddc44e8577011905b62e095ea811b01d400a800116ee1c545ce874110f21d8cae28ac480eb01d4034808d27ea05b20fad1532baa18120b6d50b02da08f20f0c691071e5cb20cac1c101fe06fc260800b038e016c1b087830262052c1d3861b27c255020b6d50b10420882046c07500d200049fa897280eb023403a88db00d2023403a81a70b1601c60cd80e707ba04e42c587d7049201c40158805148504a60d383dd0b1604a43eb9796825301c41c841278b06035203ac06900ea075c0468075032a01a4964849301e72f5c149925900b61b0c23d8127092d01d6046807501e60654034808d010b1cc41d38327077225f404283650c6604c40b691f681e7065404692c9178a4b2407992c9025234342e089e282534b240948492828f4b5ca56843307d2169a094c147259223e4344829103b2571409489f6828f4b240a34195811a01a4b83953114d50236034808d034e0f74131408d800202349648a03032a00049648a0300d206740fa408d8002023448993f500d102360008069011a280c0f083c503e907860348001011a16446d28b0d05ee32ec5018d551b36001420e81e103eb170c67b41e184860d1c05a8c95086608a47f28fb508be09cc16281cf1c523a6c7e491ad121907663198180832b170469641878d123eaa042c731010901a6034845700d200040c381952bed074e1bd9460839b0dfcb4441c3aa625c441c841bd86f62e120cbc37f1215061e0348457030e01a40cac8211095061e0008069015316f462b406981524b240ca8a2f259200040348d8682c31cd44278161030d0656964957481534b24054955a830f) (ReplayFast.packedGroup 6 0x4a1423d818f09fe49f460c86d5185e178c00f869508ba2cc4027888908a6022c41a843c803f171c2ee961f0e9900562db898e802707a418d828325fa20cc41e912b0f9227841c4400f801e001c5cb928f021203546c38013107a1f6400a8021161500560f4800106760c64608401389fa003c0038b970a460fcc06a8d8700422c2c0f4939b2c1e091497e86bf1b21003e551876d172e0dbc0008c1080131854ba24003815e47c2000c003001e0c7c00094392532072c11a932f03620e8400880130689000600187370a56003c18f800706660d1c00083a500120ef41cd929903961db409c81130c6e075411983a101a24d8c0be865d265e433c00886870852086cb679653031a44cc3d08dbd00fe04acadd87910f2e122c3ba87db0702013412f80c31ce23cac065921880130c7c003834503ee081c03889fa8003000c007800700020ef41cd9299039607541d0928d074a4cbc01d801104365b3c87086850011000e00f8735000618c4007831f274e213c02881f710c63e4c00892e116f60f8c3e280530742004e01181aa8007003c00f8013022604645c58735000600a4a834003801e007c39a8013023a0c7c24680028027003c00f8f9300220c7c1d0804109d5000e0078007003e004c7c9811302320ecc5c5811d00061cd418f81b110c60d7435f88292f2200541d28cb4802b0c7c00083a101820e943d98014808300040078007003e004c7c983a5063e0d1414487350742004411b91ab004601ac02481ab124a04d46a289ed0d7626fa009c00f002600be9ce80108027007c007831f00264b840178631063e07dc1d0810c805f003c00f8735002600bc18f81b1222e0d0c32f402f803e1cd400787450022003c18f83a1003e13ac00f87350026003c18f83450c620e840fb80230356014c4d486568027003c0008013023a010c00783a50002003c0038013023a4b24020803b061a007c18f826700ae00bca9c4057822604645c58007046a462c0d883a11052415c35e80092e424382009c00f0002004c1b8804386d61bb2009c00f063e0e8400f8735034a003c0098043063e001c1d2834505120e8400f87352356008c82b806b009206ac4928007074a0c7c1a282890742000c3b58177000200ec1868cb504ce0aa430087a50106052c02b88cf20ba130c3104043801e0c7c00383a5068a007c02183c500d1010e0078007074a0c7c1a2801f0e6a1aec00081c8805f05146fb401f805e003c1a1800f003e010c96480d11872124a021c00f003e00bc0898b82805f003c18f801f25920044017807500860d140fb820714d6001c0928a6b0925010e18f8345040e07dc1d083a5000e59bc021808d1706335c38181f1025d010ebc887e9088204140f880911896010a03ac02f003e003c18f834503ee081c53583a12592004403a886b0dbd01d600f800f063e4b240038011068a07dc10383a5074209bc5c180750e061b7c0ec82f9025d00be042800f003e4b24008802f063e0d141d080071aa604d491680870e060372043c00f063e0d140038d530262081c008802f03ee06244e74085801e007c96480110b2e00be18f8345040e07dc1d08007122e3ee4292809b0262248a00fc001001e001c009801f00820dfc489401f803e003c0098011000e0e8461c811d074a00bc0968069ac0a5ab2017c0010076045c1bf8a031b4e35543008d8705e644fc0dd93a2803f003c1d2800f000e004c350801100020c34017803b00d2007c08c8041231637dc0a2816306c20dfc38783a91b4e08746d2401f800e01a465a8001061a00441d086ed003e0214a4584331aa6021c0a491e101c61892043cdf715a22982042ccb500020c34a4580411bee053414391e106c202bc328401f800200441d086ed000e01a465a828900760c34350932d2316436c011801f00920144154876b017a18040bb843700ae1e94041405780ae186425289ec80af0dfc02b40698002001c01d830d0d420d1c9468257000601047c0932d001202543d88be5054e097c06b40419282170453f403b943e0dfc586402f801e0c7c08e800718720a241d08013002200bcb9696ad0e0601ac1b182ed008100be007811d18720e84003830d00260044000802f0e0614942938051235600ec6fb8155029a021201dca8f143e2a745558aa9154a2a9c2e686ae805f003c0008c39000e1aec0e4401380024fd400940159406317c6ba81eb08860594799400f801e01a49fa8015010e02dc285800100d24fd400780eb0c6200ec32b93a7040a53b439a802f10c616cc0594087800201a49fa800f01d600ec2c8833f17be02cc2da8354802b000403493f5001e03ac00a858b0272066c99280e70fae037c04e4015801e01a49fa80f1016e021c00a80f2810f0294007806927ea03c405b803b010e234c36686cf017e07044e8850a810f029403493f5001e021c06680f1016e02a401d8a3b074603842858087016e15bca9585c71f66207443d935501e5038603493f5001e142c03481c1037e4fd4007856f01521c7c07095290b8e3ecc40d88452922097433140e180d206fc9fa800f0efe070451d80a90e3e052c30a836104ba198ca488847103a59a4059815f11f50296007806927ea03c405b80a9010e033400080eb0076029407094ed01da28ec398808d0a1503b627b80ed01e71704a8540f1800201a49fa800f01d6)))) (q (q (ReplayFast.packedGroup 6 0x18cc35e82b705c202b4185863324b21af498480070c66195c92c80512966000453592d1214a52fc0c589ba802f18cc00b8023005a00cc04f86c30dea5a143398b8e806700b4170802300665b7c0b985ef074601a45c7805480671b0cb63402d8c66094412e89650dee195c94985e90b1604dc83540258c4208943f38624804709e400bc3a124b2080cb5886330a6a1b041e18002801f0e8c1d08017001e082c0378023069e169c38180de8047005c01280230dee0b142504023802e0e8c1d0800f004a00b4028820922aa008c26f84e700661eec5a34033806614142d080a300a500ce84980db016500b603f849c804b008c00b83a30742003c105806f21b211cc3cd8fb10416044401680530eae028c2a880b680470e8c00b83a1001e082c03790d90526008c3cd834e80470e8c00b83a1001e082c14984e300de2ce42f085df0bc63ec4088802d22b2014c970916a801f005c1d083a3001e11ec031806f00460304a8c80e0801f03740078fb1002e0e8c1d0802501821e6c239802d008a318c15d804900a21fa4018402d839e42ba007c0dd0746009400b83a101820a4c04784df012213fca8c802d18c600cc02f87ed01662cd4b46872900ce003c03388f081c30244a45849c81bb005c1d183a1004a03041a7860d011e0246a45807fa24a128a012c02529f6070a012c3a3002e07cc857820110ba09bc00b82011646070c0ba85ad073e11cc0da82ed0df9005e00b806f002e00940ba80fa804b005c00083a1167219648c490b0802f000400b806300fe0e841a784770f3600948c4839f0e0a037a03fc0170122037427380b902e601fc04285aa81bb005c03180250122138c1d085550d9e037406fc74500d503761d087030b4e5b6c06dc72900d502461d1828c80c711ec26c82d3012205cc362825d0aaa22ea012c3a3004a018c36787bb0aaa023e0d086f680c700941d180170526018c184830101fe155426f817300fe16ac3e180a280c7005c01286f700c601fcba1855480ff05cca318b4880c7139c4bd82ed0b5605cc2aa4025802e0e8423b834f0b46009400d832d2aca02dc0264045869e1c141cf81b500fe02da012c01707420d3c2d1847708e60e8c031844d00fe178c0da81b3073e01341978025011e101c479804502ad023e2f1860f036612943d8957b02ad009623b86f7092a009203fc6cb0df9018e1d0834f08e60e8c019847322b2125466b8477004900ce2fb86cf0df9005e1cc8016804b0c4401840178746005c23d90af052a07740ed8025215611cc0198fb10f9e023c1d084e32dbe178c958878317460bec5c780db094a476c33e96a90e4e0f240a0806700fe091c0318a4c811f0e8c00b847b08ee00cc857847308ce023c37b915903ba076c00d83a321560a0406e8ae70c06036cbf68239094903762e381b5036617cc1d097bd29a6019c38787270c3a1d3444481ff109a1ac2047c3a3002e11ec0198fb1215e42ac239849507424c8c3c187270dea00c429192a52df201aa019c3a1069d005e1cc85ad09fe005c25084e30061005e1d183990b561f0c2d6850d09fe0e843d888f70066023c07f801b09c647541738ba3053a06cc00b80dc80670e642d684ff0e060e5401940dd8b2e056201ac5c30b8200d44e282aa81af0c9449186b481ab0004597800101aa263c00085c105822fb206ac001182216f44c740cda9b2023ca6f802c8197000432440c393c610744d940c18052007410840bd8bc20bb43ac40b7898e1d5cb5e40b3990617ea057c017273a131ca9940a1800252fc00380a081530eb42d740a58e3a0ec43a788890fbe5e640b5913a80630004415803106da04f2018c0011056001c1b98030813b07ecbd4870114a6496400387450082026e05380010b8252fa04ac475233100e60008a3f0072001c557409182ea0f5a01cc00100710236000884281171c6ca204087800251b2042c4b91355020e424860880ff5e1c03f81e303ce2b2a03fcaa903c62c3203ac11d257901c60008a2280d70004a4a4057874e0136591839e8007000c02686f72a8613049b986570cb21de41f0805109061ebc16180692dbe015c56985e3171e014c35f8b810002005c39c40698b460fbc3104057858618842d490b703e62172029c3a702220e7a001c001009e47dc25a863324b21de408784ff00064fc402986bf009a015c21d873880af013c8fb84b50c6649643bc810f09fe000c9f880530e52015c0f981f72929015e027863323ee043c1f0816e80a71c34849810316e9013ea7c8f692321000e25a804f00ae13b407191f724b2014425a877907c218cc027804d00ae5b6c59a8017021e2d9456980530a925a342a38b8100d2000cbd49494800719f4001823f024501a635f966c80a7013c02980578d8a2652029c4b523ee1de4319810f255a0f8492c851f0e0a013402785a32db61ebc1cf834304f1013e25a91f70ef2178cae8404d8d825482021c0010e71010600080668077073c1d0829b0d8a0a82011c1cf0422001c9f94015802a263a00fc193030100562e085bd002a2fb46088c0717a211ec0c784ff25565f5c93e8bfb0b8e007c610841d004630ac02582928047308461786eb0bb6175c3198c18803f16f46088015180e17045f684ff24fa178c23d86bf0daa30ac0cf8b31009e007c85484530116047a00fc6390b8200545f68c0717a2) (q (ReplayFast.packedGroup 6 0x1d2004c593006100160028b4f0b22001436880410372004404d8009000a1b742f084230db6005c3dd8b310015005e0dc8011074d002600286db0bc21b4448384230e5a2624004400b991e5c92004c1ad0051001600280090b2a0c5a002c0092e4a12ec00280b900160074bb7400b800a1eec005934900220024b9285e10d8254ac00b400580125c9402680092e4a159c00585e10036009c38187310eaa169c57592db0009009e00497250ace002c25d85e10eb202f405f80e300020f04a7d8c7080370024b9284bb0e022284019400588ce159c0ab80e30102071c0f680670cae0012005c0092e4a12ec00483170b2a004401580092e4a002c0c783850bc21b04bc983170b224b4c090940b2ede03a400d88fb0546009a015c00b0db20024b92831702a625f43dd806d06d61654015400b80125c9400585e12a5613743408011062e054cbc9922f003a0bac2c8940b04ea01aa019c0bd0dc5002e0049725001612ec019890680175c9418b85e10e061c942d38011001653e2019c0090bc21d6405e81ad14621b8a005c59105fd00262f0800b2f2600cc01a803f036e1c0c0044035801606e400885e12f26053c3dd80350e061c042d3803b0c3639a40408f690f2a0bfc3eb82188077054400540358016054433b403389621784a7b88d305ca323a013c2cb074d002e000802700161b346474027801617843ac87030d9a1b3c57581c11731002e013800b03821784a2587590e062bac0d1808100ce169c0e391f925b6119c002c061000a020c01c880118562fec05583bb0d59002e00585e105da1e1430d836b0b2a0554015c23f00d5002e0728c4500160e8c976400b81ca17843ac870305c2169c260800a804f178401385ab0b4e068c381875900530e4c21040278006130401380290dc5002e2f08b9900162c7c5754029838206fc04040278982178456b80bd0db200443818aeb00520e8c90f8027008a120a014c4c1017a178456b86d900ce1c0438282eb0006504c0149433092500a600885e1074e53ec01580291ed2195a015c1050ede1972014c0110bc2129420483132b2e07cc035401d8bc2063ca9586e2803318cc00f40178bc2138448380170e8617842708907002e06b436386f51312000c20680610c321654033803907fa0064a2c868328ed00667fd8fdf07a23db200bc34b2439000e01a8017006600ec2d385e1002e00cc01d80350b5a169c2ef85e3244a00040018029004e007431a970b2ece5c2432b83a107460e5c86c8b7b171e1bdc30989950d961d2439c4003802e00cc01d80350b4e177c2f185ad0006001c0628b8f0dee265417587fd2a62010c46b802a8007006400b8035244a00cc01d85a70002000c30984e90112478453e4003802e00cc01d80350b4e177c00c800322b24e9c42780512d06103a01ad4b50069010e32f86570c6a1bea01dc4ff252500d60198019000656fca7c8620802f000c02080170b2200cc2ca954a802f005c00c861e802f00d42f686cf002e265437b4017802e00d42f58048806b00d400b803b0086014ca988003006603148578007003206bc0da81b3074e0e7c384804f0cad014e00b95310006031485780350086001c00c97072e1618948b781af036a015a027c33102b5010e00b86130dee131c02185e9171d010e00b86130dee0c2400180430bda2d1a024c5ed171d010ea9886f7060a42bc26380070dfe45640d781b5274e213c13691c7074e50841cf40178092005c021404d89d22d1a024c043006a01242f585ed20fe289406986f6809300d4001803b2172129a021c03500860124363907703ea184c37b4049808600d4001939d094e00ea021c035003201ac00881f500761bdc0d98613195900eeb0e916f125500d69a18035006603ba01ac003008100ce00c84e300665c94b91952b00061d92019c0192a56138c0578033274e000c66b809d002d00ce00c952b09c6000c01984a10fd211c41f08fb10f3612fc32a805103a2003c958892b22b22e3c161969116e60e9c0338de106863974418403389c60b1437b40198066186437b80e52a8600d400c8003000206fc2c882c5017e019c26084a1092500ce01986170b3500ce00080032a52186c019803500ce03ba019c795006500d601a86190e9100d62ca859b0c35006695a8019000e0344000833301aa00d4418401980760064001861b0b22010c0248bd700d501260218045813a01aa021c22b092500ee00c859a805b1c6438f8d648033000c27186170c3213840df81c1017e00643ca802c8067013c455402d80d60c0410f4019805a06fc27181e102f20064b84402d8006138c115802d0c2e13842718b39042e16a2016c4e301dd009600088c48007016c319800309c654ac0168025000e0c1432b97110612100412e897b035e023c1d386b90099009601686c5279600b400184e30d8a025401280bf2e460c2c02e8002804b000c27184a108f654ac3f480250d825872012c02d060e000c20084090c66138c01280d7030900b6958800384d6000a011c37301a9005e1d2806a800718cc92c86bf002e000c35e935329660e54011870d25a21b040214023922e4a4a001c0230dee13a412e86330d8a195c001810f2d96021448d4023804618cc92c86570006043c9ee86c105a21dc49f880012311008e31986bd0d86496415b8023171e00ecb424023a4b2) (ReplayFast.packedGroup 6 0x1c031402f8022002405683e5012900661d080190b86007e032836d008500660128011802a00e400480950056007c008802f010200149a0800b0b6e0214036806100ca021c38f84fb0636006402e824100690046004802b0072025400881270b0630d4473803507e6002c2db8069009a00b65a080868023007c004802b002a00e404a802d00e200d4008807300a201f403a8057008e016c037405189c600e403b85c700561a0c3a68889106a2364028931c80ef13fc271802b0d06188493693f124fa119c9108041093e149a039c02b007201c401a802d001616dc03480bd017e1d7cba3874c802300ac01c8071006a1a0c03b8073001616dc03480bd002101ce004801f002a01cc04a4077803e002400a8095010e16dc005807389fe1b7c0bf927d08f6184c06740719042002200fc0091042002404a801f11ce002c2db83a1264a514a026c683012a0134008401f806a00ac00a8039012a007c0178005001616dc042806100ae019200fc02b007200d4341801f008201c400786de80e3002c2db8069017a060c030401f806a00e4038801f001616dc030800b0b6e00240158683012a173c0088037010d007e00f800880e3002403485b70016007e00780990eba007a00ac3a30029007604385c3011d005600a801d00970254056800500d2170c03c401d80560054038801d074a012a038c0730b8601b2025c04b0b860092025c0390e320224043805d099e02a200ec095015a002400183e4802b0054048800a802b00240158039012a239c002808d005a005403b804b00e20064a018035003a000404f404b800a012a00ac095000a023400a804b809601fa00ac095000a00041e180a100f61b7c052801480f7002404a88e7028e001401580b900f60064a01900280ff138c8ac40598002017a004c001001201642e0951080b300241b6807e8013002402c800700ca1704041408d817602c202cc08d0b82016200cc0951042029c00286eb00321bac04a80a7000a1b7a04ac095001202da028c0510081025600380af00020db45f440918b6e028a040c0050d820244040973b0b22029a048d73b0182025c017809106da1f7404a4097ae76030404b85c10111030600285b500150206a94875b01b1018e004806680830004040800906da018c00385fe805300a40204031805200c202dc02900b5013e014804e817f00a406140bd805227ba01cc029007102e60148226802b00a400a40b780520f9a059c029061d02be014955a815b00a407740a780520a42051c029014d02860148de0813f00a4a60409d8052226a04dc02916fd025e0148cdc812b00a45ed409380522bd2048c02916b9023e0148cfc811b00a44a440898052271a043c02914250216014895c810700a45b740818052309a03fc02917d901f60148b1680f700a46da4079805233fa03bc02918dd01d60148d6480e700a46214071805231b2037c029176101b6014899c80d300a450a4067805229da032c02912ed018e0148ab080c300a44f1405f8052263a02cca87005300040144041800255b201bc59100bd00d60468007006900c64c7872313c500a6033806100521cec3198031008208ac02c80370b7e028202cc1f300b229aa020c03100c200a40fc804104a500c60188029028629ca030c0710083001c39d80410142170401f4041800e002401480d103ee081c4e28a6b018d00de39d8025000e0102014c0370e76021c003808c80230074a4e400b8022002c968802880bf0e8c07c40118016018400885bd00bd0186000845080bf0004005896b06da2612005c061000e017c00580070012024a030c001000e0024522405f80122a6a024c591119a0124040405d8d121a7c01c402b80aa00aa02cc20100b1016e0178007156a07946d340598d6608aa011c0230f4d0036011800c805700044d2400986e60024968802a80130024015c02b06fe0352015c2430055015e38f806480ab10ec968803080a718e404b40238002014c011837b06fe22d400388a480a70dd4011c02300124b44011c07d00f6227c02a85bd0b82170c48e890111ea0014473892d121e1c6c01188b100ae249ca3883ad00a5015e01188b100aa227c2de891d000a24b42e188f50b822404473890f0e3613fc03c807b074649f447085c70719008e02a889f0b8224042e188f5004624a403e807700f60bdc15887c70f9244ac41f886100b21ac4470892708f623bc45c89212c4a114a02ac89f0b6e2452011c89f00aa000c4908023124e015c92988b110a60e8c3f2805911c1008e02d8915113e008c02f83a7001e017202fc05b122a227c025805d8b8623d202dc5b7113d016603c807b24ae4a8c464802f1259008e0038023115900461b6801080af494c42987c900ae016446480071159016603b807b0565015e03b807b24bd01562de891c80a70e8c4704037800200da028c3f3095500d60438035173d013eb0f83831ac901361178168808b2f7c022404983821394b414045816a0164202811b25860332021c0010191008e1bc802280830004227403f800220c201dc0010c3900d60009476805b1c4c016403383de0d5a015c0012b2500a600087ac804f1a24b2f401d8c522224445888d106a20dc3b1869d276a10e4377401b875e0872008c01100122e5a008c73b0021005e27e807307ed00460008334801300243a4400b8b26))) (q (q (ReplayFast.packedGroup 4 0x25400685b7001600240158695008218ac2c892c307e6192c41a88592b8a00a2009c591192900360018065001a5444bda806a801b021c004802b104200d434a80410022018404e848b0a22025430380690e3600341fa801310ae1bc41e6810a80271c6c825883f01161d34b1985d108d5003638d86950c56192c2ec94d1007a20cc26a82d72096022c3a6800d0b8900460018009012a4cf42c187cd09fa30d43998015016a004408a8b1c8023002404a801511ce002c2db8011006a30d41f9800300da005c00e804100420214009876d00c9007639984fd0c72008441340178012025400a88e7001616dc2c180b500061ccc27e87cd0abe005c53a805f15b600661b68064802b004400187330012025461a84fd0f9a160c99e80ad0276489423f86392cae2c7409940118012025461a85830006101420180ad0ef61582001c009012a004405685530022012c00a8039012a0064001801d0056017401380b3012600bc9da883710b65712017c011012a02b400280190006007401c8009028e009c01580b3002a024c317804105b200bc0038024805f00ac02e806705ea41bc7f240278022025400c8003003a0024056802b00ba00e402587190b860184267818709e6216c2e387ff106e02ac02082d923ee0fcc013856b0d6d006600c802e808f) (ReplayFast.packedGroup 3 0x5ab408e8018801f0034004802b0022025400785910092004c0bf81c5001616dc043806d00d202f441080350d2a016400885b700c21c6c04e86a9012a181c40783b1111222343ef87632f325da40b385af0de2135426582cf0046088c2cc400f8d7e000a006c3a1000600240358a4b006a003c04a800d00560044024801300660a64029800b0b6e01840438069010a1c6c34a801b0085003e04a800f001100360048095001a003e0078036801b0e84004800d104200d2006c0cb0082025400685b700160014004802b00221a5400a806f01361c6c00b83f30b224b0a00bc62b0c964d34419846720964a5493640158746)) (q (ReplayFast.packedGroup 2 0xe01f8007003d00060078041001a00240088003012a164402280350c56000400584ff000a28d49a492c32f66004c3dc849508ce013c07b93f10b8e4d5c01d4001812a00242c8800f008a00d4006802b002216dc030806d09f6000402f831d002a1a540164015808200d4008803100be002404a8bbb07e6) (ReplayFast.packedGroup 0 0xaa000400185c3004a000400185c3008d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40981 : (runProg 6 (evenMask 217) (s40981,get4 s40981 0) p40981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h69 h76 h78 h94 h96 h100 h116 h119
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s40981 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3656,Z7779,(R u1 Z4 1)⟩,⟨Z906,(R Z5044 u78 78),Z906,Z906⟩,⟨Z1744,Z5482,Z1744,Z1744⟩,⟨Z2451,Z6818,Z2451,Z2451⟩⟩,⟨⟨Z267,Z3868,Z267,Z267⟩,⟨Z1023,Z5152,Z1023,Z1023⟩,⟨(R Z1919 u69 69),(R Z5665 u100 100),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2668,(R Z6980 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z428 65),Z4583,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1215,Z5276,Z1215,Z1215⟩,⟨(R u121 Z2117 121),Z5753,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2955 121),Z7243,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z653,(R Z4956 u78 78),Z653,Z653⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5389,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R Z2267 u12 12),Z5836,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3385,Z7490,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3732,(R Z7815 u116 116),(R u65 Z26 65)⟩,⟨Z941,Z5071,Z941,Z941⟩,⟨Z1787,Z5501,Z1787,Z1787⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6861 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z312 7),Z4126,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1074 u69 69),Z5175,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5681 u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2684,(R Z7032 u116 116),Z2684,Z2684⟩⟩,⟨⟨(R Z491 u78 78),Z4687,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u121 Z1268 121),Z5318,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2177,Z5770,Z2177,Z2177⟩,⟨(R u57 Z3033 57),Z7294,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4991 u78 78) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5407,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2334,Z5858,Z2334,Z2334⟩,⟨Z3446,(R Z7562 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3786,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,Z5092,Z969,Z969⟩,⟨Z1823,Z5539,Z1823,Z1823⟩,⟨(R u121 Z2551 121),Z6890,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z334,Z4286,Z334,Z334⟩,⟨(R u94 Z1110 94),Z5200,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z5699 u100 100),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u119 Z2853 119),Z7109,(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨Z545,(R Z4915 u78 78),Z545,Z545⟩,⟨Z1322,(R Z5356 u100 100),Z1322,Z1322⟩,⟨Z2216,Z5789,Z2216,Z2216⟩,⟨(R (R Z3092 u58 58) u64 64),Z7378,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z802 76),(R Z5007 u78 78),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1600 u96 96),(R Z5444 u100 100),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6720,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3521,Z7657,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3832,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z985 28),(R Z5132 u100 100),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1839,Z5576,Z1839,Z1839⟩,⟨Z2613,Z6925,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z366 71),Z4415,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5233,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2064,Z5717,Z2064,Z2064⟩,⟨(R u119 Z2873 119),Z7184,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z4937 u78 78),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R Z1388 u92 92),Z5373,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2237,Z5814,Z2237,Z2237⟩,⟨Z3326,Z7456,Z3326,Z3326⟩⟩,⟨⟨Z864,(R Z5026 u78 78),Z864,Z864⟩,⟨(R u65 Z1692 65),Z5465,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2430,(R Z6777 u116 116),Z2430,Z2430⟩,⟨Z3593,Z7713,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,Z7788,(R u1 Z12 1)⟩,⟨Z911,(R Z5049 u78 78),Z911,Z911⟩,⟨Z1757,Z5487,Z1757,Z1757⟩,⟨Z2459,Z6832,Z2459,Z2459⟩⟩,⟨⟨Z286,Z3882,Z286,Z286⟩,⟨Z1049,Z5156,Z1049,Z1049⟩,⟨(R Z1923 u69 69),(R Z5669 u100 100),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2672,(R Z6990 u116 116),Z2672,Z2672⟩⟩,⟨⟨Z440,Z4598,Z440,Z440⟩,⟨Z1227,Z5293,Z1227,Z1227⟩,⟨(R u121 Z2125 121),Z5757,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2962 121),Z7258,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z663,(R Z4960 u78 78),Z663,Z663⟩,⟨(R (R Z1469 u30 30) u61 61),Z5393,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2274,Z5842,Z2274,Z2274⟩,⟨Z3412,(R Z7510 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,(R Z7828 u116 116),(R u65 Z33 65)⟩,⟨Z945,Z5078,Z945,Z945⟩,⟨Z1791,Z5505,Z1791,Z1791⟩,⟨(R u57 Z2509 57),(R Z6867 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4162,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,Z5181,Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R Z5687 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2719,Z7060,Z2719,Z2719⟩⟩,⟨⟨(R Z517 u12 12),Z4723,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1276 121),Z5322,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5775,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 Z3047 121),Z7303,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4995 u78 78) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1553,Z5412,Z1553,Z1553⟩,⟨(R (R Z2344 u110 110) u125 125),Z5864,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3470,Z7598,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z973,Z5097,Z973,Z973⟩,⟨Z1827,Z5543,Z1827,Z1827⟩,⟨Z2576,Z6895,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z338 7),Z4307,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 Z1119 94),Z5204,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2030,(R Z5703 u100 100),Z2030,Z2030⟩,⟨(R u119 Z2857 119),(R Z7126 u116 116),(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4919 u78 78),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1346 28),(R Z5360 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2221,Z5794,Z2221,Z2221⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z7392,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5011 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1604 u96 96),(R Z5448 u100 100),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2402,Z6741,Z2402,Z2402⟩,⟨Z3534,(R Z7671 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3839,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z989,(R Z5137 u100 100),Z989,Z989⟩,⟨Z1879,Z5581,Z1879,Z1879⟩,⟨Z2637,Z6938,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z370 71),(R Z4490 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),(R Z5256 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2076,Z5729,Z2076,Z2076⟩,⟨(R u119 Z2877 119),(R Z7200 u116 116),(R u119 Z2877 119),(R u119 Z2877 119)⟩⟩,⟨⟨Z620,(R Z4943 u78 78),Z620,Z620⟩,⟨(R Z1392 u92 92),Z5377,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2241,Z5818,Z2241,Z2241⟩,⟨Z3352,Z7461,Z3352,Z3352⟩⟩,⟨⟨Z882,(R Z5031 u78 78),Z882,Z882⟩,⟨(R u65 Z1700 65),Z5469,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2434,Z6788,Z2434,Z2434⟩,⟨Z3613,Z7723,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R Z7794 u116 116),(R u1 Z16 1)⟩,⟨Z915,(R Z5053 u78 78),Z915,Z915⟩,⟨(R Z1761 u100 100),Z5492,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2479 u64 64),Z6849,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3886,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨Z1056,Z5160,Z1056,Z1056⟩,⟨Z1931,(R Z5673 u100 100),Z1931,Z1931⟩,⟨Z2676,Z7006,Z2676,Z2676⟩⟩,⟨⟨(R Z464 u12 12),Z4618,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1232 u96 96),Z5305,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2136,Z5761,Z2136,Z2136⟩,⟨(R u57 Z3019 57),Z7267,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4965 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u94 Z1475 94),Z5397,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u76 Z2281 76),Z5848,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3424,Z7532,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R Z7849 u116 116),(R u1 Z37 1)⟩,⟨Z952,Z5082,Z952,Z952⟩,⟨(R Z1814 u100 100),(R Z5521 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2535 121),(R Z6879 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4247,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5188,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5691 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z7069,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4905 u78 78),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1282,Z5326,Z1282,Z1282⟩,⟨Z2196,Z5780,Z2196,Z2196⟩,⟨(R u121 Z3057 121),Z7332,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4999 u78 78) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1566,Z5417,Z1566,Z1566⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5870,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3498,Z7613,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z977,Z5105,Z977,Z977⟩,⟨Z1831,Z5550,Z1831,Z1831⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6899 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),Z4334,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z5212,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,Z5709,Z2044,Z2044⟩,⟨(R u119 Z2862 119),Z7142,(R u119 Z2862 119),(R u119 Z2862 119)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4926 u78 78),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1358,Z5364,Z1358,Z1358⟩,⟨Z2226,Z5799,Z2226,Z2226⟩,⟨(R (R Z3234 u61 61) u64 64),Z7419,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5015 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1614 32),(R Z5452 u100 100),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2418,Z6757,Z2418,Z2418⟩,⟨Z3563,Z7697,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3858,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1002,Z5142,Z1002,Z1002⟩,⟨Z1898,(R Z5653 u100 100),Z1898,Z1898⟩,⟨(R u119 Z2652 119),Z6948,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4510 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1191 32),Z5262,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2081 u100 100),Z5734,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R Z2900 u54 54) u55 55) u64 64),Z7206,(R (R (R Z2900 u54 54) u55 55) u64 64),(R (R (R Z2900 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z638,(R Z4947 u78 78),Z638,Z638⟩,⟨(R u28 Z1398 28),Z5381,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2245,Z5822,Z2245,Z2245⟩,⟨Z3359,Z7470,Z3359,Z3359⟩⟩,⟨⟨Z892,(R Z5035 u78 78),Z892,Z892⟩,⟨Z1706,Z5473,Z1706,Z1706⟩,⟨Z2439,Z6795,Z2439,Z2439⟩,⟨Z3620,(R Z7730 u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,Z7808,(R u65 Z21 65)⟩,⟨Z926,Z5058,Z926,Z926⟩,⟨Z1765,Z5497,Z1765,Z1765⟩,⟨Z2498,(R Z6854 u116 116),Z2498,Z2498⟩⟩,⟨⟨(R u7 Z305 7),(R Z4094 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1067,Z5166,Z1067,Z1067⟩,⟨Z1957,(R Z5677 u100 100),Z1957,Z1957⟩,⟨Z2680,Z7018,Z2680,Z2680⟩⟩,⟨⟨(R u76 Z480 76),Z4654,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1239 57),Z5313,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2154 46),Z5766,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3029 57),(R Z7276 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4973 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u94 Z1481 94),Z5402,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2295,Z5854,Z2295,Z2295⟩,⟨Z3430,Z7547,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3780,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z964,Z5086,Z964,Z964⟩,⟨Z1819,(R Z5527 u100 100),Z1819,Z1819⟩,⟨(R u121 Z2544 121),Z6886,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4266 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u94 Z1104 94),(R Z5196 u100 100),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2012 71),(R Z5695 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u119 Z2761 119),Z7077,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4910 u78 78),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u28 Z1302 28),(R Z5352 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2207,Z5785,Z2207,Z2207⟩,⟨Z3069,Z7362,Z3069,Z3069⟩⟩,⟨⟨Z758,(R Z5003 u78 78),Z758,Z758⟩,⟨Z1592,Z5426,Z1592,Z1592⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6715,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3505,Z7639,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3827,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z981 28),(R Z5128 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1835,Z5564,Z1835,Z1835⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6913,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z362 71),Z4362,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),Z5220,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2053,Z5713,Z2053,Z2053⟩,⟨(R u119 Z2866 119),Z7158,(R u119 Z2866 119),(R u119 Z2866 119)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4932 u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1384,Z5368,Z1384,Z1384⟩,⟨Z2233,Z5809,Z2233,Z2233⟩,⟨(R (R Z3260 u125 125) u128 128),Z7441,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5019 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1663 1),Z5460,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2426,Z6764,Z2426,Z2426⟩,⟨Z3570,(R Z7703 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3862,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1019 u116 116),Z5148,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1903,(R Z5658 u100 100),Z1903,Z1903⟩,⟨(R u119 Z2658 119),Z6967,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u65 Z421 65),Z4562,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1200 32),Z5270,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2089 57),Z5745,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),(R Z7225 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z4951 u78 78),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5385,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2253,Z5830,Z2253,Z2253⟩,⟨Z3376,Z7479,Z3376,Z3376⟩⟩,⟨⟨Z902,(R Z5039 u78 78),Z902,Z902⟩,⟨Z1724,Z5478,Z1724,Z1724⟩,⟨Z2446,Z6809,Z2446,Z2446⟩,⟨Z3647,Z7773,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3658,(R Z7780 u116 116),(R u1 Z5 1)⟩,⟨Z908,(R Z5045 u78 78),Z908,Z908⟩,⟨Z1746,Z5484,Z1746,Z1746⟩,⟨Z2452,Z6822,Z2452,Z2452⟩⟩,⟨⟨Z268,Z3875,Z268,Z268⟩,⟨Z1032,Z5153,Z1032,Z1032⟩,⟨(R Z1920 u69 69),(R Z5666 u100 100),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2669,Z6985,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z430 65),Z4586,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1220,Z5283,Z1220,Z1220⟩,⟨(R u121 Z2119 121),Z5754,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2956 121),Z7244,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z654,(R Z4957 u78 78),Z654,Z654⟩,⟨Z1447,Z5390,Z1447,Z1447⟩,⟨Z2269,Z5837,Z2269,Z2269⟩,⟨Z3386,Z7492,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3742,Z7823,(R u65 Z27 65)⟩,⟨Z942,Z5073,Z942,Z942⟩,⟨Z1788,Z5502,Z1788,Z1788⟩,⟨(R Z2505 u128 128),Z6863,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4130,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1075 u69 69),Z5176,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5682 u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2685,(R Z7051 u116 116),Z2685,Z2685⟩⟩,⟨⟨Z493,Z4702,Z493,Z493⟩,⟨(R u121 Z1270 121),Z5319,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5771,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z3034 57),Z7298,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4992 u78 78) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5408,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2336,Z5859,Z2336,Z2336⟩,⟨Z3447,Z7582,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z970,Z5093,Z970,Z970⟩,⟨Z1824,Z5540,Z1824,Z1824⟩,⟨Z2556,Z6892,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z335 7),Z4294,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u94 Z1113 94),Z5201,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u71 Z2021 71),(R Z5700 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u119 Z2854 119),(R Z7116 u116 116),(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4916 u78 78),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u94 Z1331 94),(R Z5357 u100 100),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2217,Z5790,Z2217,Z2217⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7381 u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5008 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R Z1601 u96 96),(R Z5445 u100 100),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6724,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3522,(R Z7658 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z986,(R Z5133 u100 100),Z986,Z986⟩,⟨Z1842,Z5578,Z1842,Z1842⟩,⟨Z2623,Z6928,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z367 71),(R Z4474 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),Z5234,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2070,Z5723,Z2070,Z2070⟩,⟨(R u119 Z2874 119),Z7185,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨Z599,(R (R Z4940 u78 78) u100 100),Z599,Z599⟩,⟨(R Z1389 u92 92),Z5374,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2238,Z5815,Z2238,Z2238⟩,⟨Z3335,Z7457,Z3335,Z3335⟩⟩,⟨⟨Z875,(R Z5027 u78 78),Z875,Z875⟩,⟨(R u65 Z1694 65),Z5466,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2431,Z6779,Z2431,Z2431⟩,⟨Z3594,Z7714,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R Z7789 u116 116),(R u1 Z13 1)⟩,⟨Z912,(R Z5050 u78 78),Z912,Z912⟩,⟨Z1758,Z5488,Z1758,Z1758⟩,⟨Z2463,Z6834,Z2463,Z2463⟩⟩,⟨⟨Z289,Z3883,Z289,Z289⟩,⟨Z1050,Z5157,Z1050,Z1050⟩,⟨Z1924,(R Z5670 u100 100),Z1924,Z1924⟩,⟨Z2673,Z7001,Z2673,Z2673⟩⟩,⟨⟨Z459,Z4602,Z459,Z459⟩,⟨(R Z1229 u96 96),Z5296,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2126 121),Z5758,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2963 121),Z7261,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4962 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5394,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u76 Z2275 76),Z5844,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3413,Z7518,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3756,(R Z7830 u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨Z947,Z5079,Z947,Z947⟩,⟨Z1802,Z5506,Z1802,Z1802⟩,⟨(R u57 Z2512 57),Z6874,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4182,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,Z5182,Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R Z5688 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2738,Z7061,Z2738,Z2738⟩⟩,⟨⟨(R Z518 u12 12),Z4730,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1277 121),Z5323,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z5776,Z2189,Z2189⟩,⟨(R u121 Z3048 121),Z7309,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4996 u78 78) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u32 Z1554 32),Z5413,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5866,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3471,Z7602,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3801,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z974,Z5099,Z974,Z974⟩,⟨Z1828,Z5545,Z1828,Z1828⟩,⟨(R (R Z2581 u54 54) u58 58),Z6896,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z339 7),Z4310,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1125 u118 118),Z5206,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2036,(R Z5705 u100 100),Z2036,Z2036⟩,⟨(R u119 Z2858 119),Z7137,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4921 u78 78),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1347 28),(R Z5361 u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2222,Z5795,Z2222,Z2222⟩,⟨Z3211,(R Z7393 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z823 1),(R Z5012 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1605,(R Z5449 u100 100),Z1605,Z1605⟩,⟨Z2404,Z6751,Z2404,Z2404⟩,⟨Z3545,Z7674,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z164,Z3840,Z164,Z164⟩,⟨(R u28 Z990 28),Z5138,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1893,Z5582,Z1893,Z1893⟩,⟨(R Z2638 u55 55),Z6939,(R Z2638 u55 55),(R Z2638 u55 55)⟩⟩,⟨⟨Z386,(R Z4494 u100 100),Z386,Z386⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5258,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R Z2077 u100 100),Z5730,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2878,Z7202,Z2878,Z2878⟩⟩,⟨⟨Z621,(R Z4944 u78 78),Z621,Z621⟩,⟨Z1393,Z5378,Z1393,Z1393⟩,⟨Z2242,Z5819,Z2242,Z2242⟩,⟨Z3353,Z7463,Z3353,Z3353⟩⟩,⟨⟨Z885,(R Z5032 u78 78),Z885,Z885⟩,⟨(R u65 Z1701 65),Z5470,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2435,(R Z6791 u116 116),Z2435,Z2435⟩,⟨Z3614,(R Z7725 u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,Z7798,(R u1 Z17 1)⟩,⟨Z916,(R Z5054 u78 78),Z916,Z916⟩,⟨(R Z1762 u100 100),Z5493,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2485,Z6851,Z2485,Z2485⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R Z3927 u100 100),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨Z1058,Z5163,Z1058,Z1058⟩,⟨Z1937,(R Z5674 u100 100),Z1937,Z1937⟩,⟨Z2677,(R Z7007 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u76 Z469 76),Z4642,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1233 u96 96),Z5308,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u46 Z2141 46),Z5762,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z3020 57),(R Z7270 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4969 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u94 Z1476 94),Z5398,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u76 Z2284 76),Z5850,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3425,Z7536,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z954,Z5083,Z954,Z954⟩,⟨(R Z1815 u100 100),(R Z5522 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2538 121),(R Z6881 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4254,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5190,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R Z5692 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7073,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4906 u78 78),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1288,(R Z5328 u100 100),Z1288,Z1288⟩,⟨Z2198,Z5781,Z2198,Z2198⟩,⟨(R u121 Z3058 121),Z7337,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5000 u78 78) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1579,(R Z5419 u100 100),Z1579,Z1579⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5871,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3500,Z7615,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z87,Z3809,Z87,Z87⟩,⟨(R u28 Z978 28),Z5108,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1832,Z5556,Z1832,Z1832⟩,⟨(R (R Z2586 u54 54) u58 58),Z6903,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z343 7),Z4342,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),Z5213,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2047,Z5710,Z2047,Z2047⟩,⟨(R u119 Z2863 119),(R Z7143 u116 116),(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4927 u78 78),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1378,Z5365,Z1378,Z1378⟩,⟨Z2228,Z5800,Z2228,Z2228⟩,⟨(R u119 Z3254 119),Z7437,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5016 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5454,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2420,Z6759,Z2420,Z2420⟩,⟨Z3564,Z7698,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3859,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1008,Z5143,Z1008,Z1008⟩,⟨Z1899,(R Z5654 u100 100),Z1899,Z1899⟩,⟨Z2655,Z6955,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z398 1),Z4518,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1193 32),Z5263,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2082 u100 100),Z5736,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7211,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z641,(R Z4948 u78 78),Z641,Z641⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5382,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2247,Z5825,Z2247,Z2247⟩,⟨Z3372,(R Z7472 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z894,(R Z5036 u78 78),Z894,Z894⟩,⟨Z1712,Z5474,Z1712,Z1712⟩,⟨Z2440,Z6799,Z2440,Z2440⟩,⟨Z3642,Z7769,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R Z7810 u116 116),(R u65 Z22 65)⟩,⟨Z935,Z5062,Z935,Z935⟩,⟨Z1771,Z5498,Z1771,Z1771⟩,⟨(R (R Z2501 u110 110) u128 128),Z6856,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4113 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1070 u69 69),Z5170,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1963,(R Z5678 u100 100),Z1963,Z1963⟩,⟨Z2681,(R Z7020 u116 116),Z2681,Z2681⟩⟩,⟨⟨(R u76 Z481 76),Z4666,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1242 57),(R Z5315 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2160 u58 58),Z5767,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3030 57),Z7279,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4976 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1485,Z5403,Z1485,Z1485⟩,⟨(R u46 Z2304 46),Z5855,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3441,(R Z7550 u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3782,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z966,Z5087,Z966,Z966⟩,⟨Z1820,(R Z5528 u100 100),Z1820,Z1820⟩,⟨(R u121 Z2547 121),Z6887,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4274,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1105,Z5197,Z1105,Z1105⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z5696 u100 100),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨Z2764,(R Z7080 u116 116),Z2764,Z2764⟩⟩,⟨⟨Z531,(R Z4911 u78 78),Z531,Z531⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5353 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2210,Z5786,Z2210,Z2210⟩,⟨Z3071,Z7366,Z3071,Z3071⟩⟩,⟨⟨(R u32 Z774 32),(R Z5004 u78 78),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1595,Z5428,Z1595,Z1595⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6716,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3506,(R Z7641 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3828,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,(R Z5129 u100 100),Z982,Z982⟩,⟨Z1836,Z5566,Z1836,Z1836⟩,⟨(R (R Z2610 u116 116) u122 122),Z6919,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z363 71),Z4366,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),Z5221,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2055,Z5714,Z2055,Z2055⟩,⟨(R u119 Z2868 119),(R Z7168 u116 116),(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4934 u78 78),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1385,Z5369,Z1385,Z1385⟩,⟨Z2234,Z5810,Z2234,Z2234⟩,⟨Z3318,(R Z7442 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z854 65),(R Z5020 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),Z5462,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2427,Z6772,Z2427,Z2427⟩,⟨Z3586,Z7705,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3863,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5149,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1905,(R Z5661 u100 100),Z1905,Z1905⟩,⟨Z2659,Z6973,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z422 65),Z4570,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1205,Z5271,Z1205,Z1205⟩,⟨(R u57 Z2095 57),Z5748,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2941 57),Z7227,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z4952 u78 78),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5386,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2254,Z5831,Z2254,Z2254⟩,⟨Z3378,(R Z7481 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z903,(R Z5040 u78 78),Z903,Z903⟩,⟨Z1726,Z5479,Z1726,Z1726⟩,⟨Z2448,Z6811,Z2448,Z2448⟩,⟨Z3649,(R Z7774 u116 116),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,Z7783,(R u1 Z6 1)⟩,⟨Z909,(R Z5046 u78 78),Z909,Z909⟩,⟨Z1755,Z5485,Z1755,Z1755⟩,⟨Z2453,(R Z6827 u116 116),Z2453,Z2453⟩⟩,⟨⟨Z269,Z3880,Z269,Z269⟩,⟨Z1044,Z5154,Z1044,Z1044⟩,⟨(R Z1921 u69 69),(R Z5667 u100 100),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2670,Z6987,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z431 65),Z4590,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1221,Z5285,Z1221,Z1221⟩,⟨(R u121 Z2121 121),Z5755,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2957 121),(R Z7246 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4958 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1458,Z5391,Z1458,Z1458⟩,⟨Z2271,Z5838,Z2271,Z2271⟩,⟨Z3388,(R Z7499 u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3750,(R Z7825 u116 116),(R u65 Z31 65)⟩,⟨Z943,(R Z5076 u100 100),Z943,Z943⟩,⟨Z1789,Z5503,Z1789,Z1789⟩,⟨(R (R Z2506 u110 110) u128 128),Z6864,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z4131,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,Z5178,Z1076,Z1076⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5685 u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2686,Z7055,Z2686,Z2686⟩⟩,⟨⟨(R Z514 u12 12),Z4706,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1271 121),Z5320,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5772,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 Z3045 121),Z7299,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4993 u78 78) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5409,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2339,Z5860,Z2339,Z2339⟩,⟨Z3449,(R Z7586 u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,Z5094,Z971,Z971⟩,⟨Z1825,Z5541,Z1825,Z1825⟩,⟨Z2560,Z6893,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z336 7),Z4298,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1114,Z5202,Z1114,Z1114⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z5701 u100 100),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u119 Z2855 119),Z7121,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4917 u78 78),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5358 u100 100),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2219,Z5791,Z2219,Z2219⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z7384,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z811,(R Z5009 u78 78),Z811,Z811⟩,⟨(R Z1602 u96 96),(R Z5446 u100 100),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u46 Z2370 46),Z6732,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3524,(R Z7665 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨(R u28 Z987 28),(R Z5135 u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1843,Z5579,Z1843,Z1843⟩,⟨(R Z2634 u55 55),Z6933,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4478 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R Z5247 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,Z5726,Z2071,Z2071⟩,⟨(R u119 Z2875 119),Z7193,(R u119 Z2875 119),(R u119 Z2875 119)⟩⟩,⟨⟨Z609,(R Z4941 u78 78),Z609,Z609⟩,⟨(R Z1390 u92 92),Z5375,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2239,Z5816,Z2239,Z2239⟩,⟨Z3341,Z7458,Z3341,Z3341⟩⟩,⟨⟨Z877,(R Z5029 u78 78),Z877,Z877⟩,⟨(R u65 Z1695 65),Z5467,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2432,Z6785,Z2432,Z2432⟩,⟨Z3596,(R Z7716 u116 116),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3690,Z7791,(R u1 Z14 1)⟩,⟨Z913,(R Z5051 u78 78),Z913,Z913⟩,⟨(R Z1759 u100 100),Z5490,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u46 Z2469 46),(R Z6837 u116 116),(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨Z292,Z3884,Z292,Z292⟩,⟨Z1053,Z5158,Z1053,Z1053⟩,⟨Z1925,(R Z5671 u100 100),Z1925,Z1925⟩,⟨Z2674,Z7002,Z2674,Z2674⟩⟩,⟨⟨(R Z461 u12 12),Z4614,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1230 u96 96),Z5301,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2128 121),Z5759,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7262,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z705,(R Z4963 u78 78),Z705,Z705⟩,⟨(R (R Z1471 u30 30) u61 61),Z5395,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u76 Z2278 76),Z5845,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3415,(R Z7520 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3757,(R Z7844 u116 116),Z35⟩,⟨Z948,Z5080,Z948,Z948⟩,⟨Z1805,Z5507,Z1805,Z1805⟩,⟨(R u57 Z2516 57),(R Z6876 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4183,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,Z5184,Z1088,Z1088⟩,⟨(R u7 Z1986 7),(R Z5689 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z7063,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z519,Z4731,Z519,Z519⟩,⟨(R u121 Z1279 121),Z5324,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2190,Z5777,Z2190,Z2190⟩,⟨(R u121 Z3055 121),Z7316,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4997 u78 78) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u32 Z1557 32),Z5414,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5868,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3472,(R Z7603 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3803,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z975 28),Z5100,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1829,Z5548,Z1829,Z1829⟩,⟨(R (R Z2582 u54 54) u58 58),Z6897,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4322 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,Z5208,Z1129,Z1129⟩,⟨Z2041,(R Z5707 u100 100),Z2041,Z2041⟩,⟨(R u119 Z2859 119),Z7138,(R u119 Z2859 119),(R u119 Z2859 119)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4922 u78 78),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1349 28),(R Z5362 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2223,Z5796,Z2223,Z2223⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),Z7400,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5013 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5450 u100 100),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2407,Z6755,Z2407,Z2407⟩,⟨Z3550,Z7682,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3841,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z997,Z5140,Z997,Z997⟩,⟨Z1894,Z5584,Z1894,Z1894⟩,⟨(R Z2639 u55 55),Z6942,(R Z2639 u55 55),(R Z2639 u55 55)⟩⟩,⟨⟨Z387,(R Z4506 u100 100),Z387,Z387⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5260,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R Z2078 u100 100),Z5732,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2897,Z7203,Z2897,Z2897⟩⟩,⟨⟨Z625,(R Z4945 u78 78),Z625,Z625⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5379,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2243,Z5820,Z2243,Z2243⟩,⟨Z3355,(R Z7466 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z887,(R Z5033 u78 78),Z887,Z887⟩,⟨(R u65 Z1703 65),Z5471,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2437,Z6793,Z2437,Z2437⟩,⟨Z3617,Z7727,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,Z7799,(R u1 Z18 1)⟩,⟨Z917,(R Z5056 u78 78),Z917,Z917⟩,⟨Z1763,Z5494,Z1763,Z1763⟩,⟨Z2487,Z6852,Z2487,Z2487⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4058 u78 78),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1060,Z5164,Z1060,Z1060⟩,⟨Z1951,(R Z5675 u100 100),Z1951,Z1951⟩,⟨Z2678,(R Z7014 u116 116),Z2678,Z2678⟩⟩,⟨⟨(R u76 Z470 76),Z4643,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1234 u96 96),Z5310,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u46 Z2143 46),Z5763,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z3021 57),Z7273,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4971 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u94 Z1478 94),Z5399,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u76 Z2287 76),Z5851,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3427,(R Z7537 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,Z5084,Z958,Z958⟩,⟨(R Z1816 u100 100),(R Z5525 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 Z2541 121),Z6884,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4255,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5192,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z5693 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u119 Z2757 119),Z7074,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4907 u78 78),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1290 28),Z5336,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2200,Z5782,Z2200,Z2200⟩,⟨(R u121 Z3059 121),Z7349,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5001 u78 78) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1590,Z5421,Z1590,Z1590⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5872,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3501,(R Z7616 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z979 28),Z5113,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1833,Z5557,Z1833,Z1833⟩,⟨Z2596,Z6905,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z344 7),Z4346,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),Z5215,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2049,Z5711,Z2049,Z2049⟩,⟨(R u119 Z2864 119),Z7153,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4929 u78 78),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1379,Z5366,Z1379,Z1379⟩,⟨Z2230,Z5805,Z2230,Z2230⟩,⟨(R u119 Z3255 119),Z7439,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5017 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5456,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2423,Z6760,Z2423,Z2423⟩,⟨Z3566,Z7701,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3860,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1017 u92 92),Z5145,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1900,(R Z5655 u100 100),Z1900,Z1900⟩,⟨(R u119 Z2656 119),(R Z6957 u116 116),(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨(R u65 Z415 65),Z4547,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1195,Z5266,Z1195,Z1195⟩,⟨Z2083,Z5738,Z2083,Z2083⟩,⟨(R u119 Z2914 119),(R Z7213 u116 116),(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨Z644,(R Z4949 u78 78),Z644,Z644⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5383,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2248,Z5826,Z2248,Z2248⟩,⟨Z3373,Z7475,Z3373,Z3373⟩⟩,⟨⟨Z897,(R Z5037 u78 78),Z897,Z897⟩,⟨Z1715,Z5476,Z1715,Z1715⟩,⟨Z2441,(R Z6804 u116 116),Z2441,Z2441⟩,⟨Z3644,Z7771,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,Z7812,(R u65 Z23 65)⟩,⟨Z938,Z5066,Z938,Z938⟩,⟨Z1773,Z5499,Z1773,Z1773⟩,⟨(R Z2502 u110 110),Z6858,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4114 u78 78),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1072 u69 69),Z5172,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5679 u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2682,Z7023,Z2682,Z2682⟩⟩,⟨⟨(R u76 Z482 76),Z4667,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1248 57),Z5316,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,Z5768,Z2164,Z2164⟩,⟨(R u57 Z3031 57),(R Z7285 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4977 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1487,Z5405,Z1487,Z1487⟩,⟨Z2310,Z5856,Z2310,Z2310⟩,⟨Z3443,Z7553,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3783,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z967,(R Z5090 u100 100),Z967,Z967⟩,⟨Z1821,(R Z5529 u100 100),Z1821,Z1821⟩,⟨(R u121 Z2548 121),Z6888,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4278,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u94 Z1107 94),Z5198,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2016 71),(R Z5697 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7093 u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z535,(R Z4913 u78 78),Z535,Z535⟩,⟨(R u94 Z1319 94),(R Z5354 u100 100),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2212,Z5787,Z2212,Z2212⟩,⟨(R u28 Z3080 28),Z7367,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R Z780 u12 12),(R Z5005 u78 78),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1597,Z5429,Z1597,Z1597⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6717,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3517,Z7652,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3829,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z983,(R Z5130 u100 100),Z983,Z983⟩,⟨Z1837,Z5570,Z1837,Z1837⟩,⟨(R (R Z2611 u118 118) u122 122),Z6923,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z364 71),Z4410,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),(R Z5223 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2058,Z5715,Z2058,Z2058⟩,⟨(R u119 Z2869 119),Z7173,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4935 u78 78),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1386,Z5371,Z1386,Z1386⟩,⟨Z2235,Z5811,Z2235,Z2235⟩,⟨Z3321,Z7453,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z856 65),(R Z5021 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),Z5463,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2428,Z6774,Z2428,Z2428⟩,⟨Z3589,Z7707,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3864,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5150,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1911,(R Z5663 u100 100),Z1911,Z1911⟩,⟨(R Z2663 u116 116),Z6975,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4581,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1209,Z5272,Z1209,Z1209⟩,⟨(R u121 Z2112 121),Z5750,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2946 57),Z7234,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R (R Z4954 u78 78) u100 100),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u28 Z1409 28),Z5387,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2256,Z5833,Z2256,Z2256⟩,⟨Z3382,(R Z7484 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z904,(R Z5041 u78 78),Z904,Z904⟩,⟨Z1729,Z5480,Z1729,Z1729⟩,⟨Z2449,Z6813,Z2449,Z2449⟩,⟨Z3651,Z7777,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3663,Z7784,(R u1 Z7 1)⟩,⟨Z910,(R Z5048 u78 78),Z910,Z910⟩,⟨Z1756,Z5486,Z1756,Z1756⟩,⟨Z2454,Z6831,Z2454,Z2454⟩⟩,⟨⟨Z270,Z3881,Z270,Z270⟩,⟨Z1046,Z5155,Z1046,Z1046⟩,⟨(R Z1922 u69 69),(R Z5668 u100 100),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2671,Z6988,Z2671,Z2671⟩⟩,⟨⟨Z436,Z4594,Z436,Z436⟩,⟨Z1224,Z5290,Z1224,Z1224⟩,⟨(R u121 Z2123 121),Z5756,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),Z7257,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z657,(R Z4959 u78 78),Z657,Z657⟩,⟨Z1461,Z5392,Z1461,Z1461⟩,⟨(R u76 Z2272 76),Z5841,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3390,Z7508,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3753,Z7827,(R u65 Z32 65)⟩,⟨Z944,Z5077,Z944,Z944⟩,⟨Z1790,Z5504,Z1790,Z1790⟩,⟨Z2507,Z6865,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z316 7),(R Z4142 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,Z5180,Z1077,Z1077⟩,⟨Z1977,(R Z5686 u100 100),Z1977,Z1977⟩,⟨Z2690,Z7059,Z2690,Z2690⟩⟩,⟨⟨(R Z515 u12 12),Z4715,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1274 121),Z5321,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5774,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z3046 121),Z7300,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4994 u78 78) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R u94 (R Z1547 u78 78) 94) u96 96),Z5410,(R (R u94 (R Z1547 u78 78) 94) u96 96),(R (R u94 (R Z1547 u78 78) 94) u96 96)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5862,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3469,Z7597,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3791,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z972 28),Z5096,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1826,Z5542,Z1826,Z1826⟩,⟨Z2570,Z6894,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z337 7),Z4306,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u94 Z1116 94),Z5203,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z5702 u100 100),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u119 Z2856 119),Z7123,(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4918 u78 78),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1341,(R Z5359 u100 100),Z1341,Z1341⟩,⟨Z2220,Z5793,Z2220,Z2220⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7388,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5010 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1603 u96 96),(R Z5447 u100 100),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2401,Z6733,Z2401,Z2401⟩,⟨Z3527,Z7668,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3837,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u28 Z988 28),(R Z5136 u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1871,Z5580,Z1871,Z1871⟩,⟨(R Z2635 u55 55),Z6937,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4486 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5248 u100 100),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2072,Z5727,Z2072,Z2072⟩,⟨(R u119 Z2876 119),Z7198,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z615,(R Z4942 u78 78),Z615,Z615⟩,⟨(R Z1391 u92 92),Z5376,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2240,Z5817,Z2240,Z2240⟩,⟨Z3351,(R Z7459 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z879,(R Z5030 u78 78),Z879,Z879⟩,⟨(R u65 Z1698 65),Z5468,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2433,Z6786,Z2433,Z2433⟩,⟨Z3609,Z7719,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R Z7792 u116 116),(R u1 Z15 1)⟩,⟨Z914,(R Z5052 u78 78),Z914,Z914⟩,⟨(R Z1760 u100 100),Z5491,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2472,Z6848,Z2472,Z2472⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3885,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1054,Z5159,Z1054,Z1054⟩,⟨Z1928,(R Z5672 u100 100),Z1928,Z1928⟩,⟨Z2675,Z7005,Z2675,Z2675⟩⟩,⟨⟨(R Z462 u12 12),Z4615,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1231,Z5302,Z1231,Z1231⟩,⟨Z2131,Z5760,Z2131,Z2131⟩,⟨Z3018,(R Z7263 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z707 7),(R Z4964 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5396,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2280,Z5846,Z2280,Z2280⟩,⟨Z3422,Z7531,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R Z7846 u116 116),(R u1 Z36 1)⟩,⟨Z950,Z5081,Z950,Z950⟩,⟨(R Z1813 u100 100),Z5508,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 Z2518 57),Z6878,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4210,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5185,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z5690 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z7066 u116 116),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4904 u78 78),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1280 121),Z5325,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z5779,Z2194,Z2194⟩,⟨(R u121 Z3056 121),Z7328,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4998 u78 78) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u32 Z1560 32),Z5415,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2347 u125 125),Z5869,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3489,(R Z7610 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3805,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,Z5101,Z976,Z976⟩,⟨Z1830,Z5549,Z1830,Z1830⟩,⟨(R Z2584 u58 58),Z6898,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z341 7),Z4330,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),Z5211,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2042,Z5708,Z2042,Z2042⟩,⟨(R u119 Z2860 119),Z7141,(R u119 Z2860 119),(R u119 Z2860 119)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4923 u78 78),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1355,Z5363,Z1355,Z1355⟩,⟨Z2224,Z5797,Z2224,Z2224⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),(R Z7409 u116 116),(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5014 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5451 u100 100),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2413,Z6756,Z2413,Z2413⟩,⟨Z3551,(R Z7683 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3854,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z999,Z5141,Z999,Z999⟩,⟨Z1897,Z5586,Z1897,Z1897⟩,⟨(R u119 Z2651 119),(R Z6944 u116 116),(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4507 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z5261,Z1182,Z1182⟩,⟨(R Z2079 u100 100),Z5733,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R (R Z2899 u54 54) u55 55) u64 64),Z7204,(R (R (R Z2899 u54 54) u55 55) u64 64),(R (R (R Z2899 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z637,(R Z4946 u78 78),Z637,Z637⟩,⟨(R u28 Z1396 28),Z5380,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2244,Z5821,Z2244,Z2244⟩,⟨Z3357,Z7469,Z3357,Z3357⟩⟩,⟨⟨Z891,(R Z5034 u78 78),Z891,Z891⟩,⟨(R u65 Z1704 65),Z5472,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2438,Z6794,Z2438,Z2438⟩,⟨Z3619,(R Z7728 u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R Z7801 u116 116),(R u65 Z19 65)⟩,⟨Z924,Z5057,Z924,Z924⟩,⟨(R Z1764 u100 100),Z5496,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2489,Z6853,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z304 7),(R Z4062 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1062,Z5165,Z1062,Z1062⟩,⟨Z1954,(R Z5676 u100 100),Z1954,Z1954⟩,⟨Z2679,Z7017,Z2679,Z2679⟩⟩,⟨⟨Z476,Z4646,Z476,Z476⟩,⟨Z1235,Z5312,Z1235,Z1235⟩,⟨(R u46 Z2147 46),Z5765,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3022 57),Z7275,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4972 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1479 94),Z5401,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2289 u100 100),Z5852,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3428,(R Z7544 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,Z5085,Z961,Z961⟩,⟨Z1817,(R Z5526 u100 100),Z1817,Z1817⟩,⟨(R u121 Z2542 121),Z6885,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4258,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1103,Z5193,Z1103,Z1103⟩,⟨(R u71 Z2010 71),(R Z5694 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u119 Z2758 119),Z7075,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4909 u78 78) u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u28 Z1291 28),Z5338,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2206,Z5784,Z2206,Z2206⟩,⟨(R u121 Z3060 121),(R Z7351 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z754,(R Z5002 u78 78),Z754,Z754⟩,⟨Z1591,Z5425,Z1591,Z1591⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6713,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3503,(R Z7628 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3826,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z980,(R Z5127 u100 100),Z980,Z980⟩,⟨Z1834,Z5559,Z1834,Z1834⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6906,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z361 71),Z4354,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),Z5218,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,Z5712,Z2052,Z2052⟩,⟨(R u119 Z2865 119),(R Z7156 u116 116),(R u119 Z2865 119),(R u119 Z2865 119)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4931 u78 78),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1381,Z5367,Z1381,Z1381⟩,⟨Z2232,Z5808,Z2232,Z2232⟩,⟨(R u119 Z3257 119),Z7440,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5018 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,Z5457,Z1659,Z1659⟩,⟨Z2425,(R Z6762 u116 116),Z2425,Z2425⟩,⟨Z3568,Z7702,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3861,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5146,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1902,(R Z5656 u100 100),Z1902,Z1902⟩,⟨(R u119 Z2657 119),Z6965,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨(R u65 Z418 65),Z4554,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1197 32),Z5269,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2086 57),Z5741,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7220,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z4950 u78 78),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨(R u28 Z1403 28),Z5384,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2250,Z5828,Z2250,Z2250⟩,⟨Z3375,(R Z7477 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z899,(R Z5038 u78 78),Z899,Z899⟩,⟨Z1723,Z5477,Z1723,Z1723⟩,⟨Z2443,Z6807,Z2443,Z2443⟩,⟨Z3645,Z7772,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,(R Z7813 u116 116),(R u65 Z25 65)⟩,⟨Z940,Z5067,Z940,Z940⟩,⟨Z1779,Z5500,Z1779,Z1779⟩,⟨(R (R Z2503 u110 110) u128 128),Z6859,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4115 u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1073 u69 69),Z5174,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z1973 u118 118),(R Z5680 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2683,(R Z7029 u116 116),Z2683,Z2683⟩⟩,⟨⟨Z486,Z4670,Z486,Z486⟩,⟨(R u121 Z1265 121),Z5317,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2171,Z5769,Z2171,Z2171⟩,⟨(R u57 Z3032 57),Z7287,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4978 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1499 u125 125),Z5406,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2332,Z5857,Z2332,Z2332⟩,⟨Z3445,Z7561,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z968,Z5091,Z968,Z968⟩,⟨Z1822,(R Z5530 u100 100),Z1822,Z1822⟩,⟨(R u121 Z2550 121),Z6889,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4282,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1108,Z5199,Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R Z5698 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u119 Z2852 119),(R Z7105 u116 116),(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨Z538,(R Z4914 u78 78),Z538,Z538⟩,⟨(R u94 Z1320 94),(R Z5355 u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2213,Z5788,Z2213,Z2213⟩,⟨(R u28 Z3091 28),(R Z7375 u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u76 Z791 76),(R Z5006 u78 78),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1598,Z5430,Z1598,Z1598⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6719,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3519,Z7656,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z984 28),(R Z5131 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1838,Z5575,Z1838,Z1838⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6924,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),Z4414,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),Z5225,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2059,Z5716,Z2059,Z2059⟩,⟨(R u119 Z2872 119),Z7179,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4936 u78 78),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1387,Z5372,Z1387,Z1387⟩,⟨Z2236,Z5812,Z2236,Z2236⟩,⟨Z3322,Z7454,Z3322,Z3322⟩⟩,⟨⟨Z859,(R Z5023 u78 78),Z859,Z859⟩,⟨(R u65 Z1689 65),Z5464,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2429,Z6775,Z2429,Z2429⟩,⟨Z3591,(R Z7710 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z247,Z3866,Z247,Z247⟩,⟨(R (R Z1022 u92 92) u116 116),Z5151,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1914,(R Z5664 u100 100),Z1914,Z1914⟩,⟨Z2667,Z6978,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z427 65),Z4582,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,Z5275,Z1212,Z1212⟩,⟨(R u121 Z2115 121),Z5752,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7241,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z651 u69 69),(R Z4955 u78 78),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5388,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2259,Z5835,Z2259,Z2259⟩,⟨Z3384,(R Z7486 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z905,(R Z5042 u78 78),Z905,Z905⟩,⟨Z1743,Z5481,Z1743,Z1743⟩,⟨Z2450,(R Z6816 u116 116),Z2450,Z2450⟩,⟨Z3654,Z7778,Z3654,Z3654⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40981 ok40981)
