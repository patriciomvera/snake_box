import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s19219 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900818886352863276) (lf 90117) (lf 90117)) (node (lf 3288719399) (lf 6789068428839538032652) (lf 3288719399) (lf 3288719399)) (lf 1777753) (lf 3457383)) (node (node (lf 42334217805837) (lf 1116991672091082804) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010591510958326464662) (lf 7969876226739257507860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6913040483) (lf 10469310492)) (node (node (lf 954862087519248516) (lf 981894675969966152) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953575609) (lf 8191237164420267802660) (lf 12953575609) (lf 12953575609)) (lf 8120901689) (lf 105565599039546)) (node (node (lf 1335331) (lf 6789068426640514777096) (lf 1335331) (lf 1335331)) (node (lf 44535388872717) (lf 999900279728750648) (lf 44535388872717) (lf 44535388872717)) (lf 3260715) (lf 16643981412))) (node (node (node (lf 1335443) (lf 1008922871206674476) (lf 1335443) (lf 1335443)) (node (lf 11215841098488869093392) (lf 7010501415318493364236) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 136904298930391) (lf 3375481)) (node (node (lf 1433745) (lf 8265096208204882935862) (lf 1433745) (lf 1433745)) (node (lf 66524816023593) (lf 7231952421693516349462) (lf 66524816023593) (lf 66524816023593)) (lf 15504007335) (lf 12482723880)) (node (node (lf 50031738724379) (lf 1008923970718318668) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 91266847473702) (lf 55531042086981) (lf 55531042086981)) (lf 3195139) (lf 126456722931776)) (node (node (lf 55528357437477) (lf 8191093033839028895752) (lf 55528357437477) (lf 55528357437477)) (lf 101553310987325458780586000) (lf 3178809) (lf 1116978477548781596))) (node (node (node (lf 11074084997) (lf 7822239241346715402292) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 7231952416195958210572) (lf 1482805) (lf 1482805)) (lf 122610245066907) (lf 14362435670)) (node (node (lf 9731940489) (lf 7896107285733515526202) (lf 9731940489) (lf 9731940489)) (node (lf 1414162721943142426) (lf 7969741122048971030554) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 13503584176538449985582) (lf 622636)) (node (node (lf 10537361549) (lf 1008923972731666518) (lf 10537361549) (lf 10537361549)) (node (lf 126458200129730) (lf 7231952432688632627242) (lf 126458200129730) (lf 126458200129730)) (lf 3326221) (lf 15033172044)) (node (node (lf 126455515504802) (lf 765686710825992200) (lf 126455515504802) (lf 126455515504802)) (lf 8043744303020015894674) (lf 3342667) (lf 102259682132008))) (node (node (node (lf 9740205152083120300038) (lf 1008905279020564532) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 101167217803412) (lf 7969732111551181389844) (lf 101167217803412) (lf 101167217803412)) (lf 123710025195735) (lf 8456044555)) (node (node (lf 7748434236364146507923) (lf 954868682575216704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96114251527134608588390430) (lf 7010528450110397169700) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 8523817079) (lf 12080463924)) (node (node (lf 14966579355) (lf 136347495776356) (lf 14966579355) (lf 14966579355)) (node (lf 14564270277) (lf 118754638495792) (lf 14564270277) (lf 14564270277)) (lf 3326231) (lf 126458199326806)) (node (node (lf 90067113590792198824411146) (lf 7969849198544423469064) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 118761551593620) (lf 3359067) (lf 8456339496)))) (node (node (node (node (lf 155659) (lf 98964502642732) (lf 155659) (lf 155659)) (node (lf 4228243499) (lf 666609716033650700) (lf 4228243499) (lf 4228243499)) (lf 53332287348809) (lf 3457387)) (node (node (lf 702640716170477700) (lf 7822284278442500816950) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9076653869361651826838) (lf 6272586621870053474326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15504007331) (lf 105563585773596)) (node (node (lf 10256777031044682629126) (lf 963880278131654728) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1614019) (lf 999889283538616356) (lf 1614019) (lf 1614019)) (lf 16711884985) (lf 117660227125306)) (node (node (lf 11208532131) (lf 7969669054559328321544) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 7969903274725300846660) (lf 1695823) (lf 1695823)) (lf 3244337) (lf 15436071014))) (node (node (node (lf 1089541) (lf 117656200593452) (lf 1089541) (lf 1089541)) (node (lf 3959857203) (lf 6789149493632830849036) (lf 3959857203) (lf 3959857203)) (lf 136903762026697) (lf 3539321)) (node (node (lf 1695883) (lf 9150548930943806783542) (lf 1695883) (lf 1695883)) (node (lf 136901614297269) (lf 7969876227838769135638) (lf 136901614297269) (lf 136901614297269)) (lf 16577781927) (lf 14227767336)) (node (node (lf 102815008792731) (lf 119855223881804) (lf 102815008792731) (lf 102815008792731)) (node (lf 116561655931074) (lf 828753596270444582) (lf 116561655931074) (lf 116561655931074)) (lf 3547567) (lf 13422395464)) (node (node (lf 11074289796) (lf 6789149491433807593480) (lf 11074289796) (lf 11074289796)) (lf 1728595) (lf 3473723) (lf 5100634152))) (node (node (node (lf 13221601413) (lf 9150404814656219037748) (lf 13221601413) (lf 13221601413)) (node (lf 1387139475112869908) (lf 7969876222341210996748) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 122060489179290) (lf 1138788)) (node (node (lf 1543675923) (lf 102263037919290) (lf 1543675923) (lf 1543675923)) (node (lf 102816351084699) (lf 7231952423892539605018) (lf 102816351084699) (lf 102816351084699)) (lf 811091) (lf 15435874348)) (node (node (lf 2080595991) (lf 1008926170010091610) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852101) (lf 972870985383084074) (lf 48933703852101) (lf 48933703852101)) (lf 3260687) (lf 16643981388)) (node (node (lf 26940786663461) (lf 74772159791112) (lf 26940786663461) (lf 26940786663461)) (lf 1531272257522516036) (lf 3178833) (lf 981890277923356712))) (node (node (node (lf 13422895236) (lf 954862085505450036) (lf 13422895236) (lf 13422895236)) (node (lf 93696104730989123407855654) (lf 747678907372978196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 122610245099727) (lf 136347495268363)) (node (node (lf 10182981046450943836164) (lf 963875881829974080) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691372719) (lf 828752495148138532) (lf 106115691372719) (lf 106115691372719)) (lf 8523800663) (lf 105565330604086)) (node (node (lf 12953313437) (lf 5460866824533992112136) (lf 12953313437) (lf 12953313437)) (node (lf 1663051) (lf 7453367412465659838520) (lf 1663051) (lf 1663051)) (lf 3277083) (lf 123159932829786)) (node (node (lf 837765199679471754) (lf 909801896888844296) (lf 837765199679471754) (lf 837765199679471754)) (lf 12618104419557713788950) (lf 3277151) (lf 1008926169741606952)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981890277923356716) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449600047) (lf 7231799293808627335180) (lf 7449600047) (lf 7449600047)) (lf 66526963769429) (lf 3309935)) (node (node (lf 253969) (lf 9150449851752004452406) (lf 253969) (lf 253969)) (node (lf 31339772813353) (lf 7969732112650693017622) (lf 31339772813353) (lf 31339772813353)) (lf 1603336999258325028) (lf 117658213859356)) (node (node (lf 118209782145171) (lf 963880279876485192) (lf 118209782145171) (lf 118209782145171)) (node (lf 1663171) (lf 6789167522324991524902) (lf 1663171) (lf 1663171)) (lf 69826438225983) (lf 136351925076026)) (node (node (lf 11476983971) (lf 7010456377123196321800) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 111058057035850) (lf 6375989323) (lf 6375989323)) (lf 3391797) (lf 85770363043868))) (node (node (node (lf 4630585349) (lf 123152013983788) (lf 4630585349) (lf 4630585349)) (node (lf 12148170915) (lf 7231889365801174908940) (lf 12148170915) (lf 12148170915)) (lf 1117015867454570696) (lf 3359103)) (node (node (lf 927837191354318986) (lf 1008906379203444790) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1116998273120780468) (lf 999881588031078422) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 2040009) (lf 819240)) (node (node (lf 8043492070650799079562) (lf 981901275455766612) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 116561454579844) (lf 882796791798988838) (lf 116561454579844) (lf 116561454579844)) (lf 3260681) (lf 13422592072)) (node (node (lf 1368103) (lf 7969741112153366380552) (lf 1368103) (lf 1368103)) (lf 14430150867) (lf 3547567) (lf 8456077352))) (node (node (node (lf 73735) (lf 8043645206227906461748) (lf 73735) (lf 73735)) (node (lf 101716973740197) (lf 909804097925365772) (lf 101716973740197) (lf 101716973740197)) (lf 53332690034775) (lf 1138814)) (node (node (lf 10403094675) (lf 963875879145537600) (lf 10403094675) (lf 10403094675)) (node (lf 102816283967642) (lf 747687701318516772) (lf 102816283967642) (lf 102816283967642)) (lf 2023651) (lf 105565196386356)) (node (node (lf 6375596055) (lf 119855224012890) (lf 6375596055) (lf 6375596055)) (node (lf 1477229061658452036) (lf 909828284765110320) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 3195157) (lf 123159530176596)) (node (node (lf 26940786663433) (lf 7231952413996934955016) (lf 26940786663433) (lf 26940786663433)) (lf 119311307530437) (lf 3375445) (lf 109956263641128))) (node (node (node (lf 221195) (lf 981883681524891700) (lf 221195) (lf 221195)) (node (lf 135802505339063) (lf 855765297221992468) (lf 135802505339063) (lf 135802505339063)) (lf 1008928926708973726) (lf 98964502642699)) (node (node (lf 99516339626117) (lf 1008911876358930496) (lf 99516339626117) (lf 99516339626117)) (node (lf 7084410014100092207262) (lf 972867685371478052) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 7986667575) (lf 117659958689846)) (node (node (lf 15100780689) (lf 6789032397843495747592) (lf 15100780689) (lf 15100780689)) (node (lf 99740291233317385788735498) (lf 882806689416904760) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3162407) (lf 14630764634)) (node (node (lf 26941055131685) (lf 8191327221019652587528) (lf 26941055131685) (lf 26941055131685)) (lf 16577667287) (lf 3375461) (lf 123152013983784)))) (node (node (node (node (lf 1597573) (lf 116553870311468) (lf 1597573) (lf 1597573)) (node (lf 104465350082726) (lf 693631311650439180) (lf 104465350082726) (lf 104465350082726)) (lf 123709622509781) (lf 3473779)) (node (node (lf 647199) (lf 900819989488533558) (lf 647199) (lf 647199)) (node (lf 66524279136297) (lf 7231889371298733047830) (lf 66524279136297) (lf 66524279136297)) (lf 1612353545167495266) (lf 10470015004)) (node (node (lf 117659959222418) (lf 109959619362888) (lf 117659959222418) (lf 117659959222418)) (node (lf 1613893) (lf 828753594659766310) (lf 1613893) (lf 1613893)) (lf 1040449) (lf 117660629778496)) (node (node (lf 15235113123) (lf 6789140484234552836104) (lf 15235113123) (lf 15235113123)) (lf 14966972619) (lf 3522869) (lf 837755301054070812))) (node (node (node (lf 4630683653) (lf 136347495776300) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 828739301008605196) (lf 12282388627) (lf 12282388627)) (lf 1558297154224275530) (lf 12080734260)) (node (node (lf 5435957261) (lf 1116992771199942710) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 7969732114849716273178) (lf 1531963) (lf 1531963)) (lf 1630363545429098538) (lf 1032232)) (node (node (lf 15944730714125) (lf 116556689129556) (lf 15944730714125) (lf 15944730714125)) (node (lf 15503909059) (lf 999890383050244134) (lf 15503909059) (lf 15503909059)) (lf 3195149) (lf 13422805064)) (node (node (lf 88859811084653856798556166) (lf 6789167505832317108232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14698602707) (lf 3457353) (lf 100060658843688))) (node (node (node (lf 40134925950981) (lf 900818886621462580) (lf 40134925950981) (lf 40134925950981)) (node (lf 101167217918116) (lf 738671705970737172) (lf 101167217918116) (lf 101167217918116)) (lf 69825364451415) (lf 100064886702120)) (node (node (lf 12013723795) (lf 7896161332227578953792) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956091) (lf 7969741127546529169444) (lf 69823350956091) (lf 69823350956091)) (lf 1859763) (lf 117659824472116)) (node (node (lf 1564831) (lf 1035951068054077536) (lf 1564831) (lf 1564831)) (node (lf 13490495625) (lf 107757508788272) (lf 13490495625) (lf 13490495625)) (lf 3211543) (lf 136353669906516)) (node (node (lf 31338833158153) (lf 8191183105831576469512) (lf 31338833158153) (lf 31338833158153)) (lf 118761551708356) (lf 3490133) (lf 116553870311464))) (node (node (node (lf 1269899) (lf 1008905279289163828) (lf 1269899) (lf 1269899)) (node (lf 100617327796375) (lf 828743700665794580) (lf 100617327796375) (lf 100617327796375)) (lf 1843297) (lf 136347495727115)) (node (node (lf 810733704834072708) (lf 1116998268758081600) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 864796144030826654) (lf 7969822192339821985828) (lf 864796144030826654) (lf 864796144030826654)) (lf 16577781975) (lf 126456051843126)) (node (node (lf 123155906789520) (lf 7969624018563054534664) (lf 123155906789520) (lf 123155906789520)) (node (lf 981897982089117834) (lf 909828287181176888) (lf 981897982089117834) (lf 981897982089117834)) (lf 3309863) (lf 136354475212896)) (node (node (lf 1351106279510458404) (lf 6051198665889813790732) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 16577716439) (lf 3506533) (lf 1117019159478976552))))) (node (node (node (node (node (lf 155653) (lf 954862082686615596) (lf 155653) (lf 155653)) (node (lf 4228259887) (lf 7010429357724455305228) (lf 4228259887) (lf 4228259887)) (lf 53332287348821) (lf 3539303)) (node (node (lf 80999653353768227677749252) (lf 7822257256844736544822) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076653869361651925158) (lf 909808493958610964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7181475939) (lf 10469343260)) (node (node (lf 30238650327059) (lf 109958276939848) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953567416) (lf 7969903257133114802212) (lf 12953567416) (lf 12953567416)) (lf 1693419988264353848) (lf 109963645616186)) (node (node (lf 2617548835) (lf 7010429355525432049672) (lf 2617548835) (lf 2617548835)) (node (lf 1495239061920104516) (lf 882809985938522174) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3309867) (lf 1032292))) (node (node (node (lf 1597587) (lf 116555346772012) (lf 1597587) (lf 1597587)) (node (lf 11215908654132681310224) (lf 7231862344203410636812) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 136903762043081) (lf 3408249)) (node (node (lf 1695889) (lf 954863185017077814) (lf 1695889) (lf 1695889)) (node (lf 11511056563710617616424) (lf 828744800177422358) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 2023655) (lf 12885426216)) (node (node (lf 85231410240267290920763402) (lf 1035945568885194828) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926090784102505085681668) (lf 7010591501604692099110) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 3260675) (lf 12885770304)) (node (node (lf 55528894308389) (lf 738665113061720072) (lf 55528894308389) (lf 55528894308389)) (lf 12396576851988690042896) (lf 3227961) (lf 85770363551772))) (node (node (node (lf 13221568645) (lf 7896026217641687826484) (lf 13221568645) (lf 13221568645)) (node (lf 31339638579221) (lf 7453313345080875483148) (lf 31339638579221) (lf 31339638579221)) (lf 122610245001371) (lf 14630871130)) (node (node (lf 1187981) (lf 954865384040333370) (lf 1187981) (lf 1187981)) (node (lf 105015911276715) (lf 8191102050933888303130) (lf 105015911276715) (lf 105015911276715)) (lf 13503584176538181550126) (lf 14227767340)) (node (node (lf 10537312397) (lf 1035945568885309526) (lf 10537312397) (lf 10537312397)) (node (lf 126458200178888) (lf 828755795293700138) (lf 126458200178888) (lf 126458200178888)) (lf 3162383) (lf 819276)) (node (node (lf 126456052375714) (lf 828737101985349640) (lf 126456052375714) (lf 126456052375714)) (lf 1744981) (lf 3440973) (lf 963872580610506792))) (node (node (node (lf 9664798852) (lf 1116991671688069172) (lf 9664798852) (lf 9664798852)) (node (lf 1499191) (lf 747678905225494548) (lf 1499191) (lf 1499191)) (lf 123710025195727) (lf 98959536521227)) (node (node (lf 1220629) (lf 8043744292016778559552) (lf 1220629) (lf 1220629)) (node (lf 106115691405495) (lf 7231889378995314442276) (lf 106115691405495) (lf 106115691405495)) (lf 8121147479) (lf 136351522422836)) (node (node (lf 12819095703) (lf 136347898544228) (lf 12819095703) (lf 12819095703)) (node (lf 119310502109321) (lf 122053173428272) (lf 119310502109321) (lf 119310502109321)) (lf 3162395) (lf 14362165334)) (node (node (lf 90068884478223274941366282) (lf 7453367386077380771848) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1761367) (lf 3440987) (lf 1008922871206674472)))) (node (node (node (node (lf 286731) (lf 864791188308672556) (lf 286731) (lf 286731)) (node (lf 7449468971) (lf 7969660049559096819724) (lf 7449468971) (lf 7449468971)) (lf 66526963769431) (lf 3539307)) (node (node (lf 79174300680324) (lf 8043645207327418089526) (lf 79174300680324) (lf 79174300680324)) (node (lf 9076653868811560468630) (lf 7231817313704694988822) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 126459072495778) (lf 109961632350236)) (node (node (lf 10256777044238822162438) (lf 8486466154184659615816) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 13624713411) (lf 972867686848200740) (lf 13624713411) (lf 13624713411)) (lf 136905708208312) (lf 123157785346106)) (node (node (lf 11476967587) (lf 6125012661583527231496) (lf 11476967587) (lf 11476967587)) (node (lf 5436465227) (lf 972885277557784644) (lf 5436465227) (lf 5436465227)) (lf 3309873) (lf 16643981418))) (node (node (node (lf 872488965) (lf 1008926169741606956) (lf 872488965) (lf 872488965)) (node (lf 3959873587) (lf 7231871351402665394188) (lf 3959873587) (lf 3959873587)) (lf 136904298930377) (lf 3187075)) (node (node (lf 1433759) (lf 963870384271835190) (lf 1433759) (lf 1433759)) (node (lf 136902151184567) (lf 8191237156723686408214) (lf 136902151184567) (lf 136902151184567)) (lf 2040039) (lf 14362001448)) (node (node (lf 102814874558611) (lf 136347495776332) (lf 102814874558611) (lf 102814874558611)) (node (lf 954873085387358340) (lf 7969822193439333613606) (lf 954873085387358340) (lf 954873085387358340)) (lf 3178761) (lf 116561655005256)) (node (node (lf 98967120789636) (lf 7231871349203642138632) (lf 98967120789636) (lf 98967120789636)) (lf 5839167571) (lf 3244351) (lf 116553870049320))) (node (node (node (lf 11074183301) (lf 819754096684089396) (lf 11074183301) (lf 11074183301)) (node (lf 11363446580124630417428) (lf 882782500161093644) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410617757850) (lf 15435874315)) (node (node (lf 1812111379) (lf 1116994970223198266) (lf 1812111379) (lf 1812111379)) (node (lf 104466155454634) (lf 828746999200677914) (lf 104466155454634) (lf 104466155454634)) (lf 811059) (lf 16643981356)) (node (node (lf 4228112411) (lf 1035947767908565082) (lf 4228112411) (lf 4228112411)) (node (lf 44535120437257) (lf 999892583147356202) (lf 44535120437257) (lf 44535120437257)) (lf 3293455) (lf 1032268)) (node (node (lf 31338833174565) (lf 972852292208689160) (lf 31338833174565) (lf 31338833174565)) (lf 1531272257522515988) (lf 3211601) (lf 1008911876090232872))) (node (node (node (lf 13422952585) (lf 8043744285419708792884) (lf 13422952585) (lf 13422952585)) (node (lf 101717107957927) (lf 7969741118750436147220) (lf 101717107957927) (lf 101717107957927)) (lf 122610245099679) (lf 9329164332)) (node (node (lf 99516339626131) (lf 981890278997311552) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115691372703) (lf 855774093315014692) (lf 106115691372703) (lf 106115691372703)) (lf 8523800631) (lf 109963377180726)) (node (node (lf 15100797085) (lf 6051162634893771505672) (lf 15100797085) (lf 15100797085)) (node (lf 58829979623499) (lf 882806687403638840) (lf 58829979623499) (lf 58829979623499)) (lf 3293467) (lf 14630551642)) (node (node (lf 95668988559498) (lf 7969903241739952013320) (lf 95668988559498) (lf 95668988559498)) (lf 14564384979) (lf 3318163) (lf 1035947767908483112)))) (node (node (node (node (lf 1138821) (lf 105560230330412) (lf 1138821) (lf 1138821)) (node (lf 11745452199) (lf 7453160222693544607756) (lf 11745452199) (lf 11745452199)) (lf 66526426865737) (lf 3482023)) (node (node (lf 647185) (lf 900819986133090358) (lf 647185) (lf 647185)) (node (lf 66524279136309) (lf 6789149499130388987926) (lf 66524279136309) (lf 66524279136309)) (lf 1603336999258325028) (lf 10469802012)) (node (node (lf 118209782210711) (lf 981894677043822664) (lf 118209782210711) (lf 118209782210711)) (node (lf 1728707) (lf 7231889380094826070054) (lf 1728707) (lf 1728707)) (lf 14093884494345342271550) (lf 12483280954)) (node (node (lf 12013854883) (lf 6125057697579801018376) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 999910175333400650) (lf 7449731147) (lf 7449731147)) (lf 3424565) (lf 7379517370382741323804))) (node (node (node (lf 1409392645) (lf 123153758814252) (lf 1409392645) (lf 1409392645)) (node (lf 12148170899) (lf 7453250294686092181516) (lf 12148170899) (lf 12148170899)) (lf 1117015867454554312) (lf 3383707)) (node (node (lf 1187857) (lf 1008906380545622070) (lf 1187857) (lf 1187857)) (node (lf 136351858475188) (lf 6272631660065350516762) (lf 136351858475188) (lf 136351858475188)) (lf 16644882632) (lf 15435874344)) (node (node (lf 8043618171440365453450) (lf 1008922873220038740) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 116561655931012) (lf 7969876236634862157862) (lf 116561655931012) (lf 116561655931012)) (lf 3293449) (lf 126457259802696)) (node (node (lf 56628540153895) (lf 8191102041038283653128) (lf 56628540153895) (lf 56628540153895)) (lf 14698586323) (lf 3195205) (lf 819754091852234792))) (node (node (node (lf 188423) (lf 864790091615698996) (lf 188423) (lf 188423)) (node (lf 101716973740181) (lf 76973196574732) (lf 101716973740181) (lf 101716973740181)) (lf 69825498701915) (lf 2953117707)) (node (node (lf 12013707411) (lf 981890277923455040) (lf 12013707411) (lf 12013707411)) (node (lf 855786745484361882) (lf 6789149506826970382372) (lf 855786745484361882) (lf 855786745484361882)) (lf 2023635) (lf 109963242962996)) (node (node (lf 6375858207) (lf 1117012562812010586) (lf 6375858207) (lf 6375858207)) (node (lf 1477229061188648968) (lf 101160438923312) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 3227925) (lf 14227898452)) (node (node (lf 31338833174537) (lf 7453313342881852227592) (lf 31338833174537) (lf 31338833174537)) (lf 119311307530389) (lf 3391829) (lf 954873077803057192))) (node (node (node (lf 352267) (lf 8486484157588052852788) (lf 352267) (lf 352267)) (node (lf 101717107859607) (lf 909808493555744788) (lf 101717107859607) (lf 101717107859607)) (lf 1008928926708908190) (lf 102263910547514)) (node (node (lf 117108525670533) (lf 9150593972437638709312) (lf 117108525670533) (lf 117108525670533)) (node (lf 864796144299327662) (lf 7010591500505180471332) (lf 864796144299327662) (lf 864796144299327662)) (lf 16712130791) (lf 119858981978166)) (node (node (lf 15101075613) (lf 7231754255613330292744) (lf 15101075613) (lf 15101075613)) (node (lf 981897982089117834) (lf 909828285167910968) (lf 981897982089117834) (lf 981897982089117834)) (lf 3211559) (lf 15033204832)) (node (node (lf 26941055131661) (lf 972852293685411848) (lf 26941055131661) (lf 26941055131661)) (lf 14564384919) (lf 3391845) (lf 123153758814248)))) (node (node (node (node (lf 1204363) (lf 119852807847980) (lf 1204363) (lf 1204363)) (node (lf 26941189365801) (lf 6125057699778824273932) (lf 26941189365801) (lf 26941189365801)) (lf 119311441764553) (lf 3506547)) (node (node (lf 81605370723245044590002182) (lf 963870381587398710) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737953542185) (lf 765694405394120726) (lf 35737953542185) (lf 35737953542185)) (lf 13208400242012121219110) (lf 360488)) (node (node (lf 117659959279767) (lf 1117002667207360584) (lf 117659959279767) (lf 117659959279767)) (node (lf 46734412161093) (lf 909818389160394790) (lf 46734412161093) (lf 46734412161093)) (lf 991329) (lf 119859653066816)) (node (node (lf 1351717) (lf 7231862342004387381256) (lf 1351717) (lf 1351717)) (lf 1827023) (lf 3359031) (lf 954848891365916700))) (node (node (node (lf 4630814725) (lf 136347898544172) (lf 4630814725) (lf 4630814725)) (node (lf 12550824099) (lf 855760899175481356) (lf 12550824099) (lf 12550824099)) (lf 1558297154224275482) (lf 12214951990)) (node (node (lf 3288473609) (lf 1116992771602710582) (lf 3288473609) (lf 3288473609)) (node (lf 34638576050203) (lf 6272640667264605274138) (lf 34638576050203) (lf 34638576050203)) (lf 1630361895557480490) (lf 12080021548)) (node (node (lf 156132597514260) (lf 1117009264277127252) (lf 156132597514260) (lf 156132597514260)) (node (lf 15503909071) (lf 972868786359828518) (lf 15503909071) (lf 15503909071)) (lf 3244301) (lf 14227767372)) (node (node (lf 88859811120685952419553286) (lf 7231889363602151653384) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 14430134467) (lf 3490121) (lf 1008906378532012072))) (node (node (node (lf 9740061023700435124228) (lf 7896107282434980642868) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101167217918100) (lf 6789140490831622602772) (lf 101167217918100) (lf 101167217918100)) (lf 69825364451359) (lf 105557411561483)) (node (node (lf 14161207443) (lf 8043735284817523802176) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956087) (lf 747687705479266340) (lf 69823350956087) (lf 69823350956087)) (lf 1728691) (lf 123157382692916)) (node (node (lf 1826975) (lf 1117015860944126048) (lf 1826975) (lf 1826975)) (node (lf 1777865) (lf 972885277557686320) (lf 1777865) (lf 1777865)) (lf 3227927) (lf 14228111444)) (node (node (lf 31339370061833) (lf 828737105609293832) (lf 31339370061833) (lf 31339370061833)) (lf 118761551708308) (lf 3539285) (lf 119852807847976))) (node (node (node (lf 1400971) (lf 98964503035956) (lf 1400971) (lf 1400971)) (node (lf 105015642742935) (lf 7969822183543728963604) (lf 105015642742935) (lf 105015642742935)) (lf 53332690018385) (lf 8456536075)) (node (node (lf 954848892909928580) (lf 105561572851776) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 860289795624386718) (lf 7969849213937586257956) (lf 860289795624386718) (lf 860289795624386718)) (lf 16577781943) (lf 12214681654)) (node (node (lf 123158188507292) (lf 6051198663690790535176) (lf 123158188507292) (lf 123158188507292)) (node (lf 44535388921925) (lf 972878680488017976) (lf 44535388921925) (lf 44535388921925)) (lf 3326247) (lf 15033417824)) (node (node (lf 1351104630041640972) (lf 6124985642184786214924) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 14967038103) (lf 3539301) (lf 136347495776296))))) (node (node (node (node (node (lf 286725) (lf 1008905279020367916) (lf 286725) (lf 286725)) (node (lf 7449485359) (lf 7231790286609372577804) (lf 7449485359) (lf 7449485359)) (lf 48934106603593) (lf 3359083)) (node (node (lf 81000833945388945089052676) (lf 837769592960401462) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653869361651925142) (lf 6051225692985136201750) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7181492323) (lf 98966515908636)) (node (node (lf 47832447049751) (lf 109959619117128) (lf 47832447049751) (lf 47832447049751)) (node (lf 1597507) (lf 8191264186018032074788) (lf 1597507) (lf 1597507)) (lf 16712130777) (lf 12482871354)) (node (node (lf 2885984291) (lf 5682272789415183171592) (lf 2885984291) (lf 2885984291)) (node (lf 1495237412451287052) (lf 7969876249829001691198) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3522861) (lf 15435907174))) (node (node (node (lf 1597603) (lf 116556688949292) (lf 1597603) (lf 1597603)) (node (lf 1466419) (lf 7453223273088327909388) (lf 1466419) (lf 1466419)) (lf 123709622493385) (lf 3449251)) (node (node (lf 1302667) (lf 8265105215404137693238) (lf 1302667) (lf 1302667)) (node (lf 11511308769138242404392) (lf 7453367393773962166294) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 1892519) (lf 13422362664)) (node (node (lf 85232590831888008332066826) (lf 117656200593484) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111478853827) (lf 7231952430489609371686) (lf 117111478853827) (lf 117111478853827)) (lf 3318163) (lf 136352327729216)) (node (node (lf 55528894341157) (lf 6272640657369000624136) (lf 55528894341157) (lf 55528894341157)) (lf 12396644407632502292496) (lf 3277113) (lf 105557411594280))) (node (node (node (lf 10000375941) (lf 819754094939258932) (lf 10000375941) (lf 10000375941)) (node (lf 31339638464533) (lf 828739302619283468) (lf 31339638464533) (lf 31339638464533)) (lf 122060489244874) (lf 15033171979)) (node (node (lf 1187977) (lf 8486484160886587736122) (lf 1187977) (lf 1187977)) (node (lf 105015911276699) (lf 765696602269892634) (lf 105015911276699) (lf 105015911276699)) (lf 974947) (lf 14630469676)) (node (node (lf 86321998758028) (lf 117656200757334) (lf 86321998758028) (lf 86321998758028)) (node (lf 126458200178882) (lf 8191183124523274141738) (lf 126458200178882) (lf 126458200178882)) (lf 3211535) (lf 15435874380)) (node (node (lf 126456052433063) (lf 882780298319101960) (lf 126456052433063) (lf 126456052433063)) (lf 48933972369429) (lf 3457357) (lf 1008908577555300392))) (node (node (node (lf 109960827576452) (lf 98964502839348) (lf 109960827576452) (lf 109960827576452)) (node (lf 31339772698647) (lf 6789149498030877360148) (lf 31339772698647) (lf 31339772698647)) (lf 123710025195679) (lf 105557411594251)) (node (node (lf 46732801187861) (lf 963875880487796800) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691405487) (lf 7969759141945038684196) (lf 106115691405487) (lf 106115691405487)) (lf 8121147447) (lf 12080627764)) (node (node (lf 14966579351) (lf 126452293779558) (lf 14966579351) (lf 14966579351)) (node (lf 13490495625) (lf 7231979461982978293816) (lf 13490495625) (lf 13490495625)) (lf 3195163) (lf 136353804124246)) (node (node (lf 90068884532267569981440010) (lf 882780299124572168) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 52232775720983) (lf 3473755) (lf 116554944118824)))) (node (node (node (node (lf 286739) (lf 1008906378532012076) (lf 286739) (lf 286739)) (node (lf 4228243495) (lf 8191020978444014092300) (lf 4228243495) (lf 4228243495)) (lf 66526426882121) (lf 3260783)) (node (node (lf 85771571798154) (lf 864791190724673590) (lf 85771571798154) (lf 85771571798154)) (node (lf 1515577) (lf 6272631657866327261206) (lf 1515577) (lf 1515577)) (lf 195719848542276) (lf 10469605404)) (node (node (lf 10256777044239291965446) (lf 963880278534307912) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14161584323) (lf 999889284612472868) (lf 14161584323) (lf 14161584323)) (lf 8523735135) (lf 12483067962)) (node (node (lf 12013838499) (lf 6272586614173472079880) (lf 12013838499) (lf 12013838499)) (node (lf 6376005711) (lf 972885279034245188) (lf 6376005711) (lf 6376005711)) (lf 3326257) (lf 1032298))) (node (node (node (lf 1409359877) (lf 1117012562409111596) (lf 1409359877) (lf 1409359877)) (node (lf 12282405043) (lf 747674509326467084) (lf 12282405043) (lf 12282405043)) (lf 1008925627905638600) (lf 3219847)) (node (node (lf 1695903) (lf 8265123229802647207990) (lf 1695903) (lf 1695903)) (node (lf 136902151184565) (lf 909809593470238742) (lf 136902151184565) (lf 136902151184565)) (lf 1892553) (lf 14630469672)) (node (node (lf 120409073885339) (lf 136347898544204) (lf 120409073885339) (lf 120409073885339)) (node (lf 109964384813188) (lf 8191183122324250886182) (lf 109964384813188) (lf 109964384813188)) (lf 3211529) (lf 117661166649416)) (node (node (lf 98967120789636) (lf 7453232278088559411208) (lf 98967120789636) (lf 98967120789636)) (lf 6107603027) (lf 3350935) (lf 119852807585832))) (node (node (node (lf 13221666949) (lf 864790089602433076) (lf 13221666949) (lf 13221666949)) (node (lf 1387137825643986964) (lf 909804095912099852) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 999919527894007962) (lf 16644137080)) (node (node (lf 1812127763) (lf 7896107289032050409536) (lf 1812127763) (lf 1812127763)) (node (lf 104466155454618) (lf 7969876230037792391194) (lf 104466155454618) (lf 104466155454618)) (lf 679987) (lf 1032236)) (node (node (lf 6375596059) (lf 1035947768177016922) (lf 6375596059) (lf 6375596059)) (node (lf 48933166948361) (lf 855785088431358000) (lf 48933166948361) (lf 48933166948361)) (lf 3326223) (lf 117661971955796)) (node (node (lf 22542605918217) (lf 74774173057032) (lf 22542605918217) (lf 22542605918217)) (lf 1531270608053633044) (lf 3244369) (lf 1116998268757737512))) (node (node (node (lf 109960827576452) (lf 8486466143189543338036) (lf 109960827576452) (lf 109960827576452)) (node (lf 105015777091751) (lf 765693303735009300) (lf 105015777091751) (lf 105015777091751)) (lf 1008928926708973774) (lf 98962757812235)) (node (node (lf 117108525670547) (lf 9150566950839874437184) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911309487) (lf 882795691481890852) (lf 105015911309487) (lf 105015911309487)) (lf 7986798679) (lf 12214435894)) (node (node (lf 15101075615) (lf 6272523563778688778248) (lf 15101075615) (lf 15101075615)) (node (lf 99739700883462732043010058) (lf 7969876246530466807864) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3326235) (lf 14630600794)) (node (node (lf 102266259726474) (lf 972852292208951304) (lf 102266259726474) (lf 102266259726474)) (lf 119311441748119) (lf 3342687) (lf 119853881704488)))) (node (node (node (node (lf 1204357) (lf 1116998268757737516) (lf 1204357) (lf 1204357)) (node (lf 12819226795) (lf 675616915288408076) (lf 12819226795) (lf 12819226795)) (lf 66526963769417) (lf 3359091)) (node (node (lf 253963) (lf 7896107283534492270646) (lf 253963) (lf 253963)) (node (lf 35737953558569) (lf 7231871356900223533078) (lf 35737953558569) (lf 35737953558569)) (lf 195719848296484) (lf 126454307012636)) (node (node (lf 100066162565266) (lf 1008916274808094792) (lf 100066162565266) (lf 100066162565266)) (node (lf 1859779) (lf 765703201487142950) (lf 1859779) (lf 1859779)) (lf 1040505) (lf 109964048269376)) (node (node (lf 15235080355) (lf 6272631650169745866760) (lf 15235080355) (lf 15235080355)) (node (lf 7449862223) (lf 122053173428304) (lf 7449862223) (lf 7449862223)) (lf 3473717) (lf 819740900799725596))) (node (node (node (lf 2483134469) (lf 8456536108) (lf 2483134469) (lf 2483134469)) (node (lf 12550856883) (lf 765688907835981836) (lf 12550856883) (lf 12550856883)) (lf 1794139) (lf 10470121500)) (node (node (lf 1140957193) (lf 100064014663734) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261814) (lf 738675004505620506) (lf 136352328261814) (lf 136352328261814)) (lf 61030076604459) (lf 868392)) (node (node (lf 8043618172539877081226) (lf 116556689080404) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14430101705) (lf 8191237165519779430438) (lf 14430101705) (lf 14430101705)) (lf 3326217) (lf 13422641224)) (node (node (lf 56628540203047) (lf 747672312316477448) (lf 56628540203047) (lf 56628540203047)) (lf 14295916739) (lf 3342661) (lf 1008905279020367912))) (node (node (node (lf 319495) (lf 9150449850652492824628) (lf 319495) (lf 319495)) (node (lf 99517816152213) (lf 972854492708667404) (lf 99517816152213) (lf 99517816152213)) (lf 69825498701911) (lf 98959536488459)) (node (node (lf 14161191059) (lf 1116998268757835840) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 7231871364596804927524) (lf 1564735) (lf 1564735)) (lf 2023603) (lf 12080218164)) (node (node (lf 1302683) (lf 1117015860944076896) (lf 1302683) (lf 1302683)) (node (lf 14564270277) (lf 972878680487821360) (lf 14564270277) (lf 14564270277)) (lf 3277077) (lf 126458065109076)) (node (node (lf 31339370061861) (lf 828737103596027912) (lf 31339370061861) (lf 31339370061861)) (lf 117112149942421) (lf 3424597) (lf 963880277192015912))) (node (node (node (lf 614411) (lf 9150566944242804670516) (lf 614411) (lf 614411)) (node (lf 105015642841255) (lf 7010591491709087449108) (lf 105015642841255) (lf 105015642841255)) (lf 1008928926440472734) (lf 105559827677195)) (node (node (lf 117110136348821) (lf 1008911878103760960) (lf 117110136348821) (lf 117110136348821)) (node (lf 864796144299327646) (lf 7231952429390097743908) (lf 864796144299327646) (lf 864796144299327646)) (lf 16712130775) (lf 123157516910646)) (node (node (lf 15101075601) (lf 7453115184498247565320) (lf 15101075601) (lf 15101075601)) (node (lf 113263322349706) (lf 7969903268128231079992) (lf 113263322349706) (lf 113263322349706)) (lf 3227943) (lf 126458870415456)) (node (node (lf 24741897609229) (lf 5534689831825006821388) (lf 24741897609229) (lf 24741897609229)) (lf 14967038163) (lf 3424613) (lf 136347495727144)))) (node (node (node (node (lf 1335435) (lf 7114162220) (lf 1335435) (lf 1335435)) (node (lf 35737416605737) (lf 6272631652368769122316) (lf 35737416605737) (lf 35737416605737)) (lf 136903762043093) (lf 3539315)) (node (node (lf 1187979) (lf 1008906378532192310) (lf 1187979) (lf 1187979)) (node (lf 66524816023605) (lf 882787994900496406) (lf 66524816023605) (lf 66524816023605)) (lf 1612353544697692198) (lf 12080021544)) (node (node (lf 963870386419851410) (lf 1008922871206674508) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 55530505183301) (lf 91264834207782) (lf 55530505183301) (lf 55530505183301)) (lf 991297) (lf 123158187999296)) (node (node (lf 29139809902627) (lf 7453223270889304653832) (lf 29139809902627) (lf 29139809902627)) (lf 53331750395977) (lf 3408183) (lf 981870489130188828))) (node (node (node (lf 9463472261) (lf 7084369478396991160372) (lf 9463472261) (lf 9463472261)) (node (lf 12550824083) (lf 76971183046668) (lf 12550824083) (lf 12550824083)) (lf 1558297154224209946) (lf 12483387450)) (node (node (lf 5435957257) (lf 7822284280641524072506) (lf 5435957257) (lf 5435957257)) (node (lf 1414164371814629418) (lf 6789149501329412243482) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 69826438324327) (lf 12885426220)) (node (node (lf 156132597465100) (lf 981902373625217110) (lf 156132597465100) (lf 156132597465100)) (node (lf 117661570236610) (lf 828755793683021866) (lf 117661570236610) (lf 117661570236610)) (lf 3260685) (lf 14362001484)) (node (node (lf 88859811120685952352403462) (lf 765686708812726280) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14430134419) (lf 3162443) (lf 1116992771199516712))) (node (node (node (lf 9740205138888510980100) (lf 900818889976905780) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 828761849185206420) (lf 7231862348601457147924) (lf 828761849185206420) (lf 828761849185206420)) (lf 105784551419033653416149022) (lf 6711214091)) (node (node (lf 12013756563) (lf 954868681233039424) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148527) (lf 765702099828031524) (lf 34638576148527) (lf 34638576148527)) (lf 135255098540210) (lf 12080414772)) (node (node (lf 10671579287) (lf 123153758896224) (lf 10671579287) (lf 10671579287)) (node (lf 14564270217) (lf 972888576092618800) (lf 14564270217) (lf 14564270217)) (lf 3277079) (lf 119861129461846)) (node (node (lf 1400875) (lf 7231979435594699227144) (lf 1400875) (lf 1400875)) (lf 972894631594852500) (lf 3359063) (lf 123151745384488))) (node (node (node (lf 1663115) (lf 1116991671688314932) (lf 1663115) (lf 1663115)) (node (lf 135802505322663) (lf 7453367392674450538516) (lf 135802505322663) (lf 135802505322663)) (lf 15101321433) (lf 136347495776267)) (node (node (lf 954862087519248530) (lf 1116998269160849472) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1581121) (lf 7453367401470543560740) (lf 1581121) (lf 1581121)) (lf 16577650871) (lf 136351656640566)) (node (node (lf 123158188507280) (lf 6124985639985762959368) (lf 123158188507280) (lf 123158188507280)) (node (lf 44535388921869) (lf 999900278654894136) (lf 44535388921869) (lf 44535388921869)) (lf 3162411) (lf 15435874404)) (node (node (lf 1433647) (lf 6272559594774731063308) (lf 1433647) (lf 1433647)) (lf 16577650839) (lf 3359079) (lf 8456585256))))) (node (node (node (node (node (lf 548869) (lf 1035926877187244076) (lf 548869) (lf 548869)) (node (lf 3154468903) (lf 7453151215494289850380) (lf 3154468903) (lf 3154468903)) (lf 66526426882133) (lf 3441003)) (node (node (lf 81000834017446539126980612) (lf 864791189114060854) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076626847213796245654) (lf 6125012669280108625942) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15504007363) (lf 100066027552796)) (node (node (lf 10256632915856606773254) (lf 954873080621727816) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5033730115) (lf 972867685371740196) (lf 5033730115) (lf 5033730115)) (lf 16712130745) (lf 116560715481146)) (node (node (lf 2886000675) (lf 6789077433839769534472) (lf 2886000675) (lf 2886000675)) (node (lf 1495239061920055308) (lf 972881979022901310) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3178801) (lf 136354877866086))) (node (node (node (lf 873787397950750852) (lf 1008923970718318636) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3691421747) (lf 7969732107153134878732) (lf 3691421747) (lf 3691421747)) (lf 136904298930389) (lf 3473785)) (node (node (lf 1433739) (lf 8486466144289054965814) (lf 1433739) (lf 1433739)) (node (lf 106115288719541) (lf 882787995705966614) (lf 106115288719541) (lf 106115288719541)) (lf 15504007335) (lf 622632)) (node (node (lf 85232590957989897410068490) (lf 1035947767908483148) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111478853765) (lf 7453313359374526644262) (lf 117111478853765) (lf 117111478853765)) (lf 3350935) (lf 12885934144)) (node (node (lf 12080947362) (lf 747672308155727880) (lf 12080947362) (lf 12080947362)) (lf 12396644407632502259728) (lf 3359035) (lf 109955994976296))) (node (node (node (lf 11074117765) (lf 8486322028001467220020) (lf 11074117765) (lf 11074117765)) (node (lf 1387139475112869924) (lf 7453367388276404027404) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 122060489244826) (lf 15033524320)) (node (node (lf 1204243) (lf 1008908579568877626) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 7010528444612839030810) (lf 105015911211163) (lf 105015911211163)) (lf 974899) (lf 819244)) (node (node (lf 1302559) (lf 1117010363788755030) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 7969903260431649685546) (lf 1646665) (lf 1646665)) (lf 3244303) (lf 868428)) (node (node (lf 1035927981531652258) (lf 909801896485978120) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 48933972254741) (lf 3490125) (lf 102263037575208))) (node (node (node (lf 109960827576452) (lf 8043735278220454035508) (lf 109960827576452) (lf 109960827576452)) (node (lf 34638307581975) (lf 7010510426915794632724) (lf 34638307581975) (lf 34638307581975)) (lf 123710025162959) (lf 6711246859)) (node (node (lf 10182836931262867980292) (lf 9150548936441364922432) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115691405471) (lf 8191120070829955956772) (lf 106115691405471) (lf 106115691405471)) (lf 8523800679) (lf 102266795671606)) (node (node (lf 14966841503) (lf 136347898544234) (lf 14966841503) (lf 14966841503)) (node (lf 14564270217) (lf 855785089639366712) (lf 14564270217) (lf 14564270217)) (lf 3244315) (lf 14362329174)) (node (node (lf 102816082649251) (lf 7969876220142187741192) (lf 102816082649251) (lf 102816082649251)) (lf 12618104422856315822162) (lf 3490139) (lf 116556688949288)))) (node (node (node (node (lf 548883) (lf 954868679756480556) (lf 548883) (lf 548883)) (node (lf 7449468967) (lf 666609718046916620) (lf 7449468967) (lf 7449468967)) (lf 53332287332425) (lf 3285391)) (node (node (lf 85771370446980) (lf 864791191127326774) (lf 85771370446980) (lf 85771370446980)) (node (lf 35737953558581) (lf 7231862349700968775702) (lf 35737953558581) (lf 35737953558581)) (lf 195719848542244) (lf 116558702215196)) (node (node (lf 84023517546408279781031942) (lf 9150548940839411433544) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235326147) (lf 765703199339659302) (lf 15235326147) (lf 15235326147)) (lf 8523735103) (lf 126456320278586)) (node (node (lf 15235063971) (lf 6789095448238279049224) (lf 15235063971) (lf 15235063971)) (node (lf 7449747535) (lf 999910174259544138) (lf 7449747535) (lf 7449747535)) (lf 3375413) (lf 16644030584))) (node (node (node (lf 2483101701) (lf 119855223881772) (lf 2483101701) (lf 2483101701)) (node (lf 12550840499) (lf 6789167508031340363788) (lf 12550840499) (lf 12550840499)) (lf 1117012018962530504) (lf 3416479)) (node (node (lf 1695919) (lf 1008906378800791606) (lf 1695919) (lf 1695919)) (node (lf 105565532897460) (lf 972859988790345750) (lf 105565532897460) (lf 105565532897460)) (lf 16711999689) (lf 15033172008)) (node (node (lf 6862900449933387776138) (lf 963886876946251860) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 954873085387358340) (lf 828753598283710502) (lf 954873085387358340) (lf 954873085387358340)) (lf 3227913) (lf 123158724870216)) (node (node (lf 12080947332) (lf 747672310303211528) (lf 12080947332) (lf 12080947332)) (lf 6107619411) (lf 3408193) (lf 123151745122344))) (node (node (node (lf 13221798021) (lf 7822284277342989189172) (lf 13221798021) (lf 13221798021)) (node (lf 1387139475112755220) (lf 7969903243938975268876) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1826911) (lf 1032203)) (node (node (lf 10134659219) (lf 9150485886046581620800) (lf 10134659219) (lf 10134659219)) (node (lf 104466155389082) (lf 6272640672762163413028) (lf 104466155389082) (lf 104466155389082)) (lf 1666396739890462770) (lf 100067638165556)) (node (node (lf 4228112407) (lf 1117012562409242714) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852041) (lf 882806686598234160) (lf 48933703852041) (lf 48933703852041)) (lf 3178773) (lf 119860995244116)) (node (node (lf 31339370061863) (lf 7010591485112017682440) (lf 31339370061863) (lf 31339370061863)) (lf 1531272257522401300) (lf 3342673) (lf 105561572507688))) (node (node (node (lf 106507) (lf 963869284760207412) (lf 106507) (lf 106507)) (node (lf 105015777091735) (lf 7453250299084138692628) (lf 105015777091735) (lf 105015777091735)) (lf 8265145767599913156766) (lf 98963160465419)) (node (node (lf 117110136283283) (lf 981890280339488832) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911309471) (lf 909817289648767012) (lf 105015911309471) (lf 105015911309471)) (lf 7986798647) (lf 116560447045686)) (node (node (lf 12953297041) (lf 630578717843881992) (lf 12953297041) (lf 12953297041)) (node (lf 99740291179273090748661770) (lf 8191237175415384080440) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3490077) (lf 136354072559706)) (node (node (lf 102266058326154) (lf 74774173319176) (lf 102266058326154) (lf 102266058326154)) (lf 14967054551) (lf 3514795) (lf 119855223881768)))) (node (node (node (node (lf 1335429) (lf 109956263641132) (lf 1335429) (lf 1335429)) (node (lf 12819226791) (lf 6051225687487578062860) (lf 12819226791) (lf 12819226791)) (lf 12691792317210438565960) (lf 3424627)) (node (node (lf 647175) (lf 8265042165009354391606) (lf 647175) (lf 647175)) (node (lf 66524816023607) (lf 747680006884605974) (lf 66524816023607) (lf 66524816023607)) (lf 1892455) (lf 136349911810076)) (node (node (lf 117658348609682) (lf 1008916276150272072) (lf 117658348609682) (lf 117658348609682)) (node (lf 14161633475) (lf 7969759143044550311974) (lf 14161633475) (lf 14161633475)) (lf 1040481) (lf 116561118134336)) (node (node (lf 12013887651) (lf 738665108900970504) (lf 12013887651) (lf 12013887651)) (lf 1695947) (lf 3506485) (lf 8486322014807327686684))) (node (node (node (lf 4630618117) (lf 126450951569452) (lf 4630618117) (lf 4630618117)) (node (lf 12282388643) (lf 7969759128750899150860) (lf 12282388643) (lf 12282388643)) (lf 52232909840411) (lf 1138728)) (node (node (lf 3288473613) (lf 1035927978309894198) (lf 3288473613) (lf 3288473613)) (node (lf 136352328261812) (lf 7453223280784909303834) (lf 136352328261812) (lf 136352328261812)) (lf 1630363545429098570) (lf 16643981352)) (node (node (lf 1286173) (lf 1035944470984310868) (lf 1286173) (lf 1286173)) (node (lf 15503909065) (lf 972868784883367974) (lf 15503909065) (lf 15503909065)) (lf 3178765) (lf 136352864600136)) (node (node (lf 88858040197222780681601030) (lf 765686706665242632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14295916691) (lf 3408201) (lf 98964502642728))) (node (node (node (lf 1122313) (lf 864790092957876276) (lf 1122313) (lf 1122313)) (node (lf 101716973625493) (lf 6125057704176870785044) (lf 101716973625493) (lf 101716973625493)) (lf 69825498701855) (lf 100059182333963)) (node (node (lf 10403111059) (lf 105561572606016) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244535) (lf 7453232293481722200100) (lf 35738356244535) (lf 35738356244535)) (lf 1859795) (lf 116560312827956)) (node (node (lf 1302679) (lf 123153758847072) (lf 1302679) (lf 1302679)) (node (lf 1646789) (lf 101162452189232) (lf 1646789) (lf 1646789)) (lf 3162391) (lf 14227947604)) (node (node (lf 26940786647049) (lf 7969822176946659196936) (lf 26940786647049) (lf 26940786647049)) (lf 119311307415701) (lf 3473749) (lf 109957874253864))) (node (node (node (lf 1155211) (lf 981883683269722164) (lf 1155211) (lf 1155211)) (node (lf 105015642841239) (lf 7231952420594004721684) (lf 105015642841239) (lf 105015642841239)) (lf 1004422578034032798) (lf 105561572507659)) (node (node (lf 117110136283269) (lf 105561572802624) (lf 117110136283269) (lf 117110136283269)) (node (lf 864796144299262110) (lf 828752496758816804) (lf 864796144299262110) (lf 864796144299262110)) (lf 16712130743) (lf 12214632502)) (node (node (lf 105563720745104) (lf 630578719991365640) (lf 105563720745104) (lf 105563720745104)) (node (lf 119860593516682) (lf 8191264197013148352568) (lf 119860593516682) (lf 119860593516682)) (lf 3260711) (lf 15033253984)) (node (node (lf 26941055082509) (lf 5682263784414951669772) (lf 26941055082509) (lf 26941055082509)) (lf 14430134423) (lf 3457381) (lf 8456536104)))) (node (node (node (node (lf 1597579) (lf 136347495530540) (lf 1597579) (lf 1597579)) (node (lf 91880723694654925561987088) (lf 6789140486433576091660) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 123709622509769) (lf 3252619)) (node (node (lf 1302673) (lf 100064014467126) (lf 1302673) (lf 1302673)) (node (lf 66524279119913) (lf 82468741185558) (lf 66524279119913) (lf 66524279119913)) (lf 1892579) (lf 12214255656)) (node (node (lf 1269787) (lf 116556688949324) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 972868784883105830) (lf 55531042054213) (lf 55531042054213)) (lf 794689) (lf 12885721152)) (node (node (lf 29140078370853) (lf 7969732104954111623176) (lf 29140078370853) (lf 29140078370853)) (lf 53331750363153) (lf 3522871) (lf 1008892086894460956))) (node (node (node (lf 10000343173) (lf 7379517383576880857140) (lf 10000343173) (lf 10000343173)) (node (lf 6863008549520194945170) (lf 972854491231944716) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1558295504352788506) (lf 14228217940)) (node (node (lf 5436219409) (lf 864793389747929146) (lf 5436219409) (lf 5436219409)) (node (lf 1414164371814629402) (lf 747682205907861530) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 13503516619794991923246) (lf 13422362668)) (node (node (lf 10537361557) (lf 981902374967394390) (lf 10537361557) (lf 10537361557)) (node (lf 126457663258818) (lf 972870983906361386) (lf 126457663258818) (lf 126457663258818)) (lf 3293453) (lf 14630469708)) (node (node (lf 100067236438178) (lf 7969759126551875895304) (lf 100067236438178) (lf 100067236438178)) (lf 14698569875) (lf 3195211) (lf 900822184887795752))) (node (node (node (lf 79791760605864921497911300) (lf 981883680853688372) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 99517749035156) (lf 7453223277486374420500) (lf 99517749035156) (lf 99517749035156)) (lf 105785658228184424395685918) (lf 136347495235595)) (node (node (lf 14161240211) (lf 9150539929242110165056) (lf 14161240211) (lf 14161240211)) (node (lf 69823216705591) (lf 6789167521225479897124) (lf 69823216705591) (lf 69823216705591)) (lf 2023543) (lf 126455917625396)) (node (node (lf 12819095707) (lf 1117015861346893920) (lf 12819095707) (lf 12819095707)) (node (lf 1646729) (lf 118753162035248) (lf 1646729) (lf 1646729)) (lf 3293463) (lf 123159664394326)) (node (node (lf 58827831877675) (lf 855758701360300040) (lf 58827831877675) (lf 58827831877675)) (lf 117112082825364) (lf 3277145) (lf 6711509032))) (node (node (node (lf 1155085) (lf 98964503085108) (lf 1155085) (lf 1155085)) (node (lf 135801968320663) (lf 882786896194338836) (lf 135801968320663) (lf 135801968320663)) (lf 15101313240) (lf 8456585227)) (node (node (lf 954862087049461892) (lf 954873077803089992) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1441187619047669808) (lf 7969876235535350530084) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 2039929) (lf 12214845494)) (node (node (lf 123158188490896) (lf 666607514862911496) (lf 123158188490896) (lf 123158188490896)) (node (lf 42336231399437) (lf 101162452385848) (lf 42336231399437) (lf 42336231399437)) (lf 3195179) (lf 868452)) (node (node (lf 3288719403) (lf 666609713886167052) (lf 3288719403) (lf 3288719403)) (lf 9076798002144061571222) (lf 3408231) (lf 136347898544168))))))
set_option maxRecDepth 524288 in
private def p19219 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1546124613840231920f0c07303c1184605e8c6a86e301d41b8460f80de315a304c06f18cd078e10381e280bf014402f405b80a2016a02ec05100b901860288060824701c409141b780aa06da043c06f010d04960388124824f01c4093408380de020a1b7c07506dd06f602a81bc837301540dc41bb80aa06ea087c053021d042602981088217014c085410d80a604321b6c07506d90216037808483cb01cc0f245f58c4a185a2f7c6250be9168e30f85a28aa7187c2a945bd8c56317a2d8c62b0b7916662d885988b0b16c42c245e78bde179a2ecc5ef0bb1171e2f785c68b7717bc2dd456f8bde15ba302c6130c11180630986008b8b184c2e245b98c2616e22fbc6130bed148e31985228bfb18cc30245ed8c6617f22d6c5ad0bd9173e2d685ce8b6b16b42da45eb8bd618422f4c60f0bd1177e30785de8b4b183c2d245218c5a14822d9c62d0b65133e30e84ce8c33186c26746158c32133a291c615099d004629180108a4314840084c0580aa3012610c0cd00a630825f7c4f517dd2f3e03d8bce97a301ec5e8408f80ee023a045c07701150dd603e837483d301ec0f441eb80f607aa0f6c07b03d92e8603d8ba083df01ec0f7408980ee0222046c07701192e7603c8b9c826301e4098412f80f204ba099c07902652eae1888baa86c7010c1b14c7d82ae305a297c52f0c3e16241114c1f8176307a63dc157022917262e483a498f3056c23e817888e711cc23a8c778772112a2d5c1cf18ed15d62ba861f0b5531de0e989c68b8316b42e049518a6e158e315856291d725444754c7582b611fa639c1890351010602080668a9312b4033409b8a92026a61acc35010d31c61af806698df0054238406d808601b260cc03d18311556307855498db0d5c19f4c6580a23192612cc25013530161038c048b7f18b42df437780fa0dda2a1c0510136150c315852b00be00140d74c278136309c084437980fa0de2635c34b074131a6133810698cf00ac043454b8136152c2f58611098531960e88bbd1809151e2a3809a98c7030c05845478a8e30c402f454d8a9a026a1b8c4b506e1318661885cc92a314644a84c5f8a86026a0d7c1af03712ef65de822298bb11e41d34c5b8402088a62cc051039a00bc02d4c15986216222bcc5110985041e02881070bd615e40db800d000a3052083c0510a66157c0834c25984a06ea2c1c5eb0b0530d661a809a8a8b151404d4c5780a202d4041805d18ab30c429d41e185760782629c07303c1314628c8852989f14543c64c4d807e11c2625c5cf0b5a1502624c4590f1914fe2c185eb0a7d149e29385ce988331043c64c47831230f625281c092cf30f44b34c45873611ca317c54b0135174e31785d2988708a41234c418a2a1e2a61fc15f05f530f628d895c987714744b34bff81862ffa2a8c5510c5a14b2603c163180d0afe11482be8afb18ac2be4c398c3e15d2618c61f0a5d307e02a81d1183d2f7e029809b184e043a15fc24717be0afa2d3c6330b4d302e05682fa91f723e428a88fa8a7318b429c4221980608822b9c4cf181617c20f1c07300aa061c61881e30ae615fe316857e984b30942ba4c3780aa30c261ac5430c5614da293c09b0a4e1532619c547013530c60c381b88b17014c2c54c2f818a3032083c05b0006041a616c03f00c530ae0298106985300fc032458b8b16026a2adc61f0ab5309e2ad8c258c3e151a2c5c549176e041a292c5250b152ffe03b814317fd308e2d085578c56155a608c05b1803026c600852a8ad3183c2b44245848a1a722b8cc110ae130860a48106983f00b402d4c1d8c5615c22b2c62d0ac9306e04d85650c5a151260cc0c100c5305e06781148abb15743078576982b041c02d8c138aae3046315852a981f18b42a84c0d8082018a605c6330c292ea603e8ba8981314942bc4c0784de04520d7c579013614942a541a7834e005c0d74c05830e06da601c09b0b0e3006315854297ff01140444bfd81420bea5fdc21717f306240df4bf7842e2fd60c481c097e71454366413580f204d25f8c39b08ed0bd61cd847e85e70bd405582f28b3f02b417b45298a52167a5efcbdf0b4d2fbe20e850a97db064c0ca84dc97d7048409d45918c5e16421f3c4ed07cd2fa6116825a97cf13dc155850a97cb2eb40134be3876210745f0c0f507b5166e319859a97bf18cc2c746178c2e133a2eac6250ba92f762e885e18c6617825edc43b17b3133c2f186250c2d177631985dc97af0b34167823b03d52f565e984dc8b2718942c94bd38042008c2454bd1842a07a25e7c21303d52f362028bcb87560f225e4c01500460caa5e3ca4903ee2d6a5e2c18d03160b425e1c2cd05a201ec0c5821503d52f061fd83f501c101a61b38068977f01f41cb831106f12ef62b8862b0b0d05961cd816507f611ba5ddc0a3015a05e25dcc33f09f20cf2032c0c500c92ede307855c976b0cfc5d9c49f094613725d8c22f04b12ebe0548026975b06340c784dc97570e5c19e4ba987320de25d3c4d109ae0ffa5d2c38b07492e8e062815702f111c6062806286c703141b1806482ff033c07d417b82fe027c0bd436586ca019a1b9c07d072e0dca236c471015a11b25d0c19103d117ce31785f2973f0dac21f46318c6618c25cec0df02610ede1da83b7004d2e6e0c88213038d2e6622883af08712e5e204839d06a1) (ReplayFast.packedGroup 6 0x7440e68ae89a5b0d9c0354ae1840206ba4a8c0b9029a04e421b8c8912a22b8266fc183041e06e2651c3a1186b30d42e64bdb8032007c01283b707b92c8605680a302f92bae185837895c3032c09c81248ad72fb40df4123857607cc2b581230006003429f456b8ad615a42c1853d03c200140414add886e049a29fc1ff0a7d18be02981510c5d2b1e18082ca958b110c5df4ac38bfa163a560c117051518a62cc86290a051a4e36e869301ca1d4a55dc22b02422f6a553c3b1151b13f426e4a87876a0cb2542c31f14e3120c2464a3b863a1232510c15919fd132618f84c88b8f171c2fc4a19846603bc12f4a178092023a4c8cb11164e12d4597498d8906123c4c5ccdf0bf515c62b8805e930b12d4590498395ea2a3c1328ad48ce7068424a466b80c6029c05282fb060519662118d288ca3194450a837b142119461be837f154d19362108d288c8f145432846438642190630c80778bb20f22031c0630c9a01dc28a866a8c7b10941ec463b891e18e62fb85948c6f089c124407780c6193403b85150ce50afe20c8cd280ef328c009830108e201dc15f863b0c7a285a15fc0a7003a06fc03d807915122aec5628ac7131a099c15f4077802611c418080a7003a06fc03d80770c7a18e431b863f134a075c587463f839a07244db4639814e00740df807b159e2b7431c8995057f074432c4077860201dc15d863f0c7a0afa31fc1f503e228ea31ec0131a5918ee03b807903ea07c450c42bf944207cc575406380c605cc15f463995c22a341338ace8c6b120c0ef84b8857f191c28b865080c7029c00e81bf00360ab4651801301f218fc31a8a670c76260c156809d014a18e431e86370c8604843208063057e109c0bc40638c6e02740098063003a01e45438985039a06ac54242bf813a004c031828d0152029403c898b057e2b041f2847715850afe13381cd057d262e03c898b04ce0c044c84a67883a334a4c1c07d00f234ca31fc2ad0c7e260c31d463f8c6a18e4072863e930718f400d8013055a03e4053801d037e027403180a505f618dc32882df14ce260c0e88a708977120c0ef836b097534d61248ab58b32176a50bc07700f601e450b8ab303e62ad2699c3b30895328e0528ca28b5318142d44d31834233b2697c483091d34b600e81a89a5700ac02e8c550c1134a627a850a9a4f084c0c881c08fcb304c61547d98092022a3e9c7e50fb20c743e94d2587362ed20ccc19703321372691c4dd03320b42690c07303fe18ba68fc47d08e931b61848c6c9a3b01d41c885bc9a3711ec22f4d1982be0b1c0974d1796da0d2c5bd4d15831607a2689c93b0a32237a688c3b919a1343e20c8be187622f82686c483092534261be837b1409294e15a815902fa13d421082f30a1634245294d0b8a321ba2529ca5305e605640bb82d1027e13d40be84210a1611fc1fa84dd093e0c54157825f175a122a529c15919cd29460618a08949b294452983931499342611782ae9a0f00ac1be80848a7f07cc29f4d05869e0d2c5544a518716294229fc0830a7e314a681c149019a048a680c0bd0716309a633c03918cd33fe03d8215016115461a683c70aa2017267ec0c9019a27da2a8c55101d1309e0298c268aeb121c27d84dc85c308240c38267037a15d41704cfb87e6057406b811c99f30fbc67bc39b068533861cb8ce099eb057c163821505e133ce1638bd099e313dc154850a883f106420f832a99df0b8c11a82ca99db12042474ceb8bda17c2674c3b9088d0406068812e81fb040400a80fc99cf085417c4ce588c60dd2671c3b307b13386188833e866717bc3034329865200641994cdf8b32091a66ec3b307b5336e265848c8ba708bc16844c98ba617cc24684c9079133661d983de99af08bc12f4cd587620f72669c3b107b533460968446999f085417b4ccd87661112665c17102d602c2664c0f504bd17962e285e4998f062c0f54cc580ea01cc661c483097510fe1d6843e987f08541638c3e98c701dc6314cc186120d5419e4a3d80920222237c0bd016a02ec51e4441873605541fa8cbd088205c4237403d807a022265fc0d718f532f62208b9c99770374117812e9973010c1b24cb7829e099c6154cb5877211842224cb381a2055409f812e9963069c0d4823104b532be18483fb191d021e05c80370702021a656c315062613722b8c571037132ae116825899530d740334ca787360d12652c2b905f52de61c78b7894a30e3c5284ca380360452650c02101f1327e015834b0702017464ecc550109326e1a7805d0a6a173c1d34c5f840e061c0398055186618bc61c858318bd32660558176992f0aec0a58122992b0b9c0584c938106039c2a9853a99230994610855d0375323e1cd833c8aef15dc6024c8d8ac60492635cc6b01cd322e015805a99130e040424c8786ae0cf2008c109176e0042642c0a1013e0bda641c025065932061a7806098ff2eb40d44c6b8aae153a633c3c701d13196184834498bf06dc0f2826305720bc262bc2b9024530d6618805e984b0c2419f45c98b7a17222bbc5770b4a0a8a319c30906ae0cba316c2b905fa0bc2315c30906591896184832e8c3b098c17c430f8106187429d430d861e0c3426e461f829a16f22cdc59b0b1d0a26297805a85030a0426a82888c3b30c402d4579872a15e230dc06f186906be02a81ae8c2f)) (q (ReplayFast.packedGroup 6 0x3d41f0825f009e0c341964d3f9a7e123424088368f9320440d087c89c2317842f84e0f86423564706cd9f0929311662283fe81ff005c01080fe9c0f08bc1568e069c170ad412d4e0986362e2c5c4837d149117163a585c50e71218628b886110fe171442e4e039c061caa702ce050e5d381e5e182589c0b10143af4e0388121d32700c375003203fe07f89329b7f089c0cf8dbe9bff0564673c2d119ce0b326fec39906e935fe18d8bcc8b8b0eb41b5840f06360e741e483830b8a175a499cd7f028910564998415120d37ee3bc8737081e1d626d7c29b0d6d0a5e6d786cf0da20a5c3714167814a059a6fcc39908e937de6f982ca9bdf1ce428a87369bd701e400e8de29b5f37ac6f78dae9beb045c140485790ae0a843db412b8256378a6f9c23b047a009a680c0751a0137c637482910d4537be14e828f0df936be6d788908ec71d8c1b5873c9bdb0514061817c9bd70a4c14e86e89bd30abc2854bd7833e091a560c3b1083a0f620b3c0ab02ce2f5a094c4f7046a0b2c1668bcf025204ac5604d63804e08ec6b1466f99de0b8c3374de7808a02226ddc1a51b753796011801901f1378e16882cd1bc308540f5462989ca18a41234ddf83a227523d6c1a50f5905de05681768b27164c2f7824d1bbe124a0bbc0a302ed377e18c80e307bd377611a84f709b901de03b85f89b6b0c846da47a5834a068c3d24ddb8a2a1b8a4abc51b12ad240e190831f120536fe14882469b53170c1c149678642256e6df85d7079120ae4b3851512b517d628b882b101a20c41d6822709d6120c30a85f50c0a178c6d484b69bb307746614d359a6a0f3a6dac0e51b6a34326d8cdb10bf1375e0d187b09bab08d467782e309ee0aac5e782829ba70c842464dd18b2a17dc6764dcf844e13bc2914dcd844e091a6e5c4fb050d19be5e7866e9b9301fc09e4dc78a321e3a6e2c29b0ffd370e28c87829b83089c14781a5048d0e161c285c7092536fe2fb8a709b7b011c047498b8526262c6b64dbb83461eba410c8250a2e20824b1c599049925564b1851712a92186432851710c136e611a82e3059918de02380888b3709a42cd86369b6f18e41264db58bf217ec2cc85d91b6609326cac29d1b2936ce26683cc9b6317641e7495b8a2e256a6d7c2910f9936b646a8519125936ae0ba80b09877068c6764bcb86422f2a559c311156503b603e83b707b20f6c18580ed004d10e622c8438956f01f401380f9156d23ee05682f891df034407c48ed91de146428a88ec91df23bc28e895291bf23ec28c88de91f7238428e893a91eb23ec28c8c3a91e723cc28d851d0a2a23d2479c8f30a32147c4af48f391fa145c4794da98a1a10e26d3c5170e4d36166d2851d1b093696440851910a9368e011801901fd368600c81aa87770eec0134d9f8bb217e26a1c0e50d312f766a18622887f0eb421f8bdd0791367607286889a2f345c4eb4d9b82aa04c26ccc0ab02f923c647885190a3e255a478c8f70a2e23c246ec9390a322372427c8690a32213a6cbc31f17993656149888e9b270a4c14f869e91bf145446f4d918a2a23da6c7c40f08061cb26c6c1550161362e3718d898a2a1b926c3c155025d361628a8856994705540bc4203817a328a091c2030245360e062806a8a7f02dc29f4d33817e088a170c14f05c1346e1c68d1a8c2702ec3094d1f83a634ca4a8c05512a12b760a68adc991302e46444cbd82b6347a64fc0b9193d078610481e086e30e4c1b8460f8056183a135c19304d50db61c5836c970305845c04ba182ae045a304c0b50c11287611782ca8cbb058465e465584262e82329c65d143a01bc03a86550ca6069c5124d8186ee0dd41d98ab786160f7a18bc37706ea009418b8cd103dd287655b865d00de01cc32a81a70ca6287255bcab703d602bc6c04ab7804a2ace1cb83748cbb195432e80c30116011c046865300e201d40a08ab68ccf04b4224465d8caa2acc0518375004a006432e8655011e06b43334ab3811a022c00b8019008e0dd405781eb0ccf01c4039865302822aca329c6530346067c333465d8142028c0f5802506e9194e32e81a50ca52bbe6c1899d03a22bba6c1c1c9039a271a6c0c31106e935fe061808a9afb0e6c1f78cc09af706940fd4d79884a11fa6bbc12d1acd19be11a82828cdb17bc247466388360f6232ac6630cda19bc66286070bde120c24781a10ca935d600a8023065909ae13581c29ae706240e14d7189b60a1a529c30114a535be11782cc9adb0c846864d6b89fa13ec1a047d186420c7c3e8430f80560c3a060c3f517e100f6060803c9ad3062c0d44d678766111a6b2c1610201358e26e830d1ac31224013436d860e0dec1b64bcf83222f3a187c0b5061d357e0628d2c9abb01ac03280a31ab7006419e4d59875a0f22570c18315c12e06221813096ef098c67a4b4597022ddc25a8b449aaf33741954d55829e351a4a8c073030e148201cc03912a1117622e85ad0ac1354e05d81d1040216f4613852b0006016a6a8c187035d353e1278d4d8c72125261bc207186d352e61c81b895c307245704d4993d20dfc4bb46218a06148c3104d47841a31a26a2cb07039a2cda6a1c591049d35060d18c429a7f069424a4d3d8902123262cc3ab07cd06d662c852b036a16f269dc1c9039a272a69cc98b19d934de2d983228abb06f42ae810e9a67) (ReplayFast.packedGroup 6 0xea42698319061a35e422784950be2178421d88ec847b01dc07f8167084a343c07a822f04be2f0c0968469023e066c47a88ed1b8e079e47388d511fa233c22c83c881ff059c11780f504b603fc1ed84d3061a12c415a40ff884e0ad203bc16702e601dc149822f046a079c1498235045e089403b848304e2147411e8317075e0eb407f880b110e069423543af9022222c46981a513150c5e428883d109a0eb42728642852701dc27f88f500ee09c428e829309fe1454476843f11ad0a4e0b383170a2a23a43a088d684e301dc27f88de83cf14744298813111e06946ca82270c5103fe241829280ef03fc03b8473046a08bc11e8d131b0a079c4768465034a0ebc1908dac83cf20e4495894f117223e419081e680ef08d4117816700ee19340b982ae80ef059c0b98271096208f4233807711d6240c6ac85d70bee17462558d3e80ef09c411e822f00ee119c1d684b1046a08944b3895b051e0c7c709881688cf237411a8225051e263470981a30f5509c60b38173045e09c421ccc5110fd09c6258823d045e08d4112848304e201dc1d684391be21904190885888732194437884b064210e211ec22f047a136c0b3812d19a2112c2318e0084e308bc42741e79b822ad46ac40ff81fe079c3c5816701fe079c233817302ce0c5c13888ed087e146446a446781fe079c3ac431788c234420f3c16708f204dc21084b1065211fc0b9846708c2178c1bb813f0282079c46e8903171a2d6c5248a8117162e241c980bf00660df40428c4b0749079e0b3842102e6178c0a0813f023e11fc230846706ee113c258832903ce17440d38317075a175218bc62114922e2c18b8b8906fa206a2e8c167084211fc2338171095612c43268cf104be294c165818b0ba1079e0b3842102e6178c0a0847f08ce12c40b8806b02d619346f580b103ce069c15782ed05962f3c2f7880f0a3220922f7c329062e1f4c0d08af1133e074456c41e782ce10840b8816b1bd611fc23384b10c9a02c40b985e3027e12ac678825f14a60b2c0f385d1835213ae00c833e88e705cc0b34465902a0f2e28c883a875f386c6ac4317978e2bfa138c953087e24b207fc167075e05cc46f80ff11da23d421f8dac81ff23d409682d1062e339c07f827111bd03fe09680ff1bc509c609682cd05a208546f18017178637ac12c82711a460ea40b3812d1266038c0ee83cb0bae181466183690cce118c665431782ce02b423283170ccd0ebe0b38173075d0f2618e843c875f0f242f1812d023e12c44758757120635642e885e1075e251428c88e4875f0ebc624843a80ef01dc275893e80ef11cc494882f126221dc19083ab034a01da1e4c5e3025a047c1e48473096217bc3bb843f0a3223423bbc51911b117be22c83af0bde175621f85d48bdf146438b44eb8a32238a239c4eb0a3211ca275c51911b50f262f1812d079213ac497843f124913ae2f1811f075e13ac21f874a89d7209448f877709d62e7a1e4c929127e20bc498832107560f242eb85f71ada06843f745e397860b346f18dff01fe0aa412c44eb8bc617bc69744e989d213ac454477783421f9a3a0c3ab12cd175621d85e30baa356418f87288cdb0c74339462186420c7c48046199c46091a303c1a51b6e34322fac4f909ba179e2438d608a1b14543bd429389ca0a4a0b3c1670a2a14343bd441b8762334c1ef841b0bcb013c19685c5804a06a22c9cdc511f910f6686836b0be2178421e450d8a36059e0b3877902ce12de28b878e88d70c846b68d9f1ab10a4e11382930c4110e6278864087070e0c3b9416782ce1dcc0b383838a2e1e0a0b3c1671c420e0c3bb81670cda11b45ec8dd508d60e0c2418ab30ed21b6c21c83a9099a0ebc4138941124206941b585930c0e12dc2868b98887310e444e880d116622941b581a508b22e6221cc483044e171430c85e70ebe1d043bd836b0871171627584f11281059e1c1877717b2381c0b383831baa12c419487690db61d443a0836b15fa06942fa88328b87384468643838b8a38845ec85c508d6145c6ea866d0dca1dc4258878d0a2e0e0c44f88ab11320dac2f243838906145c11388610e96089c241851706d60e7418e87c907062b042e148618a2e24147128910904306946eb466d97b211ac0b345c58a2e2f647038e27096221843b8866d0a2e17143c6466d8a2e208449c891f120e0694241836b073a0c743368da890c3145c434886110ed389e5ec8e0702cd38961b587c895fb2acc190836b034e2bf2711c6391a192f66711851917b21dea711cbd90e39386e6cf8d0c97b3145c28f87269733069c58245e5873a0c745cc85e507051f2627883af17b111ce46988e30f920c841d5807780ee35b2235c22f01ea0ab412d44698552386a0b3c12d02ce3444234846b156611ca095c02102553886258841c8f5b068c3d64167825a059c26d8de3076603fa560c829034a19b220ec3b1083a2b041ed804d0c55387e2dd85f89c0f08bc1568e07027e096a5eccbd91731375e6eb88089c3b0c7c48f41f9834a08740fc4e1b81ea096a6f8c4e909d6210a22ac45308aa1d72147cdf1051e0a6c34f4e19890612e2691cd231bc5059e0968cd10896059c6fc4e178b0a17ea70ac1a10d39384e0d2898c9bb306cc24d43cd879a367c5384859863e216221fc36b0642356421f85d7023e18146ec82d0861b))) (q (q (ReplayFast.packedGroup 6 0x14643f948e19146230c16b88e0927f1ce428c8714927b0a44352493b8d46146435c4931884a0f6a497c1f503e6296243cc879125e25ac0f8896e925f07cc0fa8996925b269425a89b48ba701ec03c85d290f325b44ca81f7136d08fe0128023047d20c60b98dc70e4901060628040900b1b3c3f8c6ef01ca1a1a3dac0c902a20422122c1d90489180e3da8879034220122e3cdbb1062067c3f84387870e171c24a44cb8996091a294c5290c0515ce28c8724891b15cc246492b817a209a25bc4b70ef124a637181a50f010f9e28c894687930f9c1e4877a914b02fc452492589f60a2a160c22903be0b02490c4ef1bb1247e0d18291044e263248dc21717f606fc0c98258922f0fbc5d5456b842e15aa482c283050e058c2358aa7022d240e16a82bc9203005c64148fd808a023a47cc23104b123d6062817891db0d2c5ad4269836608ac134421f9172075c10f48eb857e1064474c04d07b103e602680f8800f001c05e805f0a6a173c2998525071e20ec28f83a68cc70ec4331443f89a610fa472c0b500bd238e00c8066917300bc45c48dd805e017246dc02b0105236628a878291af033408448d5819a0492469c19903d123461cc8aea919f10d409848bd83322f4210fcc15043d22ee196802301f122e60eb805a916700ac02e48a981021b2a452c205180620ea44ec183037116d62da85409123064410981be82bb035c0ae488f872e0c441a2488b834e31cc444c22d054e012c12d4887861637f2440c0cf023121fe0b1811a90fb118c23f487787160e8a43ac0f517d121a626d84d507fd218e1db83d890c30a9c5f44859854e32aa42bc04f00f90e461c8838d072a2e422a3c0510a8d21562528c6c8b1b173c2c6485381ae2e022a8c02d0aa1214605d805e909f14c402e484d8452148a425cceb093920f626e83d304bd20ee1028d329073033c5d041b580aa06d22bcc2110af120be11d82ca905b0e2c5bc4827869600c402e481f809a2f2407d481b807e019a40bc23304b520562e183fe824702dc091481385b21b9a408c0a11b31203e0aa8134901b2c8c0e689ce9017145c35747c988c233a23d5c1df09262b0c25c47a5876a0f7a0bec159190a05f231fcb3d15be07dc517407d80fa18fa3bbc777167e28fc0fa8af08eef1ddc0f881f7146d1dde51381f315c91da61dc8a8c8ebf077c15e4741808601920aec15d022d199e01b8c888c87062c0f745ef8a2a17ba320c22f04b518a6314877b0a361e3a31fc30b004d18a628a85170ef117be2f786e48c43032408446198a2a181e28d877a8bdf0a7c35c4411882214546fd45e3850e0a0c0b181168bc3275c5aa81d11655175610b81c08ba337e422545c387360cfa2c9c22d151915b615d86a08a7f0a8435c44e99bfa112a21dc4fb08761372266c30908c90ebe1d789991a3e2b4a249c19f188511ae143846781b61372232c2310466009a21dc23708c90eb61dc8444853b0a7428a83ac875f10ec1d744658472009a22ac0551aa510ee0eb81c91351105607a8260882310ec2088414862f0c5c5b4443f89b60a0a14ec727053a164c440429d853a215a21dc91b1276103c4af44118826104448b443985ae1c4a1f3c4550ed211643af43cb9b1e380a1e4c77108a21d9a1d7cb191a3e270a1d6c6e31b5e1c92187c8bd05be2222172c4f705c9034e06980d509b90c3627084e885cb08e414142b185361c9a14bc2e5192906b60d6875884e31b0c20986be83cf104c3a641ad8e6e10143b24171998e287203bc16702e601da095cd4d048d04a628a86fe81ff1bf414886b680ef08f403b40ed890628ea03bc0ff00ee0f2c09484db044a135411d823507b60f6407180f3063237a40d682b1052e2be418680ed16ea04ac0b88839034a21f20b8c36b10ea181c416412b825a112a094c07702ce04a415f83b1025613f409f8d22825701dc0b3812908ce0afa094c07702ce119409583cb01fe05ac08b812911ea3614241827102e20f6c1f0843f07520c6408f84930be2178447681e70876113c6bc417182ce11e409b82b9028604fc5e18de31572289c54880251a060dcc2b68b071606173c05c837d174904a60b383cb00ee11940b880ff026e0ae4255846b07b60f8421f83a909a60ed418c87d9023e142c6f48373197204a423f81a7058e09b4227830f087217442f885e10bba10ec49e83e712990c3e1d683af079212d458b8b3f146e26fc31f81f7061d11ae255813f1bc612c4234c025068111960b383b3025a378c012846488cf05ac09f8ce6879703fc03b8167084a106421383cb08ce3614138846b046a10fc09688f5023e11a2235c167079608d403b8467087e109421380ff083204b447a8d8504e2047c23583df0632186426681e688d723d46c282710752079e47681e7123624b418e85c3173d119e03b83cb027e119a234c59303cf23b428c81e688cf0f4c11a8167084a378c69180251ad511966bb8ce508950f2e07f816700ee109c6d2827111ea0a5c4c682271122146445d427184e206941e5443f9bc6005c49943c993e62cec5b08b4914aa00bc0c1853e875f27ac5ae8b47149e00bc0c2853e875b2b9458184b516150c5e1be8b6a861b207c0d2886285270c241a042718f4a215207fc16702e603fc11ec5150a3a1c9a07fc07702ce08bc07a825f178604b408f819b01fe11a411e83db07c2) (ReplayFast.packedGroup 6 0x8c01080d713f612a41a281110385035e02a80a1002a035c0e88c7112d1035e541819500aa02bc06b89f700e2008c0f08a0d072a0aec4b48369092e0dc61af833e86d32a0c0508ae1181a27e215dc19501ae27dc03880e100aa02bc06d80d900460aec169c34717690aee2a18547092e00c456041e194fe2a0c2bc819501ae27dc03880e100aa02bc01183fb068a0cf424b83470a85065602a80af01ae27dc06d80d90046065202ac0d713ee036c06c8023057601540cac14d141a0fec5d9834480ab006c13982bb0162294450789ff071e0b4c05981e114060efc4fd80d713ee01c40d78055140e0aec06b89f700e203640708023092e223c19f8bc118da0d7c5068a05141206544b44055941e0e4c00d8273057602c405981e114060efc4fd805501ae27dc03880d901c2031c1b4811117820bec50682b9029a306c56e4369941e0e4c1b482d3003609cc15d80b10166078450183bf13f6035c4fb80db01c2031c0118345092e0dc423b8a0c86e30154038814d0c2e026c131856908b50b4e15d83bf13f6036c06c8023176a0d7c29342bb85a60efc4fd84a7057627f41c480a300aa035c4fb807101c20e6c1cb8a0d140e283c0a684370a9a17041b88a550a4f25a4226c1d113fd0b4e25382bb13fa035c4fb80db07360e5c506844d140e283c21b84b50fd90aee06b89f705a6053415d42d3872e035c4fb807101c20e241df89fb00aa026c2b480c70042281c0f482b915ba0aee1cd8a0c83c3129c50780d713ee052c1df89fb00aa01c407081e10576026c2f482d307c6035c4fb814b07f60fcc5068a0b0a22346c50442d381ae27dc03880e102960efc4fd8055057615342e0802305a628344478341140e0d5c504843706da2812169c023194d0aee06c80d7072a0e4c5068a071782223a0f0c497141e035c4fb814b05aa0efc4fd805500e2036407080c700460054010852713fa0b4c0c382bb0afe07840f284b5140e29fc04d8a530ad2049c0d4843513f22ea40d08a0d0a2223222bfc07101c2031c2c0857f0ad215140938393086a2efc5034527859a07a2253cac314110efe1df80d901b609fc26e8021094e0702254c4a7095213721dfc021037d038629381fd004206fc2938a0f041627f432a821114060b1c4fb8023003600546f982b9018e09cc131827b13ea03841df80c1177e28345038add0ace156c610452793f608044ff445b994a2b721fec357140a0dbe018833588f60e344af420384e6045a0cac051071a2b0c22d4193840628dc5068193032a28fc505847b141e06444fe820b00e60e3c5618025002e0cd419f8855068e0d7c502896900a20dbc5df83b917da0ff44fa815108b73004413436f871e281c4da8a91096a0c1c4b34335941e27f410580731586028c1cb8335140e12d444e847b071e01441a78915196a246448983a708b6149a101c025068a223c1a083890736281c5078a0d040627ec0c889fd096a0d6c1af8357141625a45028d0908f60c1c4b3861084070e6c5068389068e0d6c1af8357141625a45028d0908f60c1c01886110406172c0e685bf13f20dbc0c584b513f92ad66408a0a90a307444284a919586281c4da838b074109ce5048273071a2ad2139ca09158609cc4fd814702ae05540ac8a9113e92b0e05e8578958331b45024a91940627dc67e820d04ce2a42541c0bb0af3130c4b4427382ae09cc4fa456d988e27e2139c1591406056c506815513ee02ac13981c1037e125c1318a0f1842157c2f5857884e70564501815513ee09cc0c981910ada27f2139c4c3028e02ac4b484a517ea070469381c513f227f41318273141e01cc10589f514122a0c05e815519fa162a55ac15b141915b6169856c952301c42c548dd912201cc4fe460d817a151a2b0c5cf0ac1130e1af8d82837b283c1c780bf092e07f405783e3066e18344fa8053029e06f44fd821313fa34842f584bf098612d42888a07141a2efc1f788dc837b053c02982670aba30cc5ef8c39001a06f22aec00900161572306c3390c1923762308cdd141612ac20841e393ea0544506814913ee125c4ff8a0f09f202bc0538339158a281c25a81e313f22eb401380dd1769227603389688f4f125c50581fd0086013c4b489f9017a0d3c46e852b183a1e9c4fe821313f6073444e47a793f227fc0f881d70f4d119e06c8466951b173c62e847495070e2c1c68a07141a28dc447462d822a27d210fc1ff03e2087c3168c5295030fec5064a7f871e282223bc44b08ed09ce0ec81cd140209cc4fd405f817a017a52ac30719722812529c0731aa1293e67a89f683c707240f881e2835f08040d78181030e37844fe45718002002c2b848f798d227d2306c211071e0cf419f83e307f60fcc24b8a0d141614440a984c31a3617a430648bf84b22fa4446c04b01f50b5e45a88f705ae2322442c885111a0b7c45f488585b60b644424a3f87e20fac26e4a3787ea0fe45f64439902610e4393481390261bfa419c51b106525364a6875a8d071b0c34180e50d7528be6848a7e936b26d4541837f141126d61c0837b140d21de05e8c3510ed269619083ab07990cc60278330931702d4695496f860e25b61bd8877096a259e2e585bf06dd21de1bd88768d031a7435480e50d01257e05e8c9a92b7312c1d1495385a2057c165481390261ba24a6cd430dc9251e06e812e9283)) (q (ReplayFast.packedGroup 6 0x17e00380a1098625a40e881bf13f5017600380b30986016c4b44055801200344fa8a03098625a40eb805513f6099c32b405591ba0026501805513f6017c02e8a05003601cc4fe819100ea281c003885713f20024131800d13ea053c05984c312d227fc6158c131171017602f80090002098c00689f5029e001c05984c312d228241a587e500b9017e00689f5029e001c05980a1098625a402885bd0a56282403d89ff140a017c0eb856c80f7001c051885480ab00344fa8a03029e001c05984c312d211346a3400d80aa0432003c01b04e60034003839b141a05444fa8117001a001c1cd8a0d02a201544fa4007898625a44ff810313f6074400680d713ea053c501827319fe27f4003807b0a56307460281050d55035e003810c80f7001c50484c312d227fc08189fb03a22a0c02f8061140a0d1c184833c800f2824261896913fe040c4fd81d1150609cc03d8a0319fe27f40038497186e307429580d707e62ad206bc4c312d227fc08189fb03a22824139807b140633fc4fe8007092e30dc60e852b00be281419b800d13ea05240a889f7141a01e41fa83ef01621e9c0f14007801a2824261896913fe040c4fd81d1150601544fa8151141a0fbc505834f00c231b400340559412042c08189fb13fe130c4b483f307f6282c506834f08f6036c2e6805480f700340a7815303250036504810b13fe040c4fd8201098625a40e88a83003609cc0c389fd001a2814018834b00be151c29580750016307450381b7072e098c67f82d2801b061c4fe807b1412042c4ff810313f60804261896903a22a0c0288273061200346198075140e0e5c67f80b11406035c24b81bd0ae20d1c5d540d780ea281c1cb8c6c801b061c4fe807b141227fc1398213001a0cfc67f80b1067a06f4501400d842630e408584c312d227fc08189fb03a22a0c1cb8a0700ea00341a08497037606bc501400d898625a402889ff1506042c08189fb04020e5c50380750a8a15940e8839b141a34742c3822305fa02bc0c389fd04e60f8c0f28a0305f2333c13182b9058e06dc4fb800d01ae049a0f2c9ff020627ec1008a83098625a4028810b072e281c03a854d0b5a07441cd8a0d1a3a161c507822305fa144422f84791641061e504810b13fe040c4fd8201098625a40e88a8300a209cc039818714a6348461984970b0617ac618805f140a0c241098ce1067e281c50780af096a22940f284c105fa0b6462f8a028427130c4b489ff020627ec1a380da80bf00c41a5805e8377042c4ff810313f60804261896903a22a0c00d82730c2e098c15d410383762824081821313fa283c05789ff1506130c4b48855094a281467081e1140d06ee50484c312d212940dd80e11419040e50484a502050b4e50182bb84ce18b2101c031069621da0f0c393069625ba0ddc357140a0d6c50584c306de25a20cacbed0381064e54089f4821b006c1014103832630f2070c39b13fe03841a283e307f628dc4fa81bb0a56155c0e181c104c6085c086814f140503860708a0b069e2b0c182830906222814503838b1a4e27f44b68a0e81c30d6c67c40df83ae27fa06dc1d1150630c4030405595060e9a003ca0500620d3c0e88877140e14cc292852b0aae0d3c0e88201150609cc1cb8ce1111e31b41f18a0507fa28341fd89f500aa280c11182fd000e036c30e810c81b705241b489f6800f00c42958c1d0a5a0d3c0e882011506014410a89fd141e01cc602838f0b7a001c081895080ab27d40a788f6803731bc4b480db092e006c131805513ea0384011819513f6099c1328a03140207840488151029228344fb839b0602037406f8cf513fa27fc0c381d10372307429582d300c107860ca89fb13fe0384541810b01b6125c637896903a2294c4fe805513ea006c1338a0304c606bc0f0807105fa293a0f0ca83035e088c0058d4b0b11065625280da82170aec50440db9412008c06d833f068e01544fa8ac3032a28340f08969021602640a489f706ae281441385350b9e0e8c56289b486d300c443b8ac5140d042e0f089691586042c15dc38f141d078601180db06e10656561802301b60cfc02a89f502a20e34085835f12d1042e01180db067e0d1c1a283e300aa27d407080c70212309c5db8001109d036e02a89f501c2031c1c4839b072e28345038a0902a201d45618c2714122b0c02a89f500a60e241cd8a0d02a203841cb8a0700ea16f4295802307c60f941a08a0b06aa0d74502882712d1006e00d839b141a01544fa838902a2282456180c701c20e5c50380750b15006e50484c312d227fc011801b067a065450683ef14160384085855f176e30241a785310376036c4fd41959586008c00d833f092e0cf41de83e300aa27d407080c702a20e345ef80710aba27dc4fd80dd0951006e00d8bb70a62130c4b4819513f627fc50481bb9506209c42a8a04832b130c4b4801b176e14c42af8c09068e03844ff80db83a2214400281b680370d1c02a89f501b6280c0ca80910132054450689ff098625a400d89fb03a2042c0dd8a08821701544fa80c707c6042a0ddc0e1004609cc1a2849703762a342bd401b842e006a0cac05513ea031c61540db80aa27d4063814f1855006e00d8273016201544fa802102a2052450689f70882037425481c081af0e6c1cb8a0d086e281a02aca0f13fe015405780db01b2) (q (ReplayFast.packedGroup 6 0x16d607d825e8b5b262413389e08b5310ac5f3459181ea0f7a2c3c4db07bd09266d982488b0703d42c0c3df0aff136c12d457d839e265a2bdc4f30a1515e60eb89b0801317c42fd85a70b0a1664004457187662e722b6c4dd0592234a226c04f1961085610a844c89231204248456586fa18222afc51512ad15762e386028aab12d45a8455380f236322a8c551148a02fc51c4551816e02e45a9454d810200022a5c38f072a0e4c5c742f783e2287a052c0a50ba60bda220c4e308811516039806f00ea28ca2a1c42507c1064e328819314260e0455643a7871e0e9a299c42108fd05860d1896302c112462fb85b90c0212441a981cd093901c6038861e8a5f0f9413f42c582be0b144a3445388a61144488452995663332293c5c3174d14960f387b70a2306840d1880889c314543b344cf925e0002073c25b04662fa463d80e7099e0982073c26116a629e452280331546190412084e10316195468a8bd1165202ac5b3826701ce2b2c09c80c918d63082073c0e71976096a270ca4514f2039c32082411686138409c8acb1b0e037412d44e183e602dc53c80331546032464944cf9b7a039e28884cf14f22754016826117d204dc1208aa3019213840738acb0a9e15542b185310a4a2ca460f8b528a4b2fec4488b67192e2d0a270ca79048204dc12d84d509b619040a08a4509c22d4a288cc2f04c1138606480b70066039c2a785530aae14ec04181f31686195445e8b29196e2d9a267c25b17d208cc63d44cb87e62e820ffc07303fe30ca261c3211b62374a254c1a31ba212a2260cde51b0112e62408a3a89530a6c6a0440f8da61b6c20786d6894f0c242e1449b8172117a23bc04f0c6511d605a8c8a88bf0df422f446b87620f6222fc38b0c3511763ac869701ca1b8a22dc4d90499115628c877a841b115438f4209841a082458844558d620a6c36e42d7910a0b5a226c4d509b6234a099c1330895110627284e111550af627382bc8247052c0914439816a22ca201c02b11c9037e09f80de87fb0ec447543fb847211aa0f3c241104106b60f381ac87f30c243d243cd88ba18821e5c04b17c909fe0a488d684f3008c0128279022a04640558339038d09e613c827f19590efe0f988da8777134c6b843a382a614442a5437189a2136406d436f842e07121b4ce1f172d078e0f18d9f1ba50cde0d9849c84d313bc134405d82b6017218bc42707b50b4e2408498858f03941e742bd890a12f424d41e7857a10340f342bd8e56101c39642bb879638143a84273847e32b2136c1c5042e0b2a126c285050e085c0ca4221855a096426a850a843f12046e9421383b626ba01bc037064616d404241e5834a17cc2c884cb091d078e2018bca82c3120427684ce825708a40954133825e04cc0b08444837706f40dd8316837b27941be89e2837707640e98ad48327194455241898312064c3ef407f80fe07cc31f41b98dd60a5438a4035805600d401b899a836f32b419e41b5802e008407d41af814232620c9c7d303120c6c3eb419183ee07cc57141898fa21f4a0c3c6950eaa039436f418181860232086c0cb0aa1042e19083cc81ab03541dd410584d214a44904103897216a415e40e181a204c206fc0d11b35036e656834081af12ac218409583ba33bc463407b93862d4c1a58b4e80c3008400a81a880bf222442c405d977611d202ac4d309b60a12017c0ab0381006e4f889f30a222782006c06f03fe07cc11040098452069416081df1af604e412640078aa603a2002c81308720b6c16f8700800700fc654400193fe00041028a0e8003042c2618969001200044fd8003000a09b450081db13fd0016261896917f6037c4fc40038006002400089fb000a09d40038a51001a27d40a88a0d029227dc261896901c211042544005800e000c030852b0afa00344fa814913ee002400089fb13fe02cc05084c312d2006c139802f13fa00145fd89f8805f34640b78cf4800b061410f4003801200044fd8005001a27d400380b3098625a40288c11000600bc2c589f904c60152002c07300e227f44fb819119e50006004800d13ea017400289f9030600042958c1d036e09945008301098625a4139800513f2060c00380b30142002402e80010a5630740db82630afa27fc10f89fd037200344fa805f19ea06d40a489f6800b017400380b313fe01ec17e852f0003017400380b3098625a402d80610002001203dc05d0012017c00280610a563074003800d13ea29440a88a0d029227dc02e80a3013a130c4b4801b088201ec04a8369140902560278309004e06045d681b907f2125c632407b800e00344fa8a5102a228342618969069601ea030c007001a27d45288151141a02cc2618969104e018403dca05069e35f4505400593fe017400689f5000e02cc05184c312d201442de8c33182211542958c39000a0f8c03081b9068e125c1a1405f801a27d400380b3098625a40398071012a27f44fb8b77020d0176261852680170c24643400993fe002426189690016075c0e8805f13f206244fd400b800e02cc2618969001a27d4501814f0016351c4fd400b8012130c4b4800b005e27e402ac189000e02840df400b801a27d4501814f098625a40288007016630440048a03001a27d400380a100e6000400589fd00aa27e40c5805f00ba14ac60e807b17f227ea03dc267036d) (ReplayFast.packedGroup 6 0x7544ba447592ae1ad2237c58104b2136c26a88590ad60c0a103cb251652080c4d4420180f615442a2820713222d14498805104020d2c31685c9029a2b220ffc20703fe09940c986c10d1a1cfc2d0870483ff11bc028858d12da16944b38475069630c454a8b1302a207fa2d0c1df02422a222c0c5e501f616041ec83b505e916062bf80fb0b020f4c213876d094612ca2c4c46f054616842d18c1d0b12301462d8b3e8b4b2a5c55f8b15163a28b40a4800c8b1b267c59c4223840e169403d893113220d2c3098b40840f25540de892d040e208405f82230b1a0e92410c96f138d169615181d30b4a265c4b6466b904212ca2e9c5d30cd5255e37d82990f151d965fb830288b31d943b784590f1d15fe2bf88591762255a2bfc8550afe013c196457f935612cc07d843119c615fc07b825518e62084181899d01be05645e182fa935712ac42a83408fbb1f7428b87e092eb25c44ba47ed8fda1ada48ac465122915fe2bf83dc933f26cc1a58b3492f3279c4bc838113d9151e3068547016a29123bbc777135e0d345984777869e0d244d5405b8b4616942c4853100b512865668c91155103ee6c184a102621ddc1178bb119ae378c56380d103d603ec0578d5a8eef1284098885903de267c11081ad135a15e40d6869b03021dda4dfcbbb067926b625281c2933f128442c842f055a12ac2d583028af315e469d899f03a22bc22bccb1f0af22b62490c8850d6d07366a281cd06962bfa2dac8f7067912860208921094209442da82f5867a0bd45dd44a1924226b40d68303111a12cc0c0832909aa12846f78bab0bc21aa470486a6935b0ab44d64921885e0ab425583031242223411785aa936f04a437e49ad8a16135444649a392d22394476c201051123964768b5e8e8f1d1c4d8476d809631fa3a3cb3306962cda2bbc34b1651074e0e9857705461694298847514620d2c51a4207840e083c4e045ab91ee0d0a2aac555039e074447245558b562cf42aa8b568b57074c2d545e18bc217162e281cf03a6272a2e2c9b103b62c7a144c0bb03a20a22197c7570efe1db4707874685c3171419741b7894606da00dc9bf136226244f0801b05c1267605080ab02f1265e2988474896b28c452384b51495208611684fb05060bac11684fb104126562518cad175e06da4c2c1db03b2074c5684975933a268c25a899492e307640e98adb159e12d456b44a197f6128443080d3104d16ae2d5896f939a12d44db496d945a0d2c5154969805a00ac0004967961e261458d4963937e27cc25a89ea925b24b44d6483b809a013c130405b907611bc23a805b006229224abc7a7060525564f789e9096a26f241dc9ed139620ec4f94063854e174c0314951985201043a0858692632dfc5b984b5168524be614804104c124861568859045a13dc17482eb17ea2082243c4d9090e122448ac7d704b5244e18f8db1150923de0578c0a91d7096412d804b02fd179e18f8e0d1b2d15d624084c281830f646bc8c75018113a61d984e90616112a21dc5750bce10ea474c485097a2482472c9d313b612d44dc44e9876613a46b348dd8346373246dc247098e140a46bcd9d0e2d22fe0e88b4c889b105407a844d0b0521463d284ad10a122060ef84bd1c310ce620c8338835f06bc63148518c7a0ed46538d788abf0c4c1ec43a7817e0e9a1dfc0b5077d0b0e2af8954842b0b0c10a410589de041205bc0511821003605b800c904f08b445f475b9102205c08c4101904e0dd4056810110a11cee18f831d0e750c96192863c8827104c3ad45f58a2a101a270c3b1057e0ff407785f4864f103427040a78ba608bc32080ef0ca1029605380a4864b0c9c19287d7076e24c2304c42502e61822469c32700960f8232bcbb1045e195a2dac025004600640d485b482bf0b140af810104b523266c9869c87470a6437f4395872a0e8a446c25904b601844464131846204c245cc321058d11ae4138cdc827b038c09e4339867211aa459c0fd0001229628c891082e302ac17381708fe7146c3f9489d81a603ea444cab31969221628a86b890ef14746c84855804a00640d4405580aa0652428cd670732209a427c8390501209e1d9813301a2112a410c809050d1ede0f387b690270ecc26e403f807e0f7a176c2ed05de02c2407c25b0fa622fa404c22d04de045c067825a8fdb103435547d781ee1f5a235c3fd08d51f9647483da88d70cb423544078ece101c3ad440b8ece102c3bd47df854e21d23ebc0ef004d1f4e06782868fa30fec2f14297852e37da3d3c15917fa05e23d2c41908d5182607a860907b513062608dfc833306640f74751995a2ed2396c29b0da5002624180088c3f01dc200861e80130024247468b8a361cba32bc0e1178519562f885fd1c3119461d885f48237055c08d46338452384a1bfc37f0c5b18b41be837b148118b65b48381148506f60de8d4906f60e044ba437f948a2dcc1bf8b6a828b203c0a2461f81ea170430ec3e10c2f0f6c0278a868c1303d4304428b88ce0a2a304c4db1c15180e301868a826306d412f40e1826203840308cd68c070394369460186421ca22f4c0d9180d1736067811688cf119c08b41bd837a25ca2e5c2291a71092e113824a8b0f161c12f45c781ea161c66445c181ea332426d83da807326044c7897113a2274c01c89d88b73298c4bf81cd14b1))))) (q (q (q (ReplayFast.packedGroup 6 0x31140bf8ab3014e03ec68b8c7704ca050402d82a2813b018c006816904320bf412080f50286104421985e10652029c07d8d171566099437d858912c5025e35281930e69024e04984b5122606ec40c4093906e208c2ba881c80f71ad448987e280730c7418f891c806b22844578913116100360068859003613f4031822d006a222c14340358036216427e822d00be23ac014c3b118fd0036049806302ea00d431b819b060605b448d82190ba6006c326847905fa21542f287a5111a136c26a822f04aa0b1423288bd05f623dc6f787c900522acc19f81fd092e003404b80a7051202740d68170801b00340c98c40806b024c031830302da246c10c85d30036193417e8bb104b2057c3e4817f0f4a37bc01a847d0176057405886b6801b100463c81bf0072039c03d800c837f26dc19781ff0a960e4455882650b19064e2aa89671322076c49640ed81da0ffa049c0630036024c27a8bef0956064c116882711d60ef4126419380c6024c00d899d17de2234031830302b208bc17d417f90761332088c6ed03661d12053c7770e8d02762f08d170e8e0624250409380c60c0c0ac801b02f2027404984330762029c42c822d09fa2a9c5d6848710aa122a073c207164d01ee4b4824100f609940e9407b91da01ea006c0510326039c088820307162a645088a8b153a2aac0a6800c822306fc36040e7955a0d2c55240398072039a053c06306061e9c031801b012610cc3208bb10096029c259409380c60c0c0ac8179013a267400d809310b2218402f822d09fa088c0bf811104f60ec448283150795088e27e8c47050d024e031830302b2267404982fa843331f440b81148163025c3bb81cf03a227541a489d08127018c0494097812e02c41a6834f16b102c64e483491389025e47289ca81272ec4117830302b222342f28ce30cad018e04980630652006c04b8419055a18a2031c09300c60ab400d80b102e610ca058c3b10b21018e00d809317c20ab40b9841100c60bf4259830102de05a4252833b0162059c10c8def0c8602ea100c49f147d072628d86b6835b06b41a489bb138a07cc4b940938036024c12881c9055a12cc27c849f147e13741fa847e8393024c156899d044610cc20880930446095c15682a706522fe418082fd00c2060463d82011bde1d1c0e481d111c9088e00d8257083508860d98694840326c44bc85ad0dd907263a389a312f216b43dc41bf942a2a6c0f98a9e835b27244bb81f3137904ce4da8a2f14f904864bd81c912f9024e09981310126048466b8063055a006c0d684b2824304cc098809300c60ab400d84b3024206b6180817502da07bc19d80b1094a0862090c301111204820b8c2710d95057628a84128267024c00d82ad067212ca076c0ad182d024e156809304be136c07684331bde0f7c18c813302ba0e7428d874882bb1dec28a8778826710041a885b70be620ac53882c281db024c12f823104660ab4153813308220ca418080ed0af231ec0c489e717162e145548b33017a3552099c2a70036024c12f84d50466136c66e8c7b10d2056c622409380c60ab400d8253026610cc07b8a19012504ce1538c7d06020ab409984110262207c076857903122e145548b3304ce1eec28d87bc826703dc50c801b04a6018c15680938ca212ca00dc01b012604660b7806a81f72abc6828988812f04cc194401b8036024c08c809701f60ab42f284148233006c0498119026703d430b85c082330ca400dc01b0126025c156858301f705cc2164097812605cc218401b8126006c0b981670606025c2558cf10b55025e00d809302e60c0c0b380fb012e2fa408c40978036024c0b9830301f6059c0788097023321542da401b81f6024c17e82a7055a095c12883e1096606b424b806110aa05cc08c81671bde190c5d5849f094a128c19e874709ba0e6c47b83c10892006c0a089a281f7024c17e85c7044206b46f780bb8966125c25285790e8e062457f89e7171a2d6c66f820f01762ef2049c0fb12a2024a076c99d037d024e04980fb01da095c09984010c3904ce07685e501260ab46f780fb012603b412b8cd9055a0944153828d07be04cc1d4815d0f0211643c5878f0dfa1c443b7869709060c3455d415d8882140c31185f3040214543c186cd0cda1d2a099cbc302e215c2090c0df1add03b60768093055a37ba076c093055a088c07687ed0632285c19386cb0f021a5c3a481a1010225ac1a7838681db088c18c80fb01260a9c50c82ad051a05741eb83d119ae2eac09980ed0e921adc365878108b21e2c34b87110ede0684090843c81db110428186230be603b45f9867311b10576111890101f6024c031815d044628643f28309004d088e11180fb01260bd4156823109661224251883c85eb088c01282f48447024c15680fb1432161c07b8253132a12ca100c5030c4617cc076c5150fee1ff407687e082bb136c1da87d704bd024e497809281330574140409798e619aa049c58110b2098407d85d304b2024c07b823106122452049c46f01f615fc2c0825909b60f6421388590eb609845d88cb308fa359c01acbb110b237bc12c826117fe32cc0b68303046207bc23c82fd048223dc17d837703fa00d404983af04021ad2049c4750a8a07fc11140358132024c04b8a4d0a960e4401a8b0d172a2d2c5c98b6303e2117a2a2c9711042) (ReplayFast.packedGroup 6 0x44c19480e703b1044e28881a10396068c40386e11002200c15e84c90bfd02ee146805d17de12c46ea81a705fa097c13182890652062424a85f10b4e02ec54782a50d3a1a8434d82c10d6902ee5f38d5f1336375427b83ed03322b8c17e826306062bb413d861315a901765f38d5f09620a3425581691baa069c27b842d02260cc41518303070e0ba40e0827500ba005c5f6881307a602ea089c4b10956030635786ab0d661a9418a86a680bb13dc01081c107f5015627b80550501016e0d38be71abe2eec25584b100b60e1c1b48025067d016e146899d177612ac5f384b100b610b402e808f18c6005c0e0811280bb2f9c258805b0d3637544ce81ed1abe069c02e832903122bb40c88a2280bb03f41228001099e07dc536405b89620a342558dd5133a07b45dd8be71abe069c27b8bef046e0bac02e817918c602cc19882a300b60ddc0b7838701820da448083c903b22c345848b0513420784573416f834e1f7410c81bd063212542f885f90bfa16ec0b78266837b0f240de8b091602080c58241db94b2076c4bd40c18aba145c288405b8182016a144c55d0a2e1eda089c2eb02260a020eccaed03b6266a0eac1d503b225fa11bc4f7046e070414482e4846f008411b832c870f0e1c1c843958d4e0c843544391930a15f44c9438783aa072c0ec89a68433086434d81a30d750916341824510f10da64ce81c086731e2c0048696813319bc27e8098854b0a946118c2086632e845e984668183017406042e585ca37d2197c42717cd0cb65d08284864f069404b432589ae136c3e84315863a0da425c430f865a0f72004c1a500110c361f388e6852f0c3470e425f8c8e140412f85ef045a1864146830f04be18642f7831510b2017c0d4818f1ad233bc445819b051a30bc006822d084a241426983d9063212542f885c50bfa145414b87e0862b216402f81a9031e222c146800d10c208b43b482f9084a0c3e0b9888c85f320e443e828105d20bac6d54219834a38520fdcdcb019e178a094c0251b41038630c817301c104060d3809481c3186407085150e95038611e8515043204a417c85150ba6088c006842511a635a442a819b1af205d44288319092a17c42fd85fd0b0a0404070830f0d9a02040fd878d03be1c4a187c7a30f3a1e4425d8798852f1ec43f787fd09761f1a080c10108c60a5a094c22305f22154198851502521394006819b0d9a0c3c49c879b1a5e02042fd85f70b0a189c0fd850303ba077c20388c311120382187c4ad0642088c6b98dbd0d9a1ae43c48699010206cc51542f9834e088a12fc51504bd0bd60d081fa8447088c11e42b3844e1232138c31d0255088e111809510b217ba12bc7430ea60c6c39840e78e76039a111c223012909461ed87e511760f62123c29111b9074e0b181d284230e6426041e784220e520e9c80910fd03060aa8d66812b14543a5851511b2095c06088330a3602540b388c70c66257204ac25711b2094428a81e7018220cc28d87f30f3e02040e985fb0b0a16646bd8c430129074e28d81e719da19b44ac84ad0d1503060b9825110b2236428a81d304ae079c36681e50c4603042fd8599048e093c26380e30a0610041ed82b31af219746dc827085670afc17340c19a5e12542478319098a1e94281840119c6030417a42578a2a094442c86e483a7181c0b986e50e96079c12b82b30b2a17dc24a81d306421f9a159c94d049d074e339830d064212b40e94257904a1e4419080e51a9d094630c888504ae0acc28a825111b21b34256833908820b9c281862303ca21942f981e50cda2172159c17304a2057c28a84ff056603f43c1851105f10c36190831d120d094644285150f06094437f42fb840a172217cc94d14b50bd628a8945081a2462173c767081a1ce216cc3ab10990b36057859e8547135c22d410188d63374671830b0201016e1d9805b1025026611a82e319de2f3c04c428982ae0a02138c6b90dca124c38942678f861f143e08b970f7d09964648299053e1b3a02dc94700b50986006823c84bf14fc3934257847a221446c800d0a2a1bfc28a84ad04a31e243668171890205c2118c80d15e5088e28a821987461ae2103c1510799074e49b893503a61f9a0ffc5190ffd074e6988824838f12f428941bf8d620a8438f41bb8ede0dac3a441ad8caa34ba070c22f05a2254c070417f8c1200320b8c4ef0366212c698416f8d361ad435384bb0d5905b62ce85f31a79057e256800c81ab070c6b988f8804f009c06a80cf07fd026604c82cc82bb02ac0f58952828b32fc6738163059904d6165895305f103ee05781c681eb33341e440e78e56180439840bb926602c60a2808b013e04d204ec0af11f5025e240849919d6123a049c8e1061e0b6416d888280f70edc192406388121bd202dc5d1088d00e628b8788806b0b9c6b7401b8a2a102a006cd830036003427e8861045a017c42c806318e61db41fb8286801b00340b98063060600340b388f700b612ac01a803904c100d60318303001a05bc00d816711ee2f8c2558d2902d20bec10b8a210432050c01a82590073215419f403581c60ca420082551566025c01a85170f1a064c3f389130fed00d63b98039006a01ec4c181a10125016e031800d02d208640b783030036174c17e824111ee0bec6f78a21042e027412d84db09aa113420884330bc2)) (q (ReplayFast.packedGroup 6 0x4d4592408396520804596838d036e076c05980c3145203144d48b1903da11ec595820f042a2a4c04188d504422af2041c02b00a201bc2b38569186214f404d84030436020a110cb19018a26a40ed820d0c1d085606c84ca841f08045968b2908f62cac0db814d02a2054c55e8a93164609dc67d4201841e2c9405180a11632027c6318a29018a26a4594820106fa221c593420f8146028458c809f18c628a406289a9036e135426d81db16520e041078abd193e262c09c81f714ca1db4569420f813e02840518c6314522ca41c08b19018a26a40ed898b041b06dc26c84d509b602840f9856d162106de0ff81b701422c6406289a903b6262c0fb81f315a6331c588420183b608044c541b7836e2ca41be8381164e221c59241b79652028c59681ed08f62cac1ad8203036e0d0a101c35b07e20fac3a8420183ee07cc5698b11009e35a20dfc1db037d07ee1028b2e83db07fc06289a91632076c59484390a6a173c1d38b2e83b72ca40ed8b2b069e07820edc0a303b607b45928c6d0612330424b820107e62a4c58c81fb03ff030c51441fb96522cbc1028b2d00a60e3c05980a300de18bc0f385eb164612fc10a8375132107b6594834b03c303144d441db96520d1c0518d7d07de2c9419e834b003201944d441d98c72310a0eac229034a34bc0ef898d0be20a342d389030605074e00486fc838f00341568658837f30c421c41bd88862ea20dac017194106b621a846c835305cc25b4199927a002437541938326216c00688a51199040e16f8102832724240c981a30fa9064e0c98199118206a42e5890a833306a4488890b0902243425e87d50346123c0d685f103ba17b4474889519de06620c9c1930fa906a648885150956243a0ccc5191199064e004829111290646004828e831f1bfc0b7c5170de904d626e8bad01ba215a089c4eb00c9042e1c383ae82030024080410793a6276421b898e81ef0e2c1bd861081e319045e281aa81df147c3e740ab801a0ad425580aa8163224409a8217143902ae058800d056a14240068099046608bc12980aa81d7088434340b1801a05dc1a140ab99ee0d0c1a080f108fe02b400c80b11bd9026628380da80f70d0c1a080a311c500fe11c8bd4805f24a4365401d89a60c92009c067197200fa004c01300121922009c01d00260024146802f00f61934478402f90b2003405d8098803b0024017801d095601ea017c01310c2003442c801d045a0a3405d8106803b004c017828d00260074655822d17d203ac05584f7001205cc161401d80260074017c009051a00bc03dc1bf0f0100be11684f7005e2fa407780ab19550076009822d051a2234146801310b200743b2800d185e16a402f800900f6062c46c87f50326258200ec013001a08b4004828d111a0074161405b89a20a8a00ec42917cd004e2f7805b00121e0400e81a700122f9c19781730d2603f46af80130d6103c667b888f06820c4c222405d8d961d2407e845d011a153434b405b8012083200ec0090705004e0ea81da8013016c004801d00260a340d48caa8013016c146800901ee01745f480f101d632ac116885518e6372c27d83f70795017607b800900ba016c116828d111a08b427040f7801213ec02d828d0226016c116828d111a002402d822d051a2fa4655810701ee31ca004c05b051a05bc0c7887519562fa407880e309fa002412f878b0eb231fc1d4810b0e91063e146805b045a223402e816f07fa0ec4146805b09fa31fc655416f8012016c12f828d02de063c43a8be901c61e2c3a488df134a0c320c7c16f00ba0644004825f00b608b41468cab111a012c6268c731ad2063c3c58193896635e442888870325064602d822d051a096a0c7c1ff0f9905be02e805b0012097c146816f02e60a3402d822d111905be11688590eca218442781d3050e137c1dd800d05c60b54071819b189a017c43a842500f635e431e82f90316113c18c88d1092a17c42fc86310ade05bc0c987a111962fac4a7416f8ffe1fe40e387fa820f13ec0fd40bb895a1d9204cc22d09fa0a1c42c805f0352063c1fb859280b7016c12f80090dc5016e02e8009053a097c14681730d96026402d405d8012097c25b405b86721c42004c4f7051a016c326850b084e0024255802e8013041c02d828d09ee142c2138009032210ac0cc831f0956100432680bb0ce617c40da805d00ee05bc0de81cb8a321b420dec29b0e421c64380848109ce0b620dac31f0ce617e42ec81a1058e179c36c4009851a13dc02d850b084e10ac3268dd5001205cc200832901fa069c10c80e714ba125430185f90bce176436c873d11721a42004c1730d861b5c383868f00121d5a083c28d09ee016c326850b084e12ac215840104c61aa435286b3063e120469e85f10bf217742f685bb0d560eac276835118b20d4c1f4849d05a602f40a8810683331cb438a41918dae0a6c38b4107841e041a0c4c1a30bcd05be35c82b10dc905a66cb84910bad00be1168113005e097403080ab8bc62fdc5fa82850156045a089c22d19562fa407880eb18e6178a02dc05b0226115438e41138a3e016c6d340bb8d7a0a6c35d405d8d120a6c342402f836a00bc2ea87d30bc500be1428283005e173202dc4f7051a016c1168859001a018444586590bc5016e258828d0956016c0d38be70802357c02e8bef0176) (q (ReplayFast.packedGroup 6 0x29944d4802d066a2ca2009c34d001f0f1c3954007965202e40018a650066004c5958043164a0d241e38667006e14ec00780068087004c5958b290172000c532803300ae0c240618b2706fa0e2c042809b0a820d1c1a785cf13520e94021854908f6170c59640c38612004c5958b290006299401980c3165a11ec1c6895f13522efc02183591aad030e036830900ae019c65c89a880cf10e45df81bd00cd004e59480130186000c532803306ba0fbc1f98b2d152601f406485590a72303c33380e9164a0f0c02186248187004c59480b900062994019835d17562c9c1be838b010a14dc2a085b10b9e0e941b1847906ba2eac5938b29164a0db421a846d165a114439e40139652000c53280331352327c59280c300260df4593807980f20342033cabd086a019a068c3551755030e59489a9193e2c9405c834700da35f4593882d165a341c1be853b0a82156c2e783a508f201f406b829280fb000c53283e307e61ed4549407986c20f8c0018a6500da245c1f98b2d152605443108bb70a6210e41b189a880db0d1c02b806d00f20342036c34700ae2cb4061806d00f9030e1a3830b072e2eac5df843501862ca2066c2bf0651030e1f1800314ca015c1c680c31526081c1cf80b31452050451e40c3868e000c1f980cd19a6010c19540b380de000c53280570192054461381fd0aa501f64d48079068e2efc6b3832880f30d1c48b81271655019e0018a650272032c295852d0ac614e4092800314ca04e402b814d02962cb459183991442019a038c37d06560124514402b86120d5c19e839b165a02b41498b2913522cac1a7819307ca00ac549403586b62eaa018c92b18c203da015c4a3093e119a001c031164a00ac02b8b2900e231344d48003006900c6026805701662ca406f8a2900620134001837d164e01f41ab8900800701e4595834f087214d42e780b5000611e41d0838f165d00c601880c281a301b44d4403186120d5c0678a9301a22af40a480c700f22cac0188109176e14c461489a90872049e1a78b2880f30d6c03c8b25009a0f5c312407996520d6c02b8c2d135201e41c6838b165a245c59340df80ae00ac6f340798056000c23c807112563184308402b8056050c514406796220efc58c402b989a26a40158067164a013409b8003027e05ac0b98abd00f22a4c41c87c916520334009837d032d033659489a9069e0fcc5954079819a05244d480b500a201bc59480df0aae01e4084838b07c62c9c1ab8baa81bf2ca44d480b50a6e14ac6838439164e0d1c1a7830b1656107c5d540798292155c2b185bd1842340c0fe82dd04c60ae41788b2280cf04dc02b8135193e2ca2009c439016a3272001c003164a0d5c009400380ae037c03c8b2d00062cac59480671526004c2978bb70a6224ac1af89a880cf015c0ab8c2d00cd01e6626805702b62ca4033c9a900ce05e2038c057070200d66f38a2880072ca4009800306c22c92001c003189a26a2001c00300ae014405e892b0a56155c2b1806718f203f40bd8179165a051c0ab815502b20e345498abd006a2c8c13f80cd184201c416e870b08a2049a033c137028601e2009c00300ae004c5928067103626a421683e3165224ac295855707e62a4c13f80df957a04fc6514079993e28a2033cb2b000610446948b2b00060aea009c04d0c4a000e59480031656054c03380130e5d00c61f183e5067a0e6c596401380620c241ea8b2902ca26a40018b2b02a6004c549806700ae11ec596839b02b6170c19e8bb907c601e455e827f176e14c421c8a29028605e203cc04d00f204fc0688d631ac900c60b289a91652000c595815300262a4c03383c3164a338c495852b0aae00c40c683e301bd00c649585350b9e14c42ef841701ee0f8c018416582a6015c40d406780ae0d241a78b2513520134033401382a6000c5958b2900ae05941a4834f164a26a41ea801282cb000c5958b2902a605940d5cb2d08f61cba0b2ccaf19c6059206fc27f01be2af20a9c00316562ca40a98357164a338c1af89a9125614d42e7818d01ee065e5df8b26831b11ec2368b2c82a70d5c331400386b6000a09acc2d1351000e5948135000500c65d58b2680072ca41eb8b2500060f0c02b872f103626a4018892b0a5614b42ab85b30646003c1838b271756245c39c83e307e62cb422b81091525000e02b834b000626a209ac3d7164a0e04061412f92560dec1838d370a5903763b1875c818b11b41e48b2c81872ffc51440b386ca26a204fc01d1765026e05c895b0109021e5d08a92806f0e0401b408386ce01ac02bc201165a06dc051809f0142318c5148b190106299404d856700ae07cc1068b11157a05340cb81e90272032c62b4057813614ec04f80a10146318c51480c51352015c59480870aca2c945758b268137027c05080a318c628a406281bf1351020e02b8201165a06dc06f8abd029a020c04d818d04aa06aa04dc09f0142028c6318a2900de03144d4802b16322ca41008b2d071a076c08581fb0a8d020e58c809f0142028c6318a29018a26a40ed8b29009601340858ad3164a100c0fb8c55010d015e10081b709b610d422381ff163206dc041813701ba027c09782c9162201cc1628b2304120804596815303e607845948201165a0e340db84d909aa136c0ed80b300ae0144015860d0936186c0858b270702) (ReplayFast.packedGroup 6 0x1dc18a86ec80f32f9c37784b11a522f9c19486f101ca12c4059850b09be15ec5f380790f2e05cc0b7407981ca01e43c98731112605cc24081e3112d01e607280790f2a05cc28b88ae80f310141d5848100f20c7c3dc849116da090c30a40bd880a0c7c0b440b38a16038c269857b1a522f9c45588b70962226445a80b3114601e444f40b3862e1bd418a889e803702cc00d40b990b221ba059c5150bea0b9c6bc815b05ce17d40598bf11af102ce2fa88d90802338c274811f0632313c53885f90ade1454205851508023374071851d0e4e04ec0b98698813f16e409081d703a2295a04dc09b039e377a04dc21300050256113859a80fb01f40a08176810b025404287010a321c4a042c03709621c34255870f0e26145c3858077001a00c404281a30e0e33b42f385fb0e121664326824705561b9a042c70d010a025638885150e25021601887130a2e14643858701065e12ac373870f006e120412381a30c7501de39a80771bde1ce425e84ab0e6501de3988483006e37bc35f893f001a00c40cc87ab0e06375448f86ea806f248405e803708020214285828d0d6201dc1ca86a90d4e02dc0188481043e17c42fc85fb0bb2166412483c51b9e1a7c5f3893a810b1ac403b83950d5202dc01884df09e613d427b86b30d561a7c24083ab056501de0608920806f00dc07186b900ee1aac04282bf1015021635c8037016e1a0428b86af0a3205cc3514077924202f405b809b0d6100de49080c30d6200dc1ca86a9079e175c2fb80b70062336c69a403780ee00dc35582bf0d5e146c53386b6806f00dc14680b70062021435b82b709c60254281819b17b9021601b828d0d4e02dc0078084806f027c01b86aa813f01dc15f86af17de072201bc077017200dc1f186b1013e12cc0598a7a806f02dc0198a7b096200da03bc0b700ee00dc061c4ab013f02dc01b86a70d621acc24084c3013e1aa203bc8850d6e02dc03b80fd018302dc358809f017b12ac3594085816e00c412786390d621254676831d017901de05b80310d621a6c35c80770d42021435a40bd8d6612bc35240b98956248205bc0b7001a24ea05bc4b1124102d60e380308167109c21480c0813f026c71086aa81371ae401884ed0d6a1a6c25e832680fb055403e40918fbe05fa046c0090371021e0d881cc809f013c17040858452069462185950b1e18142d386350a1e1d7a041c31d03463534123407d828206ba019c4290066109425b40338a361094286403180621b5c37286d51b161b7404186df00fa1b6401980799b2e367c25c40318dca1b5404286d30dca00c436d86dd0106362436f86e309ce120425c85f100f217b4197849d0d9e06cc34e40858962376a041cd8909561b8a03ec0350dba362437184b10da612e42f885ed09ce1204210869d0a321b445f383370d9d01e60e586e480eb1bec1b586f280e306ec3c5406d8e9222a434b4047917e273a022c045008e335a033c5250fee20d40cf887a801f0864007405784fa0652021c5170dfd00f622e88b2806f002413280ff0dc500d628b86da806712c436940318a2e1b92016c15911e9001e24284bd000d00ae258800c80270d5c149400f8d8e1b740cf86b0800f077c11581028007003c00183571649000e0098b2b001e0d1c0018a65006a26a40168007164e0f1c0978b2880270d6c007c035135200ac592857700262cb4018802b164a00d44d4800f00fa2edc298806c801f00c40158b25000629945958cd5001d004e018802b164a00d44d4800314ca0fbc1fa8b2b07ba004a018cb29000e2c9c0158b25006a26a41a5892b006214ac29684790b6200cc1b68453165900ae01a803d07c600ac184803d07c60cf414980370086085404f811a80870e6c596803513522ca405e8b2f0712125c0018a65005a01440038b2700ea2a4c0a88043163208140f380b70b162c8c085826311ee30fc02780f0808700d44d480bd165e001c593807516222644105862f0bd612fa01ec00314ca00d44d48007164e2cbc5948043007a35f41f98b2d152603240a88d01040a2c6201ec03d165200d44d48b2b069e06ac594803513522cac1a780430612001c593800307ea1ca41ed8070808700f45948309006a26a419e819307360d3c595842d000e3334062403d88f200d44d48b29017a001c5938b2f0726000c532802d007a0e6c596895f1656010c39e8ba50ac201f2021c03513522ca40038b27165e0e4c0018a65005a11e44af8b2b007a0e6c18480710832333406e403d8612000c066833c806b010c1af800314ca2c940038b2716520dec0418b2b078e0d2447f808300060f82019c5bf035a0db2003c007165200cc01a40378006299406380c9010d00ce0198b25007a14ac4958037135100f6003855707de01f4596403780ae34b40034033800e00f403c8a28800f001c5148c19006e00cc59640378732000c5328037157a032c0038a291656015c0338b25011a022c60c8137003226a4633810d06f2153c0488435191901b64958b2880cf001c514803d80ae1f6201bc09b000e28a40a08007145200f40194007800e00cc59689a9165600dc5628abc806f0c4405a800314ca04e4086806700da2c92003c3971656000c5328b29000e04dc09c8abd006e2a4c042809b958a2cb2042c0b9071a0f94059404380ae32e201bc85308fe2e8a019cb2b0006)))) (q (q (ReplayFast.packedGroup 6 0x2437a4043807a01141488009008501160c8829100121bd4000829100120a34326842708561bc437786eb03121bda01ec29103a500be28b8770804f109c00040258c7e01fc0fa8ae8802f068c0ec8c3a800f12dc00380731062009c03886cb00da009422e80fd00ba00f405080a3011e0ddc00b8a7314be07ac0f88a6e804b001c4188027004a01b4038874900e61e2c3c0802f09060e1451288fd008900961b98025004600641da8ab6804f001c0188781004e1e04003803110621a5c3a4878b1b6a1d641d9852904221184231844b197a0132039c007034d011618c831d0a861cda013c1a30d6d001e3c78573000e057c3c34007804e011442c86fd0f1e021436580070f1501163c08027010a1e3c0cd8ced0be217f436588810f1500ce006822d054e13f405d880e804f1e0405b86cb034200cc3ac8749064208bc3c785190e4a00340d4804500da223415386fd095a1e1c01381b3143611dc51540338f0202dc36581a10f1e1d243c58483096e01cc34b806d0a321c94006803310a20c6468683850bf201c42b7813d19b901ce3c780910ae50116022808e80df0c040bd406380c61474031807500c601bc03985150cfd01be031806f00f2066c03780630a2a216404380810ce1021e03a80628103068c03185150cc101e607080758a2a19ea039cd2f06663312037c0630a2a19da031c07300ea018c32d8665095619d4325806f1c2e34c203ac5190c9d018e0318073000210ac006865280e719e432f867d198a182c2c2866900df01bc03982f480c7191428b864e807308bc058402d8012140c46d84c50c750056621870a801700b41814001895612c46c184b100020ab40d38001002a0f8c01c800b057600dc04c826b0af1002e01c8037002a00041568be70016020404383d907c20ea407180f308e202f425584b1001e01d403c8062810f12ac00a83e30025020600082ad034d002e00583e100020ab46f2801507c600e45dd8081095e0d12005c039002a0f8c5dd800a809b19743f288ef07b500e623f8039096200040b9801507c60ab412883b5191d00e60b984ab00020ab407e84b1006e00541f1828d17ce35745d5834300720a4c1a080a300320224043803100ee029c0d987f10099021e0c3803100ee1d1437c8755044e0c6c2028d34810300541f189be80c7018c03b407989e2089c04085950b1e17dc29180790efa34bc3c24079844e0584242877e80eb00045f38137006e0c040a1813f15f615e45788a27157222440918ae4802b00dc2558014804f2e6c135826c802b12c403a8087004e038c27a8001055a2f9c00a809f0d0600c404585951b7e1fc200acbe718f62f9c00a8079197e008406c8de280f331ec010802300f207a200ac001055a0a345f380a9197e030c0428c7b01c6005434180c1006100561de8023002a0c3a061c2d10bd20b3a054c0e309ea0004156828d013e1a0c01880c1010a030c11280a917ad030e56380008183124c054c595011717dc045409f8762335425383fe8117061c6988692804f2f9c01381c3038a009403cc0af067d009e04384f500ea00041568be700f201ac01340799bca03f419f85c3076203b2013c075010e009c670807900020ab41468be7006203ac04f819b049e165c2b78dc9009b04cc088402789ea00041568be718da0c2405480ad0736009c6ba811507fe0ec423b809e804f06d4026802680f3021c27a807500020ab40458309018201e407c40c18e8225f45358a69012b0d3c03b408b811601ae0358065014613aa045c0a700ed021e00082ad051a2f9c0c9876100621bc427781b301160254043807b0526029a043c2d50de22e6c13587670596021a045c00100ea1a44156803101c603943a6834105262f6a043c2df010901d600082ad17ce01d4255808710da229c49184b10326020c4a1408780ea12c45f3800102e60464239841d0956022c156833f034e02bc0e28579081e02143be878503aa1b2203ac4b1092e00041568be7010e1074194808b1b06170c19f8ce1075a02bc0d381c500ee029c0d98aef00ea1bb2045c4f500020ab45f38cad08e608fa043c001018200640328be7092e00940e1801f03260ab41a1829302e6028c43180a70576022c0d381b3010e25e444d40c1892e0d0205ec001055a00c203cc0cf0a4e034a000c4b1001a00c4060850b09a634a4258800100f20f6415d40b39bca0d0203cc001017a00dc0d184b10182090403c850b09a605cc1ec80c301fa069c52d8a5d12f60d340cc4001817a00dc0d180c10482000403c850b09a615ec5f380b302e60f6407e81a714c102ce059818e817b00dc5f386f7017a0002062c1b30522000a060cd29096215ec149403986820d0c01280fa800300042bd87750af600e2040c2910495000628584d3000205cc060824109620942000c0c1048205cc07e80790af6060400086950e8a020436440c3896205d403540c1805600c203cc0c100f2142c26a80e304b615ec25880310e8a1acc39980830ef902f62bd8be70179030628584d501c6096c01880790af62f9c01b80bd83660a44001836f060502ce0d982910346000c6b98af880f302cc28584d501c6096c26f857b1a522f9c25880791086211c3d9883f108a030405e88408183142c26a825b09a60c5c01a40798962038c28584d30af634a45f38079062e1bd437c86f10dee) (ReplayFast.packedGroup 6 0x404e408f8002235a046c00105ad001600080048117000404940819bba001a03fc64d000d01ee694800680e710ac00340718846001a036c505000d01ae27b800680c713cc003405780020bca027c0010e3d012e000871c80930004391403d80021c9a01ac0010e4100ce00086e8805b0004157402b8a12001a014c50b000d009e2138006804b013400384b1000e009c012802913aa34a403d4029800e009c0128b7b01062dac6948292804f001c2bd8025804e2dac012808a804f009400f804f01310096050800701122eac2138cf901ea2df200dc343067e02246d1400f811201b2005c02d000d000600380010a12002a006c06b1302004c53b807714f1002e005806f065200ac045804d001a003c57a400d8056069a005c0070002002c214808901420a4a005c00700020034284801b004e002a006c007001a00a425580010a12006c2148027011201340d68bab06860d040568023119e0242006c007000210a404484ab001a02cc00dc007000210a46c1804d0a1212ac00d8089175633dc1a0803507f2001c0448429175604fc04780808037001c00083d10852003401385090956059c038804d1b06069c0f783030092015c012809f02161ebc00d87a8803f001c016801f006600ac28b803d01dd007e019803d0056007c3e5801f128100ae01580068067001c01984b10083003401082f28067001c019806f1b0600dc0208003007212ac6b94041806e360c0238033800e00ac003802d000a012c003401f800e12c40208033003e008400240418066001c00f804105e6012e25880208083010400fc00719e210ac00f4041809600dc003803d095635cc001804709620102025c0070962001c255801f001a2ec4002800d1b06007c5d882f301aa01cc01b4039807a273c57981d71699008600384ab0072001c010822f0a12096442a81670c9a0d0201cc007045e008428482590c82012c2828c7f09ae0f4c44e4021845e003400f8145000e08bc01c80630a0e32b42558815077a01fc046802107ea14cc0b3408d800e00e42838063011208bc65684ab102a01fc1de83f50a660cfc0b380af026207ac0464039845e09642f2800d003e00e40268003014a00dc2f080a703a2274402e809a814f270c0418b4e814b30a40208cd6814312ac003406f8962001a01ac06f006901e60b6807881030f4c09f80810069027e0d3804d0133003c57b4049809218aa048c081011f00bc03b8106811b08bc0464021845e2f0c010815d119d0086010823b178a062c4a988ce811b254c46782d081133884003408181122dca00ac081002900ce019800c8117039c12b40338066001a044cb7d086e2b2a043c5190f1101de1a5807680b3016403b4083869a01da00ac44900290206096801480ff0ee400a4045817e011202bc05706dd01e601e82688023014c0084045871e011203ac03d0209011e01e804680af085c02b4073807a08c2038c4b11201006e1ce8076800f006c003406f87660052033c23509b9017e44881c306de20ba00dc01b11b100a666c801480371454014823d01c2006c31185f300be098442c819b19da12b44b2405f847a04040704029847a038400d86230be634bc0cd8859005100d62228014806710ac000402f96de2da421b8ac8802f0a5c03b40158066019c00b800d0ee200d400a8067002e1cfc03b802f115a252404187e8802f1cfc02f800100ce003400a80770842109c37980310e9e00dc3ae8d7f0bb616646df86c4802b01bc02f80670066007c03b801710e2217c18e84b90bf2176400a8867179a02d4435401580ce01dc00f801710e201bc02f803310be12e42fd859905563754004832f17de005418a886a802f005c02f80331baa021200bc76b00ce002403b80170fb60c743d6812a802f01bc004801680df017c0198dd500ce007c00480770956252c43988c50fd6249c0d1827080db0d04009855e80cf12c402f4063803e02aa030c31f00ed017e02f8006806700cc3b8405f8a2a1dc202ec34900ed009631f802505ee28e200ac55d002a1b6a026c03d006d00ce28c871a805b12c400f40298a2a019a00dc23d0036186427e81730446040402f80290065006e00488d90a2a006c28184df09c620a401680b910de08b4153888b00c2178a016c1a5005900460318010808b018c17d404380c6148200fc04306260064011801f045a32b421d84f70965010e02e822d0086028c036404380ba010c022800d014a0aa46b5822d00de0bbc176804d068210bc24f8bb3107a2f0c2b8861f10ee1e02037c05d001a0114166822d00db080c19e405d808601141378d6b045a01740368d2507fd01b602e83f500860114006847f00de059c0be405d808600341548c8f08fe23ca022cd6b045a011419e8341015a129424f828a808b010c1548045009b0cec2594045867e08b45d983f7094a2492021cd6b045a010c2598d6b045a12ac678834107e60fac12640439766127c25283fb087e372c0b183f7022d00f60218045001a12c401e8299000d011601e8299000e00f414a84ab0e421c7c0b886bc807b00f40e982a100121ba4004803d03a6038437b403d8962010c01e800d011900f6036804d08f200f40228030807b01b402e8009007a1454424406d868e017400680091a15010e2f7804300610136026805d80121bfa026c517009900f614f803c809b)) (q (ReplayFast.packedGroup 5 0x3400b807880070004010800b000a006c00080071b06370c03089dd00062e1404a800e800302840048001010d003e0078082802f003c00b401d801e022a00dc00f0651006600788a2802b003c49a400d801e230a004c0a1006a000600087830a32013c000c001002a00c401b86cd007a08740068d31095216bc2fd80850b0a08d40fc81dd05960b540044015806200dc0d1801109ce025a009c48100e9003e03780a10006003a008c4bd0a320122006c04d03c9002602682fe800f002c0204001805a0002001c02b0003000c03f801300e602841a1834106e2001c13c8000800f0034001807f002601cc050806b0686008c06d4001801a01ac001800700ce01fc056800108ce0a02001c0a10005001e0068013003a0fb41dd40038022004c00a807107c6003401283f307d60fbc02d8081004e00a4003800d0012098c00f801b067e0064182806513a2261c4ec89810076014c0a880c9021e15640218183030a000c69389b8805300340048999000e044a013c01f0252001c19f4025802a004c038808906510046009801500e200dc02c802500ee007c009803100e20f8c006800907e60fac1f7805b0102001c612801b067e2a845b78a77060a04a40a880c915ea06740084023846a001e00680af0002001a00ac06f00fa11a4006806b038200541438007046a00041a14015801a070400e806b007e045c0568342801b01bc009800d01420fcc1a08343004602b408e400d8142003401380150052145c01e4029801a009c28f80158052012c01b86f5009a00543ba4029806e1bd400f80310f1203141b78d7300be001401c401583660b6c00a8002804f004c034801900de34b4051833e802b0dbc6b98038801b02840268013004e007c00a800d129a00c428c808e801b007c0098027002a03f40068a7500fe01cc0488342801b007c0098027002a03f403f8073005201340064029929a201416d808f0061005600980731b060054009802700e60ca200ac029006e004c03f8073004a2eac23e8015008e004c039807f009a2eac0128479005e27444c389c313a6276c029814f06f60112017c01308fa0094039847900a201dc5508b4f005e2dc40a7805506fe0112023c013009a01cc0238091139e01dc5b240478026007c03f8073067a0d0c09484a5021500a601b801300e6007c026805700fe01b41398341094a000c0028046802701340378d83005201ec00980248053018c01440138026023402e809513a102365b6807713ad020e00580210082020c0028b828107002c0108057011a2e1c04189de811b022c030808c80030004166407d8002204202ac00100f9001e02a80068123) (q (ReplayFast.packedGroup 1 0x2c0508005006e013c01a8085007a001c01940058002008400580048007028400140078022004a001c087000600dc00080210016007428c80150032) (ReplayFast.packedGroup 0 0x1bc00180010042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19219 : (runProg 6 (evenMask 217) (s19219,get4 s19219 0) p19219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h94 h99 h104 h116 h118 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u118 (R u116 Z2905 116) 118) 120)
  have u88 := (R u120 (R u118 (R u116 Z2917 116) 118) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have good : Claims4 f s19219 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5196 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1135 7),Z6891,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2242,Z3789⟩,⟨⟨Z267,(R Z5417 u127 127),Z267,Z267⟩,⟨Z1388,Z7148,Z1388,Z1388⟩,(R u57 Z2509 57),(R (R (R Z4733 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z492 u76 76),(R Z5655 u102 102),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u80 Z1638 80),Z7543,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u64 Z3090 64),(R (R Z4813 u12 12) u76 76)⟩,⟨⟨Z811,Z6738,Z811,Z811⟩,⟨Z1937,(R Z7767 u119 119),Z1937,Z1937⟩,Z3522,(R (R (R Z4892 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5270 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1205 u56 56),Z6950,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2274,Z3858⟩,⟨⟨(R u71 Z321 71),Z5466,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1412,Z7249,Z1412,Z1412⟩,(R u116 Z2643 116),(R (R (R Z4754 u12 12) u76 76) u84 84)⟩,⟨⟨Z609,(R Z5718 u102 102),Z609,Z609⟩,⟨Z1729,(R (R Z7587 u88 88) u119 119),Z1729,Z1729⟩,Z3319,(R (R Z4833 u12 12) u76 76)⟩,⟨⟨Z877,Z6803,Z877,Z877⟩,Z2052,Z3581,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5317,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1288,Z6993,Z1288,Z1288⟩,Z2334,(R (R Z4016 u12 12) u76 76)⟩,⟨⟨(R u71 Z361 71),Z5523,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7328,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2849 u56 56),(R (R (R (R Z4773 u12 12) u76 76) u86 86) u102 102)⟩,⟨⟨(R u80 Z680 80),(R Z5801 u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z7644,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,Z3380,(R (R (R Z4852 u12 12) u76 76) u102 102)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6828 u119 119),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2131,Z3670,(R (R Z5104 u84 84) u102 102)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5366 u102 102),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1340 u94 94) u122 122),Z7091,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,Z2428,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨Z436,(R Z5616 u127 127),Z436,Z436⟩,⟨Z1578,Z7503,Z1578,Z1578⟩,(R u57 Z3019 57),(R (R (R Z4795 u12 12) u76 76) u117 117)⟩,⟨⟨(R u71 Z746 71),(R (R Z5858 u114 114) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 Z1858 116),(R (R Z7729 u88 88) u119 119),(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z3430,(R (R Z4871 u12 12) u76 76)⟩,⟨⟨Z1044,Z6852,Z1044,Z1044⟩,(R (R Z2188 u110 110) u122 122),Z3733,(R (R (R Z5147 u84 84) u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5207 u86 86) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1143 7),(R Z6896 u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2247,Z3806⟩,⟨⟨(R Z294 u86 86),Z5433,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1392,Z7176,Z1392,Z1392⟩,(R u121 Z2548 121),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R Z515 u12 12),(R Z5674 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z7558 u104 104),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u116 Z3117 116),(R (R Z4817 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),Z6760,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,Z7804,Z1977,Z1977⟩,Z3547,(R (R (R Z4897 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨Z35,(R (R Z5284 u86 86) u127 127),Z35,Z35⟩,⟨(R u57 Z1242 57),Z6961,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2282,Z3864⟩,⟨⟨(R u71 Z326 71),Z5479,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1424,Z7268,Z1424,Z1424⟩,(R u99 Z2659 99),(R (R (R Z4758 u12 12) u76 76) u84 84)⟩,⟨⟨Z628,(R (R Z5731 u102 102) u127 127),Z628,Z628⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z7592 u104 104),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,Z3339,(R (R (R Z4838 u12 12) u76 76) u102 102)⟩,⟨⟨(R (R (R Z913 u84 84) u86 86) u114 114),Z6808,(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,Z2083,Z3594,(R (R (R Z5062 u84 84) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5325,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z7012,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R (R Z2345 u110 110) u125 125),(R (R (R Z4028 u12 12) u76 76) u114 114)⟩,⟨⟨(R u1 Z389 1),(R (R Z5576 u114 114) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1490,Z7354,Z1490,Z1490⟩,(R u57 Z2945 57),(R (R (R Z4779 u12 12) u76 76) u86 86)⟩,⟨⟨(R u7 Z716 7),(R Z5817 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1829,(R Z7684 u119 119),Z1829,Z1829⟩,Z3386,(R (R (R Z4857 u12 12) u76 76) u102 102)⟩,⟨⟨Z971,(R (R Z6834 u88 88) u104 104),Z971,Z971⟩,(R (R Z2157 u46 46) u58 58),Z3689,(R Z5119 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z5381 u127 127),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1363,(R Z7102 u104 104),Z1363,Z1363⟩,Z2438,(R Z4247 u86 86)⟩,⟨⟨(R Z462 u12 12),(R Z5624 u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1584,(R Z7512 u88 88),Z1584,Z1584⟩,(R u57 Z3030 57),(R (R Z4800 u12 12) u76 76)⟩,⟨⟨(R u80 Z787 80),Z6713,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1871,Z7742,Z1871,Z1871⟩,Z3446,(R (R Z4876 u12 12) u76 76)⟩,⟨⟨(R Z1070 u86 86),(R Z6869 u104 104),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R Z2213 u35 35),Z3754,(R Z5165 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5239 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1149 7),Z6909,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2254,Z3824⟩,⟨⟨(R u7 Z304 7),Z5441,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1396,Z7211,Z1396,Z1396⟩,(R (R Z2584 u52 52) u58 58),(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z535,(R Z5679 u127 127),Z535,Z535⟩,⟨(R u99 (R u65 Z1698 65) 99),Z7568,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z3231,(R (R Z4824 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),Z6770,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),(R (R Z7836 u104 104) u119 119),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3564,(R (R Z4936 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5292 u86 86) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1270 121),Z6974,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2293 u76 76),Z3880⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5490 u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1443 u76 76),(R Z7291 u119 119),(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R u120 (R u116 Z2709 116) 120),(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114)⟩,⟨⟨Z647,(R Z5767 u127 127),Z647,Z647⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z7607 u104 104),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,Z3355,(R (R (R Z4843 u12 12) u76 76) u114 114)⟩,⟨⟨Z917,Z6814,Z917,Z917⟩,(R u121 Z2112 121),Z3620,(R (R (R Z5072 u84 84) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5344,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1316,(R Z7026 u119 119),Z1316,Z1316⟩,Z2402,(R (R (R Z4048 u12 12) u76 76) u127 127)⟩,⟨⟨(R u65 Z418 65),(R Z5599 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7490 u88 88),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u121 Z2955 121),(R (R Z4786 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),(R (R Z5834 u117 117) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z7691 u88 88),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,Z3413,(R (R Z4861 u12 12) u76 76)⟩,⟨⟨Z976,Z6840,Z976,Z976⟩,Z2164,Z3707,(R (R Z5127 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5391 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1374,(R Z7119 u88 88),Z1374,Z1374⟩,(R Z2450 u127 127),(R Z4311 u127 127)⟩,⟨⟨Z483,(R Z5632 u114 114),Z483,Z483⟩,⟨Z1600,(R Z7518 u88 88),Z1600,Z1600⟩,(R u57 Z3034 57),(R (R Z4804 u12 12) u76 76)⟩,⟨⟨(R u80 Z799 80),Z6721,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1897,(R Z7747 u119 119),Z1897,Z1897⟩,Z3498,(R (R (R Z4882 u12 12) u76 76) u127 127)⟩,⟨⟨Z1077,Z6878,Z1077,Z1077⟩,(R u99 Z2223 99),Z3775,(R (R Z5172 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5258 u86 86) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1177 u88 88) u119 119),(R Z6921 u88 88),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,Z2269,Z3839⟩,⟨⟨(R u7 Z315 7),(R Z5453 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1403,Z7230,Z1403,Z1403⟩,(R (R Z2634 u35 35) u52 52),(R (R (R Z4750 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5704 u117 117) u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1712,(R Z7578 u88 88),Z1712,Z1712⟩,(R u64 (R u62 Z3268 62) 64),(R (R Z4829 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),Z6796,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2018 71),Z3570,(R Z4978 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5308 u86 86) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1277 121),(R Z6982 u88 88),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2316 u46 46) u61 61),(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R u7 Z338 7),(R Z5504 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1447,Z7316,Z1447,Z1447⟩,(R (R Z2741 u54 54) u61 61),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127)⟩,⟨⟨Z657,(R (R Z5785 u117 117) u127 127),Z657,Z657⟩,⟨(R u99 Z1805 99),(R Z7624 u104 104),(R u99 Z1805 99),(R u99 Z1805 99)⟩,Z3373,(R (R (R Z4848 u12 12) u76 76) u127 127)⟩,⟨⟨Z940,Z6819,Z940,Z940⟩,(R u121 Z2121 121),Z3656,(R (R Z5091 u84 84) u102 102)⟩⟩,⟨⟨⟨Z157,(R Z5352 u102 102),Z157,Z157⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z7084 u88 88),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2413,(R Z4132 u84 84)⟩,⟨⟨(R u65 Z427 65),Z5608,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1557,Z7497,Z1557,Z1557⟩,(R u121 Z2962 121),(R (R Z4790 u12 12) u76 76)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5846 u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u99 Z1848 99),(R (R Z7707 u88 88) u104 104),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z3424,(R (R Z4866 u12 12) u76 76)⟩,⟨⟨Z984,Z6845,Z984,Z984⟩,(R (R Z2183 u110 110) u122 122),Z3713,(R (R Z5138 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5397 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1381,(R Z7132 u104 104),Z1381,Z1381⟩,Z2454,(R Z4687 u114 114)⟩,⟨⟨(R Z487 u76 76),(R Z5648 u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1604 u127 127),Z7527,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u121 Z3058 121),(R (R Z4808 u12 12) u76 76)⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z6727,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R Z1923 u117 117),(R Z7758 u119 119),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3505,(R (R Z4887 u12 12) u76 76)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z6887,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u99 Z2232 99),Z3782,(R Z5185 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5198 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1137 7),Z6892,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2243,Z3792⟩,⟨⟨Z268,Z5421,Z268,Z268⟩,⟨Z1389,(R Z7158 u104 104),Z1389,Z1389⟩,(R u57 Z2512 57),(R (R (R Z4734 u12 12) u76 76) u86 86)⟩,⟨⟨Z505,(R (R Z5659 u102 102) u117 117),Z505,Z505⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),Z7553,(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,(R (R Z3095 u52 52) u58 58),(R (R Z4814 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),Z6739,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7771 u104 104),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3524,(R (R (R (R Z4893 u12 12) u76 76) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5273 u86 86) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1207 u56 56),Z6951,(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2276,Z3859⟩,⟨⟨(R u71 Z322 71),(R Z5472 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1415 u12 12),(R Z7252 u104 104),(R Z1415 u12 12),(R Z1415 u12 12)⟩,(R u116 (R u99 Z2647 99) 116),(R (R (R Z4755 u12 12) u76 76) u84 84)⟩,⟨⟨Z620,(R Z5720 u102 102),Z620,Z620⟩,⟨Z1734,Z7588,Z1734,Z1734⟩,Z3323,(R (R (R Z4834 u12 12) u76 76) u117 117)⟩,⟨⟨Z879,(R Z6805 u119 119),Z879,Z879⟩,(R Z2053 u56 56),Z3583,(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5318,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1291,Z6995,Z1291,Z1291⟩,Z2336,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5550 u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1484,Z7329,Z1484,Z1484⟩,(R Z2850 u56 56),(R (R (R Z4774 u12 12) u76 76) u86 86)⟩,⟨⟨(R u80 Z689 80),(R Z5802 u114 114),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z7647 u104 104),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,Z3382,(R (R (R (R Z4853 u12 12) u76 76) u102 102) u114 114)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6829 u88 88),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2136,Z3674,(R Z5106 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z5371 u102 102),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1341,(R Z7096 u88 88),Z1341,Z1341⟩,Z2429,(R Z4191 u86 86)⟩,⟨⟨Z440,Z5617,Z440,Z440⟩,⟨Z1580,Z7504,Z1580,Z1580⟩,(R u57 Z3021 57),(R (R Z4797 u12 12) u76 76)⟩,⟨⟨(R u71 Z748 71),(R (R Z5862 u114 114) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1859,(R (R Z7731 u88 88) u119 119),Z1859,Z1859⟩,Z3441,(R (R (R Z4872 u12 12) u76 76) u117 117)⟩,⟨⟨Z1046,Z6857,Z1046,Z1046⟩,Z2189,Z3737,(R Z5150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5209 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1145 7),Z6897,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2248,Z3809⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z5435,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1393,Z7180,Z1393,Z1393⟩,(R (R Z2556 u114 114) u117 117),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R Z517 u12 12),Z5675,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u65 Z1692 65),(R Z7563 u119 119),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z3120 u122 122) u128 128),(R (R Z4819 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),Z6766,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1981 7),(R Z7808 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3550,(R (R (R Z4899 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5285 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1248 57),Z6963,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2285,Z3866⟩,⟨⟨(R u71 Z330 71),(R Z5480 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1427,Z7269,Z1427,Z1427⟩,(R u120 (R u116 Z2697 116) 120),(R (R (R Z4759 u12 12) u76 76) u84 84)⟩,⟨⟨Z631,(R (R Z5748 u102 102) u117 117),Z631,Z631⟩,⟨(R Z1760 u102 102),Z7593,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z3351,(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R (R Z914 u84 84) u114 114),Z6810,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,(R u57 Z2086 57),Z3609,(R (R Z5063 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5326 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1312 u58 58),(R Z7015 u119 119),(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R (R Z2346 u110 110) u125 125),(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R u1 Z392 1),(R Z5582 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7357 u104 104),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u57 Z2946 57),(R (R (R Z4782 u12 12) u76 76) u86 86)⟩,⟨⟨(R u7 Z719 7),(R Z5823 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1831,(R Z7686 u119 119),Z1831,Z1831⟩,Z3388,(R (R (R (R Z4858 u12 12) u76 76) u102 102) u127 127)⟩,⟨⟨Z972,(R Z6835 u88 88),Z972,Z972⟩,(R (R Z2159 u46 46) u58 58),Z3690,(R Z5120 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z5382,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1369,Z7103,Z1369,Z1369⟩,Z2440,(R (R Z4252 u86 86) u127 127)⟩,⟨⟨Z472,(R Z5628 u117 117),Z472,Z472⟩,⟨Z1585,(R Z7513 u88 88),Z1585,Z1585⟩,(R u57 Z3031 57),(R (R Z4801 u12 12) u76 76)⟩,⟨⟨(R u80 Z788 80),Z6717,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1879,(R Z7743 u104 104),Z1879,Z1879⟩,Z3447,(R (R (R Z4877 u12 12) u76 76) u114 114)⟩,⟨⟨(R (R Z1072 u86 86) u117 117),Z6870,(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,(R u99 Z2217 99),Z3756,(R Z5167 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5243 u86 86) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1167 71),Z6911,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2256,Z3830⟩,⟨⟨(R u7 Z306 7),(R Z5443 u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1398,Z7217,Z1398,Z1398⟩,(R (R Z2585 u54 54) u58 58),(R (R (R Z4745 u12 12) u76 76) u114 114)⟩,⟨⟨Z538,(R Z5683 u117 117),Z538,Z538⟩,⟨(R u99 (R u65 Z1700 65) 99),Z7570,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R Z3237 u61 61),(R (R (R Z4825 u12 12) u76 76) u127 127)⟩,⟨⟨(R u65 Z851 65),Z6793,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),(R Z7841 u119 119),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3566,Z4954⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5297 u86 86) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1271 121),Z6976,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2294 u76 76),Z3881⟩,⟨⟨Z334,(R Z5493 u127 127),Z334,Z334⟩,⟨(R (R Z1444 u76 76) u84 84),Z7308,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,(R u116 (R (R Z2716 u84 84) u114 114) 116),(R (R (R Z4763 u12 12) u76 76) u84 84)⟩,⟨⟨Z650,(R Z5773 u127 127),Z650,Z650⟩,⟨(R (R Z1764 u102 102) u114 114),Z7608,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,Z3357,(R (R Z4844 u12 12) u76 76)⟩,⟨⟨Z926,Z6815,Z926,Z926⟩,(R u121 Z2115 121),Z3633,(R Z5073 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5348 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1317,(R (R Z7030 u104 104) u119 119),Z1317,Z1317⟩,Z2404,(R (R Z4123 u84 84) u86 86)⟩,⟨⟨(R u65 Z421 65),(R Z5600 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1499 u125 125),Z7491,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2956 121),(R (R Z4787 u12 12) u76 76)⟩,⟨⟨(R u7 Z725 7),(R Z5837 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1842 u35 35) u52 52),(R (R Z7692 u88 88) u104 104),(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,Z3415,(R (R (R Z4862 u12 12) u76 76) u114 114)⟩,⟨⟨Z978,Z6842,Z978,Z978⟩,Z2166,Z3708,(R Z5128 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5392,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1375,(R Z7122 u88 88),Z1375,Z1375⟩,(R Z2451 u127 127),(R Z4420 u127 127)⟩,⟨⟨Z484,Z5636,Z484,Z484⟩,⟨(R Z1601 u127 127),Z7522,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u121 Z3046 121),(R (R Z4805 u12 12) u76 76)⟩,⟨⟨(R u80 Z800 80),Z6723,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1919 u102 102),(R Z7754 u104 104),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3500,(R (R (R Z4883 u12 12) u76 76) u114 114)⟩,⟨⟨Z1079,(R Z6880 u119 119),Z1079,Z1079⟩,(R u99 Z2224 99),Z3776,(R (R Z5177 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5260 u86 86) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1183,Z6946,Z1183,Z1183⟩,Z2270,Z3840⟩,⟨⟨(R u7 Z317 7),(R Z5455 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1405,(R Z7233 u104 104),Z1405,Z1405⟩,(R Z2635 u52 52),(R (R (R (R Z4751 u12 12) u76 76) u84 84) u86 86)⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z5707 u127 127),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1723,(R Z7582 u88 88),Z1723,Z1723⟩,(R u64 (R u62 Z3276 62) 64),(R (R Z4830 u12 12) u76 76)⟩,⟨⟨Z864,Z6798,Z864,Z864⟩,(R u99 (R u71 Z2021 71) 99),Z3572,(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5312 u86 86) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1279 121),(R Z6983 u88 88),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2318 u46 46) u61 61),(R (R Z3992 u12 12) u76 76)⟩,⟨⟨(R u7 Z340 7),(R Z5508 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1461,Z7320,Z1461,Z1461⟩,(R (R Z2744 u54 54) u61 61),(R (R (R Z4768 u12 12) u76 76) u86 86)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5788 u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u99 Z1808 99),(R Z7629 u119 119),(R u99 Z1808 99),(R u99 Z1808 99)⟩,Z3375,(R (R (R Z4849 u12 12) u76 76) u102 102)⟩,⟨⟨Z942,Z6821,Z942,Z942⟩,(R u121 Z2123 121),Z3658,(R Z5095 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5354,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1337 u94 94) u122 122),Z7085,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2417,(R Z4139 u84 84)⟩,⟨⟨(R u65 Z428 65),Z5609,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1560,(R Z7500 u119 119),Z1560,Z1560⟩,(R u121 Z2963 121),(R (R Z4792 u12 12) u76 76)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5848 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u116 (R u99 Z1852 99) 116),(R Z7708 u88 88),(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,Z3425,(R (R (R Z4867 u12 12) u76 76) u127 127)⟩,⟨⟨Z987,(R Z6847 u119 119),Z987,Z987⟩,(R (R Z2185 u110 110) u122 122),Z3715,(R (R Z5140 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5407 u114 114) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1384,Z7133,Z1384,Z1384⟩,Z2459,(R (R Z4691 u114 114) u127 127)⟩,⟨⟨(R Z488 u76 76),(R (R Z5649 u117 117) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1605 u127 127),Z7535,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u121 Z3059 121),(R (R (R Z4809 u12 12) u76 76) u117 117)⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z6734,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1925,(R Z7759 u104 104),Z1925,Z1925⟩,Z3506,(R (R (R Z4888 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z6888,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u99 Z2233 99),Z3783,(R (R Z5188 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5201 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1139 7),Z6893,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2244,Z3801⟩,⟨⟨Z269,(R Z5425 u114 114),Z269,Z269⟩,⟨Z1390,Z7174,Z1390,Z1390⟩,(R u57 Z2518 57),(R (R Z4735 u12 12) u76 76)⟩,⟨⟨Z512,(R (R Z5662 u102 102) u127 127),Z512,Z512⟩,⟨Z1659,Z7554,Z1659,Z1659⟩,(R u116 Z3105 116),(R (R (R Z4815 u12 12) u76 76) u102 102)⟩,⟨⟨(R u1 Z817 1),Z6748,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7772,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3534,(R (R (R Z4894 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5276 u86 86) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1235,Z6953,Z1235,Z1235⟩,Z2279,Z3861⟩,⟨⟨(R u71 Z324 71),Z5474,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1419 u12 12),Z7266,(R Z1419 u12 12),(R Z1419 u12 12)⟩,(R u116 (R u99 Z2649 99) 116),(R (R (R Z4756 u12 12) u76 76) u84 84)⟩,⟨⟨Z621,(R (R Z5724 u102 102) u127 127),Z621,Z621⟩,⟨Z1740,Z7589,Z1740,Z1740⟩,Z3326,(R (R Z4836 u12 12) u76 76)⟩,⟨⟨Z882,Z6806,Z882,Z882⟩,(R Z2054 u56 56),Z3585,(R (R Z5060 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5321 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1302,(R Z6996 u104 104),Z1302,Z1302⟩,(R (R Z2342 u110 110) u125 125),(R (R Z4023 u12 12) u76 76)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5561,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1485,(R Z7332 u88 88),Z1485,Z1485⟩,(R u57 Z2939 57),(R (R (R Z4776 u12 12) u76 76) u86 86)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5813 u117 117) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z7649,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,Z3384,(R (R (R Z4854 u12 12) u76 76) u102 102)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z6831 u88 88),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2140,Z3675,(R Z5108 u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z5372 u102 102) u127 127),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1349,Z7097,Z1349,Z1349⟩,Z2431,(R Z4203 u86 86)⟩,⟨⟨Z459,(R Z5621 u117 117),Z459,Z459⟩,⟨Z1581,Z7508,Z1581,Z1581⟩,(R u57 Z3022 57),(R (R (R Z4798 u12 12) u76 76) u127 127)⟩,⟨⟨(R u71 Z749 71),(R (R Z5865 u117 117) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u116 Z1860 116),Z7733,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3443,(R (R Z4874 u12 12) u76 76)⟩,⟨⟨Z1049,(R Z6858 u104 104),Z1049,Z1049⟩,Z2196,Z3738,(R (R Z5151 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5215 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1146 7),Z6898,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2250,Z3822⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z5437 u114 114),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1394,Z7203,Z1394,Z1394⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z4740 u12 12) u76 76) u102 102)⟩,⟨⟨(R Z518 u12 12),(R Z5676 u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1694 65),(R Z7565 u119 119),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u64 Z3219 64),(R (R (R Z4820 u12 12) u76 76) u114 114)⟩,⟨⟨(R u65 Z845 65),Z6767,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1986 7),(R Z7814 u119 119),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3551,(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5290 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1265 121),(R Z6966 u104 104),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2290 u76 76),Z3868⟩,⟨⟨(R u71 Z331 71),Z5481,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1433,(R Z7278 u104 104),Z1433,Z1433⟩,(R u120 (R u116 Z2698 116) 120),(R (R (R Z4760 u12 12) u76 76) u84 84)⟩,⟨⟨Z635,(R (R Z5752 u102 102) u127 127),Z635,Z635⟩,⟨(R (R Z1761 u102 102) u114 114),Z7594,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,Z3352,(R (R Z4840 u12 12) u76 76)⟩,⟨⟨(R (R Z915 u86 86) u114 114),Z6812,(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,(R u57 Z2089 57),Z3613,(R (R Z5065 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5341 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z7022 u104 104),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R Z2347 u125 125),(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R u1 Z398 1),Z5589,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7373,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u57 Z2947 57),(R (R (R (R Z4783 u12 12) u76 76) u86 86) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z5828 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1833,(R Z7688 u88 88),Z1833,Z1833⟩,Z3390,(R (R Z4859 u12 12) u76 76)⟩,⟨⟨Z973,(R (R Z6838 u88 88) u119 119),Z973,Z973⟩,(R (R Z2161 u46 46) u58 58),Z3691,(R Z5125 u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5385,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1372,(R Z7107 u88 88),Z1372,Z1372⟩,(R Z2448 u127 127),(R Z4291 u114 114)⟩,⟨⟨Z473,Z5630,Z473,Z473⟩,⟨Z1590,(R Z7514 u88 88),Z1590,Z1590⟩,(R u57 Z3032 57),(R (R (R Z4802 u12 12) u76 76) u102 102)⟩,⟨⟨(R u80 Z794 80),Z6719,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1893,Z7744,Z1893,Z1893⟩,Z3449,(R (R (R Z4879 u12 12) u76 76) u117 117)⟩,⟨⟨(R (R Z1073 u86 86) u117 117),(R Z6874 u104 104),(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,Z2219,Z3757,(R (R Z5168 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5245 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1169 71),(R Z6912 u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2259,Z3833⟩,⟨⟨(R u7 Z308 7),Z5445,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1399,Z7219,Z1399,Z1399⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z5689 u117 117),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z7573 u104 104),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u64 (R u62 Z3265 62) 64),(R (R Z4826 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),Z6794,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1997 7),(R (R Z7847 u104 104) u119 119),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3568,(R Z4960 u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5302 u86 86) u114 114) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1274 121),(R Z6977 u104 104),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2295,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u7 Z335 7),(R (R Z5498 u114 114) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z7309 u88 88),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2735,(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117)⟩,⟨⟨Z651,(R (R Z5778 u114 114) u127 127),Z651,Z651⟩,⟨(R u99 Z1796 99),Z7609,(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z3359,(R (R (R Z4845 u12 12) u76 76) u117 117)⟩,⟨⟨Z935,(R Z6817 u119 119),Z935,Z935⟩,(R u121 Z2117 121),Z3641,(R Z5081 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5350,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1322,(R Z7033 u119 119),Z1322,Z1322⟩,Z2407,(R Z4127 u84 84)⟩,⟨⟨(R u65 Z422 65),(R Z5606 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,Z7493,Z1553,Z1553⟩,(R u121 Z2957 121),(R (R (R Z4788 u12 12) u76 76) u102 102)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5841 u114 114),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u99 Z1846 99),(R Z7693 u88 88),(R u99 Z1846 99),(R u99 Z1846 99)⟩,Z3417,(R (R Z4863 u12 12) u76 76)⟩,⟨⟨Z981,(R Z6843 u104 104),Z981,Z981⟩,Z2171,Z3710,(R Z5129 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5395,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1378,Z7128,Z1378,Z1378⟩,(R Z2452 u127 127),(R Z4447 u114 114)⟩,⟨⟨Z485,(R Z5637 u127 127),Z485,Z485⟩,⟨(R Z1602 u127 127),Z7523,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u121 Z3047 121),(R (R Z4806 u12 12) u76 76)⟩,⟨⟨(R u80 Z804 80),Z6725,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1920 u102 102) u117 117),Z7755,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,Z3501,(R (R Z4884 u12 12) u76 76)⟩,⟨⟨Z1082,Z6884,Z1082,Z1082⟩,(R u99 Z2226 99),Z3778,(R (R Z5181 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5264 u86 86) u102 102) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1193,Z6947,Z1193,Z1193⟩,Z2271,Z3841⟩,⟨⟨(R u71 Z318 71),(R Z5457 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1407,(R Z7240 u88 88),Z1407,Z1407⟩,(R (R Z2637 u35 35) u52 52),(R (R (R Z4752 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z545 u67 67),(R Z5710 u102 102),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1724,(R (R Z7583 u88 88) u104 104),Z1724,Z1724⟩,(R u64 (R u62 Z3277 62) 64),(R (R Z4831 u12 12) u76 76)⟩,⟨⟨Z866,Z6800,Z866,Z866⟩,Z2041,Z3574,(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5314,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1280 121),(R (R Z6987 u88 88) u104 104),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2319 u46 46) u61 61),(R (R Z3996 u12 12) u76 76)⟩,⟨⟨(R u7 Z341 7),Z5511,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7322,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2836,(R (R (R Z4771 u12 12) u76 76) u86 86)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5792 u117 117),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z7633 u88 88),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,Z3376,(R (R (R Z4850 u12 12) u76 76) u102 102)⟩,⟨⟨Z943,(R Z6824 u104 104),Z943,Z943⟩,(R u121 Z2125 121),Z3661,(R Z5100 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5362 u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1338 u122 122),Z7087,(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2423,(R (R Z4167 u84 84) u114 114)⟩,⟨⟨(R u65 Z430 65),(R Z5613 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1564,(R Z7501 u88 88),Z1564,Z1564⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z4793 u12 12) u76 76) u114 114)⟩,⟨⟨(R u71 Z742 71),(R (R Z5849 u117 117) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 Z1853 99),(R Z7719 u88 88),(R u99 Z1853 99),(R u99 Z1853 99)⟩,Z3427,(R (R Z4868 u12 12) u76 76)⟩,⟨⟨Z1023,Z6848,Z1023,Z1023⟩,(R Z2186 u122 122),Z3716,(R (R Z5141 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5413 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1385,Z7146,Z1385,Z1385⟩,(R u80 Z2487 80),(R Z4715 u117 117)⟩,⟨⟨(R Z489 u76 76),(R Z5652 u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1606,Z7540,Z1606,Z1606⟩,(R u121 Z3060 121),(R (R Z4811 u12 12) u76 76)⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z6735,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1928,(R Z7760 u104 104),Z1928,Z1928⟩,Z3517,(R (R (R Z4889 u12 12) u76 76) u114 114)⟩,⟨⟨Z1129,Z6889,Z1129,Z1129⟩,(R u99 Z2235 99),Z3784,(R (R (R Z5189 u84 84) u117 117) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5203 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1141 7),Z6895,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2245,Z3805⟩,⟨⟨Z270,(R Z5432 u102 102),Z270,Z270⟩,⟨Z1391,Z7175,Z1391,Z1391⟩,(R u121 Z2547 121),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R Z514 u12 12),(R Z5671 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1666 1),(R Z7557 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 Z3106 116),(R (R Z4816 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),Z6754,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7787 u104 104),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3545,(R (R Z4896 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5278 u86 86),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u57 Z1239 57),Z6955,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2280,Z3862⟩,⟨⟨(R u71 Z325 71),Z5476,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1421,(R Z7267 u104 104),Z1421,Z1421⟩,(R u99 Z2655 99),(R (R (R (R Z4757 u12 12) u76 76) u84 84) u102 102)⟩,⟨⟨Z625,(R Z5727 u102 102),Z625,Z625⟩,⟨Z1753,Z7591,Z1753,Z1753⟩,Z3328,(R (R (R Z4837 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u114 114),(R Z6807 u88 88),(R (R (R Z912 u84 84) u86 86) u114 114),(R (R (R Z912 u84 84) u86 86) u114 114)⟩,(R Z2055 u56 56),Z3589,(R (R Z5061 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5322,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z7010,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R (R Z2344 u110 110) u125 125),(R (R Z4024 u12 12) u76 76)⟩,⟨⟨Z387,(R Z5571 u127 127),Z387,Z387⟩,⟨Z1487,Z7334,Z1487,Z1487⟩,(R u57 Z2941 57),(R (R (R (R Z4778 u12 12) u76 76) u86 86) u114 114)⟩,⟨⟨Z705,(R Z5816 u127 127),Z705,Z705⟩,⟨Z1818,Z7674,Z1818,Z1818⟩,Z3385,(R (R (R (R Z4855 u12 12) u76 76) u102 102) u117 117)⟩,⟨⟨(R Z969 u67 67),(R Z6833 u88 88),(R Z969 u67 67),(R Z969 u67 67)⟩,Z2151,Z3677,(R (R Z5114 u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z5374,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1358,Z7098,Z1358,Z1358⟩,Z2432,(R (R Z4231 u86 86) u114 114)⟩,⟨⟨(R Z461 u12 12),Z5623,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1582,Z7509,Z1582,Z1582⟩,(R u57 Z3029 57),(R (R Z4799 u12 12) u76 76)⟩,⟨⟨(R u71 Z751 71),(R (R Z5871 u117 117) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 Z1864 116),(R Z7736 u104 104),(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z3445,(R (R (R Z4875 u12 12) u76 76) u127 127)⟩,⟨⟨Z1060,Z6859,Z1060,Z1060⟩,(R Z2210 u35 35),Z3739,(R (R Z5156 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5237 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1148 7),(R Z6900 u119 119),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2253,Z3823⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5439 u117 117),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1395,Z7207,Z1395,Z1395⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z519,Z5678,Z519,Z519⟩,⟨(R u65 Z1695 65),(R Z7567 u88 88),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u64 Z3220 64),(R (R Z4821 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),Z6769,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1987 7),(R Z7834 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3563,(R (R (R Z4903 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5291 u86 86) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1268 121),Z6972,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2292 u76 76),Z3875⟩,⟨⟨(R u71 Z332 71),(R Z5488 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z7283 u104 104),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,(R u116 Z2700 116),(R (R (R Z4761 u12 12) u76 76) u84 84)⟩,⟨⟨Z646,(R Z5760 u127 127),Z646,Z646⟩,⟨(R Z1762 u114 114),(R Z7596 u119 119),(R Z1762 u114 114),(R Z1762 u114 114)⟩,Z3353,(R (R Z4842 u12 12) u76 76)⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u114 114),(R Z6813 u104 104),(R (R (R Z916 u84 84) u86 86) u114 114),(R (R (R Z916 u84 84) u86 86) u114 114)⟩,(R u57 Z2095 57),Z3615,(R (R Z5066 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5342,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z7023,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2401,(R (R (R Z4047 u12 12) u76 76) u127 127)⟩,⟨⟨(R u65 Z415 65),Z5596,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7489,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4784 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z5833 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1836,(R Z7689 u88 88),Z1836,Z1836⟩,Z3412,(R (R Z4860 u12 12) u76 76)⟩,⟨⟨Z975,Z6839,Z975,Z975⟩,(R (R Z2162 u46 46) u58 58),Z3696,(R (R Z5126 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5389 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1373,Z7112,Z1373,Z1373⟩,Z2449,(R Z4299 u117 117)⟩,⟨⟨Z476,(R Z5631 u127 127),Z476,Z476⟩,⟨Z1591,(R Z7516 u88 88),Z1591,Z1591⟩,(R u57 Z3033 57),(R (R Z4803 u12 12) u76 76)⟩,⟨⟨(R u80 Z798 80),(R Z6720 u88 88),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1894,Z7745,Z1894,Z1894⟩,Z3456,(R (R Z4881 u12 12) u76 76)⟩,⟨⟨(R (R Z1074 u86 86) u117 117),(R (R Z6877 u104 104) u119 119),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,(R u99 Z2220 99),Z3763,(R (R Z5171 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5247 u86 86) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1172 71),Z6918,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2264 u12 12),Z3837⟩,⟨⟨(R u7 Z313 7),Z5447,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1401,(R Z7222 u104 104),Z1401,Z1401⟩,Z2613,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5692 u127 127),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u65 Z1703 65),Z7574,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u64 (R u62 Z3267 62) 64),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z6795 u88 88),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u99 (R u71 Z2016 71) 99),Z3569,Z4961⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5303 u86 86) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1276 121),Z6978,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2310,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z337 7),(R Z5502 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1446 u76 76) u84 84),Z7314,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,(R (R Z2740 u54 54) u61 61),(R (R (R Z4766 u12 12) u76 76) u84 84)⟩,⟨⟨Z652,(R Z5782 u127 127),Z652,Z652⟩,⟨(R u99 Z1799 99),(R Z7623 u104 104),(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z3372,(R (R Z4847 u12 12) u76 76)⟩,⟨⟨Z938,(R Z6818 u88 88),Z938,Z938⟩,(R u121 Z2119 121),Z3653,(R (R Z5087 u84 84) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5351 u127 127),Z141,Z141⟩,⟨Z1328,Z7082,Z1328,Z1328⟩,Z2411,(R Z4131 u84 84)⟩,⟨⟨(R u65 Z424 65),(R (R Z5607 u102 102) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1554,Z7495,Z1554,Z1554⟩,(R u121 Z2961 121),(R (R Z4789 u12 12) u76 76)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5842 u114 114) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u116 (R u99 Z1847 99) 116),(R (R Z7696 u88 88) u119 119),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,Z3422,(R (R (R Z4864 u12 12) u76 76) u117 117)⟩,⟨⟨Z982,Z6844,Z982,Z982⟩,Z2177,Z3712,(R (R Z5132 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5396 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1379,Z7129,Z1379,Z1379⟩,(R Z2453 u127 127),(R Z4467 u127 127)⟩,⟨⟨Z486,(R (R Z5642 u114 114) u127 127),Z486,Z486⟩,⟨(R Z1603 u127 127),(R Z7526 u104 104),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u121 Z3048 121),(R (R (R Z4807 u12 12) u76 76) u114 114)⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z6726 u104 104),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R (R Z1921 u102 102) u117 117),Z7756,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,Z3503,(R (R (R Z4885 u12 12) u76 76) u117 117)⟩,⟨⟨Z1088,Z6885,Z1088,Z1088⟩,(R u99 Z2230 99),Z3780,(R (R (R Z5182 u84 84) u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5266 u86 86) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1203,Z6949,Z1203,Z1203⟩,Z2273,Z3854⟩,⟨⟨(R u71 Z320 71),(R (R Z5463 u102 102) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1409,(R (R Z7243 u88 88) u104 104),Z1409,Z1409⟩,(R u116 (R u99 Z2642 99) 116),(R (R (R Z4753 u12 12) u76 76) u84 84)⟩,⟨⟨Z599,(R (R Z5716 u102 102) u127 127),Z599,Z599⟩,⟨Z1726,(R Z7584 u88 88),Z1726,Z1726⟩,(R u64 (R u62 Z3280 62) 64),(R (R (R Z4832 u12 12) u76 76) u114 114)⟩,⟨⟨Z875,Z6802,Z875,Z875⟩,Z2048,Z3579,(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5315,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1282,(R Z6988 u88 88),Z1282,Z1282⟩,(R (R Z2320 u46 46) u61 61),(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R u7 Z344 7),(R Z5515 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7327 u104 104),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2848 u56 56),(R (R (R Z4772 u12 12) u76 76) u86 86)⟩,⟨⟨(R u80 Z679 80),(R Z5795 u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z7639 u88 88),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,Z3378,(R (R (R Z4851 u12 12) u76 76) u102 102)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6825,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u121 Z2128 121),Z3663,(R Z5103 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z5365 u102 102),Z164,Z164⟩,⟨(R (R Z1339 u94 94) u122 122),Z7089,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2426,(R Z4183 u84 84)⟩,⟨⟨(R u65 Z431 65),Z5615,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1566,Z7502,Z1566,Z1566⟩,Z3018,(R (R Z4794 u12 12) u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z5852 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 (R u99 Z1854 99) 116),(R (R Z7723 u88 88) u104 104),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,Z3428,(R (R Z4869 u12 12) u76 76)⟩,⟨⟨Z1032,(R Z6851 u104 104),Z1032,Z1032⟩,(R (R Z2187 u110 110) u122 122),Z3729,(R (R (R Z5142 u84 84) u102 102) u114 114)⟩⟩,⟨⟨⟨Z247,(R (R Z5414 u117 117) u127 127),Z247,Z247⟩,⟨Z1387,(R Z7147 u104 104),Z1387,Z1387⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R Z490 u76 76),(R Z5653 u102 102),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1627 u16 16) u30 30),Z7542,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,Z3071,(R (R (R Z4812 u12 12) u76 76) u127 127)⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z6737 u88 88),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1931,(R (R Z7762 u104 104) u119 119),Z1931,Z1931⟩,Z3519,(R (R (R (R Z4890 u12 12) u76 76) u114 114) u117 117)⟩,⟨⟨(R u7 Z1132 7),(R Z6890 u88 88),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2238,Z3786,(R (R Z5192 u84 84) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19219 ok19219)
