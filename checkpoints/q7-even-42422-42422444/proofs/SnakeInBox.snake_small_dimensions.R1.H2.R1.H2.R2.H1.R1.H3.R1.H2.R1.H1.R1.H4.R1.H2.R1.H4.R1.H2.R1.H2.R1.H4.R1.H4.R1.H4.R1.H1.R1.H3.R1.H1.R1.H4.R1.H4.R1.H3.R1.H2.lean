import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s26661 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 954873081494143048) (lf 548869) (lf 548869)) (node (lf 6862972516324592599178) (lf 918834385582129206) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886871749) (lf 738665112659066888) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781943) (lf 7969741127546529169444) (lf 16577781943) (lf 16577781943))) (node (node (lf 81000834017446539126980612) (lf 85767678558232) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 9150611983537613340730) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603545) (lf 6272586616372495335436) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227943) (lf 7674674293757002055728) (lf 3227943) (lf 3227943))) (node (node (lf 84022336846697872777953286) (lf 1080990361923141656) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 102816283967642) (lf 9150539933640156676168) (lf 102816283967642) (lf 102816283967642)) (node (lf 129757741613220) (lf 7453223278585886048278) (lf 129757741613220) (lf 129757741613220)) (lf 3457381)) (node (node (lf 2886000675) (lf 864785692495446060) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 1117018059967332438) (lf 1630279) (lf 1630279)) (node (lf 15906726093) (lf 7231871359099246788634) (lf 15906726093) (lf 15906726093)) (lf 1026906486276390940))) (node (node (node (lf 1597579) (lf 1035940073541779532) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 1026920777310224438) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 7969759126551875895304) (lf 5302214727) (lf 5302214727)) (node (lf 2023663) (lf 882795693897973796) (lf 2023663) (lf 2023663))) (node (node (lf 1187975) (lf 1080963973643681816) (lf 1187975) (lf 1187975)) (node (lf 34638441930791) (lf 7822338327135587500096) (lf 34638441930791) (lf 34638441930791)) (node (lf 190221619183642) (lf 6789149493632830849036) (lf 190221619183642) (lf 190221619183642)) (node (lf 3440955) (lf 7969849224932702535736) (lf 3440955) (lf 3440955))) (node (node (lf 48932092911641) (lf 8855274910680699322396) (lf 48932092911641) (lf 48932092911641)) (node (lf 864796144299327662) (lf 8634112164368642523208) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 135805189808295) (lf 6789194535126662774806) (lf 135805189808295) (lf 135805189808295)) (lf 3309935)) (node (node (lf 11611185285) (lf 8633995055385167888428) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874311) (lf 9150621013826612281444) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175194287) (lf 882790196339834906) (lf 16175194287) (lf 16175194287)) (lf 1116987274648551468))) (node (node (node (lf 1351813) (lf 125353654517846) (lf 1351813) (lf 1351813)) (node (lf 3154468903) (lf 8855301948771138011194) (lf 3154468903) (lf 3154468903)) (node (lf 132505178546321) (lf 855758702970912776) (lf 132505178546321) (lf 132505178546321)) (node (lf 3227913) (lf 828753597881057318) (lf 3227913) (lf 3227913))) (node (node (lf 10805715085) (lf 918844280247222296) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 1035933474257289280) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832836817) (lf 7969822179145682452492) (lf 14832836817) (lf 14832836817)) (node (lf 3457353) (lf 972878681561825336) (lf 3457353) (lf 3457353))) (node (node (lf 1286173) (lf 9150485866255372320796) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 1080976068271882316) (lf 13624713411) (lf 13624713411)) (node (lf 7047274569) (lf 855766399552307222) (lf 7047274569) (lf 7047274569)) (lf 3187075)) (node (node (lf 2617548809) (lf 8634112148975479734316) (lf 2617548809) (lf 2617548809)) (node (lf 99135754527527676485861384) (lf 6051207670890045292552) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132507191877809) (lf 7305703374689027883040) (lf 132507191877809) (lf 132507191877809)) (lf 1080963975456096310))) (node (node (node (lf 900799099506311300) (lf 1053967666459263076) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7583703085) (lf 9150503897146556252218) (lf 7583703085) (lf 7583703085)) (node (lf 14564368595) (lf 972852293282758664) (lf 14564368595) (lf 14564368595)) (node (lf 3277079) (lf 7969786166841337839658) (lf 3277079) (lf 3277079))) (node (node (lf 10403111059) (lf 1035944469373550616) (lf 10403111059) (lf 10403111059)) (node (lf 12953526455) (lf 9150639008433912496192) (lf 12953526455) (lf 12953526455)) (node (lf 15772442819) (lf 7010456384819777716246) (lf 15772442819) (lf 15772442819)) (node (lf 3408215) (lf 8781560015069509140550) (lf 3408215) (lf 3408215))) (node (node (lf 4228112411) (lf 7084369473998944649260) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 1080980466318393428) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630363545428901930) (lf 6125039693076896153626) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 125353386082328)) (node (node (lf 7046832137) (lf 864791189785149494) (lf 7046832137) (lf 7046832137)) (node (lf 50032947060803) (lf 7305604282303086018568) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859795) (lf 7674737335355692335136) (lf 1859795) (lf 1859795)) (lf 900825487919087680)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109960491647048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913991695749628042) (lf 954863182332723254) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510062301325) (lf 6789149491433807593480) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121032761) (lf 7010528450110397169700) (lf 8121032761) (lf 8121032761))) (node (node (lf 112711552868493) (lf 864785690750451736) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466515) (lf 8855491099955487916090) (lf 1466515) (lf 1466515)) (node (lf 66526426865737) (lf 7231817308207136849932) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195179) (lf 7453367408067613327408) (lf 3195179) (lf 3195179))) (node (node (lf 84023517546408279781031942) (lf 1117024657037197336) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244527) (lf 1053952271081717832) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029942616103) (lf 6789149499130388987926) (lf 61029942616103) (lf 61029942616103)) (lf 3408231)) (node (node (lf 15235063971) (lf 9150449846254446313516) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 1080992560946430038) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175177901) (lf 6494019610548032061466) (lf 16175177901) (lf 16175177901)) (lf 819749699509993516))) (node (node (node (lf 7158066364012550996100) (lf 1117004866834595916) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 8634103147273783115830) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843418185) (lf 7305703361494888349704) (lf 62127843418185) (lf 62127843418185)) (node (lf 16510730430) (lf 6494019617145101828134) (lf 16510730430) (lf 16510730430))) (node (node (lf 95667176423558) (lf 102260353220632) (lf 95667176423558) (lf 95667176423558)) (node (lf 93694038668630720082395158) (lf 8633995066380284166208) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810645) (lf 6789167508031340363788) (lf 1810645) (lf 1810645)) (node (lf 3244351) (lf 882806689014251576) (lf 3244351) (lf 3244351))) (node (node (lf 10330573028833030774792) (lf 8412580074508629049372) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 11806208975238511067168) (lf 9150639012831959007304) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1108012517094375590) (lf 7969786155846221561878) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391859)) (node (node (lf 1026915284114751620) (lf 8412670155297269645356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259986953) (lf 9150639029324633423974) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080995317913796782) (lf 7969903251635556663322) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 864791193341919286))) (node (node (node (lf 188423) (lf 131950724382806) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 900822185827434554) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 7969876220142187741192) (lf 5839167571) (lf 5839167571)) (node (lf 3244301) (lf 7305793449980110340134) (lf 3244301) (lf 3244301))) (node (node (lf 11879456905) (lf 1026930672914726936) (lf 11879456905) (lf 11879456905)) (node (lf 9076653868811560468630) (lf 1026926274868363328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120960776274080) (lf 8781541968785162420236) (lf 120960776274080) (lf 120960776274080)) (node (lf 3178833) (lf 972881980096708670) (lf 3178833) (lf 3178833))) (node (node (lf 156132597514252) (lf 9150539909450900865052) (lf 156132597514252) (lf 156132597514252)) (node (lf 14161600707) (lf 8634112166567665778764) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738633) (lf 7674737329858134196246) (lf 66527500738633) (lf 66527500738633)) (lf 136348770959367)) (node (node (lf 7046832167) (lf 7084387493895012302902) (lf 7046832167) (lf 7046832167)) (node (lf 119311039013063) (lf 6789077433839769534472) (lf 119311039013063) (lf 119311039013063)) (node (lf 1085498367919390896) (lf 792721502327144480) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 900822189384204346))) (node (node (node (lf 106507) (lf 1053968765702455398) (lf 106507) (lf 106507)) (node (lf 132503030849709) (lf 8855392020763685584954) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832836821) (lf 6051207673089068548108) (lf 14832836821) (lf 14832836821)) (node (lf 3522841) (lf 828755796904312874) (lf 3522841) (lf 3522841))) (node (node (lf 14161240211) (lf 6040502296) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 918844281186779208) (lf 136352328261814) (lf 136352328261814)) (node (lf 1603338648727339076) (lf 693636812966674454) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3342681) (lf 972891875701358672) (lf 3342681) (lf 3342681))) (node (node (lf 87045020344130017658339344) (lf 819749696221659180) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377215173) (lf 8634112170965712289876) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407546245291) (lf 720660609754202138) (lf 131407546245291) (lf 131407546245291)) (lf 131950455947288)) (node (node (lf 1400875) (lf 8855301946572114755638) (lf 1400875) (lf 1400875)) (node (lf 128656552321162) (lf 6125039683181291503624) (lf 128656552321162) (lf 128656552321162)) (node (lf 2023543) (lf 7969903254934091546656) (lf 2023543) (lf 2023543)) (lf 105562176667712)))) (node (node (node (node (lf 1335429) (lf 1053952273296474184) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 8634031089679745056822) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 7674593206973476683784) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905775325369) (lf 7010555471708161441828) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7527046280383705464964) (lf 1080958476085461016) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 7822320312737077985344) (lf 12550824099) (lf 12550824099)) (node (lf 12691760790363645214744) (lf 720652913172807692) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3522861) (lf 891809490222497840) (lf 3522861) (lf 3522861))) (node (node (lf 18143619768329) (lf 8412490002516081475612) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691405495) (lf 1035937872303833160) (lf 106115691405495) (lf 106115691405495)) (node (lf 108203214782563847118798886) (lf 7969741119849947774998) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359083)) (node (node (lf 12013887651) (lf 900814489514475564) (lf 12013887651) (lf 12013887651)) (node (lf 126457260597382) (lf 1053967664244621402) (lf 126457260597382) (lf 126457260597382)) (node (lf 8855504637150434525356) (lf 7305703371390492999706) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 900814492802809900))) (node (node (node (lf 4630618117) (lf 1026937272333533268) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693907620) (lf 8855473083357955145782) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396716465226405969936) (lf 7010591485112017682440) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3195139) (lf 765703203097755686) (lf 3195139) (lf 3195139))) (node (node (lf 3288473613) (lf 918839882200645656) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407757334) (lf 954868680159297600) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832803997) (lf 6789194529629104635916) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 891813888269008952) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 7527172387765978988572) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288670369) (lf 8412670172889455689804) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500755045) (lf 7231952421693516349462) (lf 66527500755045) (lf 66527500755045)) (lf 3539315)) (node (node (lf 127005875298467) (lf 9150539918246993887276) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745221) (lf 5682227753418909384712) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856913457) (lf 972862188887408666) (lf 62129856913457) (lf 62129856913457)) (lf 100064886997046))) (node (node (node (lf 1237127) (lf 126452897726554) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 8633977048683239768122) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 7969885227341442498568) (lf 14295916691) (lf 14295916691)) (node (lf 3211535) (lf 7969885243834116915238) (lf 3211535) (lf 3211535))) (node (node (lf 14027202705) (lf 1117002666804314136) (lf 14027202705) (lf 14027202705)) (node (lf 66524816023607) (lf 8486529200181396406336) (lf 66524816023607) (lf 66524816023607)) (node (lf 7181492323) (lf 972854492306014220) (lf 7181492323) (lf 7181492323)) (node (lf 3342673) (lf 8781541999571487998020) (lf 3342673) (lf 3342673))) (node (node (lf 10805813389) (lf 1116978477548650524) (lf 10805813389) (lf 10805813389)) (node (lf 1613893) (lf 9150666036628746534988) (lf 1613893) (lf 1613893)) (node (lf 8121098345) (lf 909809595080851478) (lf 8121098345) (lf 8121098345)) (lf 105562176487448)) (node (node (lf 3825606693) (lf 837769592020877366) (lf 3825606693) (lf 3825606693)) (node (lf 119311039013001) (lf 7674521149379438624776) (lf 119311039013001) (lf 119311039013001)) (node (lf 974931) (lf 7305739403486046912544) (lf 974931) (lf 974931)) (lf 102263910252602))) (node (node (node (lf 1155211) (lf 1117019160754192486) (lf 1155211) (lf 1155211)) (node (lf 132503030833297) (lf 1053944574500323386) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 6789077436038792790028) (lf 48934106488855) (lf 48934106488855)) (node (lf 3391773) (lf 882798992432857130) (lf 3391773) (lf 3391773))) (node (node (lf 1286277) (lf 131948912230424) (lf 1286277) (lf 1286277)) (node (lf 32439015923739) (lf 8855355999663247949896) (lf 32439015923739) (lf 32439015923739)) (node (lf 130307497681093) (lf 7010483406417541988374) (lf 130307497681093) (lf 130307497681093)) (lf 3473755)) (node (node (lf 10625612834976808763408) (lf 9150404810258172526636) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125907840311429) (lf 9150639019429028773972) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407411765419) (lf 6493992588950267789338) (lf 131407411765419) (lf 131407411765419)) (lf 774704906874748956)) (node (node (lf 90067113590792198824411146) (lf 900819986804178998) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 7969714090555602108424) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798679) (lf 8781587015776552484896) (lf 7986798679) (lf 7986798679)) (lf 1053947875249963072)))) (node (node (node (node (lf 1335431) (lf 1117002668079775816) (lf 1335431) (lf 1335431)) (node (lf 1351106279510409228) (lf 1035927976699150390) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8707854109071898083468) (lf 6494019600652427411464) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905708208312) (lf 828752498369429540) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 385055) (lf 900819985864507416) (lf 385055) (lf 385055)) (node (lf 1466533) (lf 8486403099391829803072) (lf 1466533) (lf 1466533)) (node (lf 136903762026697) (lf 7453223273088327909388) (lf 136903762026697) (lf 136903762026697)) (node (lf 3424567) (lf 8781560002974881234992) (lf 3424567) (lf 3424567))) (node (node (lf 48929945346057) (lf 7379517370382741323804) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575599) (lf 8486529204579442917448) (lf 12953575599) (lf 12953575599)) (node (lf 127008828350631) (lf 6789167513528898502678) (lf 127008828350631) (lf 127008828350631)) (lf 3506539)) (node (node (lf 6778363941) (lf 8855337969871575646252) (lf 6778363941) (lf 6778363941)) (node (lf 48933166964805) (lf 1080992560946430042) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192090855) (lf 7231952423892539605018) (lf 132507192090855) (lf 132507192090855)) (lf 94567328858156))) (node (node (node (lf 13221568645) (lf 1080980468130512980) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 9150666024534118629430) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 7969822176946659196936) (lf 14027432081) (lf 14027432081)) (node (lf 3449251) (lf 792724800862027814) (lf 3449251) (lf 3449251))) (node (node (lf 3288604689) (lf 1035933474257109016) (lf 3288604689) (lf 3288604689)) (node (lf 100617327796375) (lf 8855392024062220468288) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810593) (lf 792710507210866700) (lf 1810593) (lf 1810593)) (node (lf 3260743) (lf 8781560007372927746104) (lf 3260743) (lf 3260743))) (node (node (lf 85772310036618) (lf 8412616103305648078876) (lf 85772310036618) (lf 85772310036618)) (node (lf 106115221553312) (lf 112156226535500) (lf 106115221553312) (lf 106115221553312)) (node (lf 62129454243913) (lf 7969822184643240591382) (lf 62129454243913) (lf 62129454243913)) (lf 3424633)) (node (node (lf 1035927981531652230) (lf 1026915279752085548) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852041) (lf 7453115184498247565320) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584161841) (lf 738678306798600224) (lf 7584161841) (lf 7584161841)) (lf 1053942377423388726))) (node (node (node (lf 4899151881) (lf 136348502523994) (lf 4899151881) (lf 4899151881)) (node (lf 16040452263) (lf 8412634134196832010298) (lf 16040452263) (lf 16040452263)) (node (lf 186922882998354) (lf 7969903241739952013320) (lf 186922882998354) (lf 186922882998354)) (node (lf 3326223) (lf 6789194546121779052586) (lf 3326223) (lf 3326223))) (node (node (lf 1237139) (lf 1117004865827602456) (lf 1237139) (lf 1237139)) (node (lf 4362543129) (lf 8634112159970596012096) (lf 4362543129) (lf 4362543129)) (node (lf 15369789603) (lf 6125012669280108625942) (lf 15369789603) (lf 15369789603)) (node (lf 3473749) (lf 7969930296323065118788) (lf 3473749) (lf 3473749))) (node (node (lf 2214846491) (lf 9150620974244193681436) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 1053958868151484500) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925227) (lf 8781587010278994346006) (lf 1925227) (lf 1925227)) (lf 116557292929048)) (node (node (lf 7046897701) (lf 9150422830154240180278) (lf 7046897701) (lf 7046897701)) (node (lf 972891882211819656) (lf 6051225685288554807304) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1666396739890462770) (lf 828750299346173984) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1080966174479351866))) (node (node (node (lf 1155085) (lf 1117024658043895920) (lf 1155085) (lf 1155085)) (node (lf 1080961229026328720) (lf 1116994970223067194) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104419007622332438) (lf 7969669056758351577100) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178785) (lf 972870984980430890) (lf 3178785) (lf 3178785))) (node (node (lf 1237015) (lf 136347495645208) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 8412670170690432434248) (lf 105015911211163) (lf 105015911211163)) (node (lf 129757741859012) (lf 720658410730946582) (lf 129757741859012) (lf 129757741859012)) (lf 3514795)) (node (node (lf 12953329821) (lf 7379562415175108132908) (lf 12953329821) (lf 12953329821)) (node (lf 8412634141899923931268) (lf 128649974726742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1062978719843958954) (lf 738675008263716890) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 864776899690758172)) (node (node (lf 129204227498147) (lf 8633977046484216512566) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495239061920104516) (lf 6493992579054663139336) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16712130791) (lf 6494001601647080685604) (lf 16712130791) (lf 16712130791)) (lf 1116998270033264704))))) (node (node (node (node (node (lf 155659) (lf 109960223178824) (lf 155659) (lf 155659)) (node (lf 8633859947400709554314) (lf 8633995060882726027318) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510062301381) (lf 8781388844198808289288) (lf 121510062301381) (lf 121510062301381)) (node (lf 2039929) (lf 747687705076613156) (lf 2039929) (lf 2039929))) (node (node (lf 81000834017453136398098442) (lf 1026906483658555416) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1499315) (lf 8634112156672061128762) (lf 1499315) (lf 1499315)) (node (lf 66526426882121) (lf 6493947545257412608012) (lf 66526426882121) (lf 66526426882121)) (node (lf 3408169) (lf 7969822198936891752496) (lf 3408169) (lf 3408169))) (node (node (lf 84023517438318590189256710) (lf 1117019159478976536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855786745484361882) (lf 109957203279944) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892455) (lf 7969732112650693017622) (lf 1892455) (lf 1892455)) (lf 3506533)) (node (node (lf 11208532131) (lf 8412580083304722071596) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 1053968763756265558) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726061) (lf 7305658335394219212826) (lf 15906726061) (lf 15906726061)) (lf 1053928084040663068))) (node (node (node (lf 1335443) (lf 1035940073810214988) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 1053942375477100598) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731147) (lf 765686710423339016) (lf 7449731147) (lf 7449731147)) (node (lf 16577847487) (lf 7674737337554715590692) (lf 16577847487) (lf 16577847487))) (node (node (lf 1433745) (lf 1116992771199516696) (lf 1433745) (lf 1433745)) (node (lf 34638441930775) (lf 918839882871832640) (lf 34638441930775) (lf 34638441930775)) (node (lf 190221619118106) (lf 7010510422517748121612) (lf 190221619118106) (lf 190221619118106)) (node (lf 3473723) (lf 7305793459875714990136) (lf 3473723) (lf 3473723))) (node (node (lf 48932092846089) (lf 9150422815860589019164) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581121) (lf 8855473093253559795784) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846534) (lf 7231916392896497319958) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3342703)) (node (node (lf 15369347237) (lf 9150503889449974857772) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453641) (lf 8855491123045232099428) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943847) (lf 891797395594592282) (lf 16040943847) (lf 16040943847)) (lf 1116987274916986924))) (node (node (node (lf 1613957) (lf 126452897726550) (lf 1613957) (lf 1613957)) (node (lf 4228243499) (lf 9150449853951027707962) (lf 4228243499) (lf 4228243499)) (node (lf 16174948497) (lf 7305793433487435923464) (lf 16174948497) (lf 16174948497)) (node (lf 3326217) (lf 7305766428382346068006) (lf 3326217) (lf 3326217))) (node (node (lf 11879456909) (lf 954873077803057176) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 1053947873035206720) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832836769) (lf 828739304229896204) (lf 14832836769) (lf 14832836769)) (node (lf 3342667) (lf 8781623057767711047736) (lf 3342667) (lf 3342667))) (node (node (lf 18143888236557) (lf 8412634117704157593628) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 1117004865827717196) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642341) (lf 7453367393773962166294) (lf 66528037642341) (lf 66528037642341)) (lf 3219847)) (node (node (lf 7046750245) (lf 9150620983040286703660) (lf 7046750245) (lf 7046750245)) (node (lf 114912455614661) (lf 6124994647185017716744) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507057660081) (lf 7453277327278972731424) (lf 132507057660081) (lf 132507057660081)) (lf 1116992772206690358))) (node (node (node (lf 109960357789828) (lf 1080989264223535204) (lf 109960357789828) (lf 109960357789828)) (node (lf 7583834161) (lf 954865381355978810) (lf 7583834161) (lf 7583834161)) (node (lf 121510330785989) (lf 8781623031379431981064) (lf 121510330785989) (lf 121510330785989)) (node (lf 3326231) (lf 792726999885283370) (lf 3326231) (lf 3326231))) (node (node (lf 12013723795) (lf 1053958868151468056) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 9150666030031676768320) (lf 16711622839) (lf 16711622839)) (node (lf 15772442787) (lf 7453178242589612261398) (lf 15772442787) (lf 15772442787)) (node (lf 3424599) (lf 7969930297422576746566) (lf 3424599) (lf 3424599))) (node (node (lf 4228112407) (lf 7379517379178834346028) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 1117009263874228308) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630361895557480490) (lf 6493974574551758274586) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 126452897726488)) (node (node (lf 7046897673) (lf 8412580088802280210486) (lf 7046897673) (lf 7046897673)) (node (lf 58829979623499) (lf 7969687068957837836296) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859763) (lf 7969885240535582031904) (lf 1859763) (lf 1859763)) (lf 918839886428602432)))) (node (node (node (node (lf 1106053) (lf 1026930675532202056) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 954863182601158710) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 7010510420318724866056) (lf 130306155323533) (lf 130306155323533)) (node (lf 8120901689) (lf 7969759141945038684196) (lf 8120901689) (lf 8120901689))) (node (node (lf 112711552835717) (lf 900814488306286616) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550856883) (lf 9150639005135377612858) (lf 12550856883) (lf 12550856883)) (node (lf 48933972287513) (lf 6493974566855176880140) (lf 48933972287513) (lf 48933972287513)) (node (lf 3375405) (lf 7674728336952530599984) (lf 3375405) (lf 3375405))) (node (node (lf 100065692762246) (lf 7379472334386467536924) (lf 100065692762246) (lf 100065692762246)) (node (lf 35738356244511) (lf 1080973869248593992) (lf 35738356244511) (lf 35738356244511)) (node (lf 57731273252903) (lf 7010510428015306260502) (lf 57731273252903) (lf 57731273252903)) (lf 3457383)) (node (node (lf 11476983971) (lf 7527172396562072010796) (lf 11476983971) (lf 11476983971)) (node (lf 127007083520195) (lf 1117021358502264918) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906676941) (lf 6789167515727921758234) (lf 15906676941) (lf 15906676941)) (lf 837764098019508268))) (node (node (node (lf 872488965) (lf 1117004867103031372) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 8855464076158700388406) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396576851988690042896) (lf 7453277314084833198088) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 991345) (lf 6789167522324991524902) (lf 991345) (lf 991345))) (node (node (lf 1187857) (lf 1080966172666970136) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 8855355995265201438784) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810637) (lf 7453250294686092181516) (lf 1810637) (lf 1810637)) (node (lf 3277119) (lf 8781532985775163473976) (lf 3277119) (lf 3277119))) (node (node (lf 1269787) (lf 8633941003393546321948) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 9150666034429723279432) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720617126) (lf 792716004769005590) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424627)) (node (node (lf 1368103) (lf 8486457131592242069548) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 9150666050922397696102) (lf 48933703852101) (lf 48933703852101)) (node (lf 1974385) (lf 909811794104107034) (lf 1974385) (lf 1974385)) (lf 900819990092513334))) (node (node (node (lf 319495) (lf 136348502523990) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 900822186095870010) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 882780300735184904) (lf 6107603027) (lf 6107603027)) (node (lf 3260685) (lf 7674728331454972461094) (lf 3260685) (lf 3260685))) (node (node (lf 14026940553) (lf 1035937872303685656) (lf 14026940553) (lf 14026940553)) (node (lf 1515577) (lf 1053947873035239488) (lf 1515577) (lf 1515577)) (node (lf 1859683) (lf 8781559983183671934988) (lf 1859683) (lf 1859683)) (node (lf 3211601) (lf 7674737355146901635140) (lf 3211601) (lf 3211601))) (node (node (lf 156132798865420) (lf 1080949679992782876) (lf 156132798865420) (lf 156132798865420)) (node (lf 15235342531) (lf 8855473095452583051340) (lf 15235342531) (lf 15235342531)) (node (lf 8121032805) (lf 7969885235038023893014) (lf 8121032805) (lf 8121032805)) (lf 94567328481304)) (node (node (lf 3825524745) (lf 7379535399074901999670) (lf 3825524745) (lf 3825524745)) (node (lf 119310502125705) (lf 7010438362724686807048) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507124760752) (lf 8781442900588476366880) (lf 132507124760752) (lf 132507124760752)) (lf 918836587893719098))) (node (node (node (lf 221195) (lf 1053968765970890854) (lf 221195) (lf 221195)) (node (lf 132504104607919) (lf 9150539925943575281722) (lf 132504104607919) (lf 132504104607919)) (node (lf 14564368581) (lf 6124994649384040972300) (lf 14564368581) (lf 14564368581)) (node (lf 3195163) (lf 7453340383171314171946) (lf 3195163) (lf 3195163))) (node (node (lf 1286291) (lf 125351037157400) (lf 1286291) (lf 1286291)) (node (lf 1531963) (lf 8412634141893413404744) (lf 1531963) (lf 1531963)) (node (lf 1603338648727339044) (lf 8781343815899115896854) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359067) (lf 8781623070961850581072) (lf 3359067) (lf 3359067))) (node (node (lf 10625473221738958618640) (lf 8412535047308448284716) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 117111478853765) (lf 8855473099850629562452) (lf 117111478853765) (lf 117111478853765)) (node (lf 130307900137643) (lf 8781370839695903424538) (lf 130307900137643) (lf 130307900137643)) (lf 131950724382744)) (node (node (lf 58827831877675) (lf 9150449851752004452406) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053954476615417994) (lf 6493974564656153624584) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8121147495) (lf 8781559994178788212768) (lf 8121147495) (lf 8121147495)) (lf 105562445135936)))) (node (node (node (node (lf 1597573) (lf 1080973870792310856) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 8855392018564662329398) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 7969741112153366380552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712122584) (lf 7453277329477995986980) (lf 16712122584) (lf 16712122584))) (node (node (lf 7527046286980976582794) (lf 1116987273641295896) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550824083) (lf 900825484362317888) (lf 12550824083) (lf 12550824083)) (node (lf 12691900403601361141784) (lf 6125057699778824273932) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3309873) (lf 8781541988576371720240) (lf 3309873) (lf 3309873))) (node (node (lf 31338296188951) (lf 8855211860285916020764) (lf 31338296188951) (lf 31338296188951)) (node (lf 106115691405487) (lf 1053952271081750600) (lf 106115691405487) (lf 106115691405487)) (node (lf 108203214755541699262988326) (lf 747680008495218710) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391851)) (node (node (lf 15235113123) (lf 8412616112101741101100) (lf 15235113123) (lf 15235113123)) (node (lf 126457193447558) (lf 1080989262411497562) (lf 126457193447558) (lf 126457193447558)) (node (lf 1957999) (lf 7453277323980437848090) (lf 1957999) (lf 1957999)) (lf 918828891312324652))) (node (node (node (lf 9463472261) (lf 1035944471588290644) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693907596) (lf 9150620988537844842550) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027432137) (lf 7231952413996934955016) (lf 14027432137) (lf 14027432137)) (node (lf 3227907) (lf 6789194543922755797030) (lf 3227907) (lf 3227907))) (node (node (lf 5435957261) (lf 954868679756480536) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 8412670166292385923136) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832738461) (lf 7010555458514021908492) (lf 14832738461) (lf 14832738461)) (node (lf 3162439) (lf 8781541992974418231352) (lf 3162439) (lf 3162439))) (node (node (lf 85231410240267290920763402) (lf 7822320292945868685340) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115624272048) (lf 8634031101774372962380) (lf 106115624272048) (lf 106115624272048)) (node (lf 57731273498697) (lf 7305739397988488773654) (lf 57731273498697) (lf 57731273498697)) (lf 3252619)) (node (node (lf 819750800901554310) (lf 94564040491052) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166948361) (lf 6124949611188743929864) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211025) (lf 6125057710773940551712) (lf 7584211025) (lf 7584211025)) (lf 1026920779927552054))) (node (node (node (lf 1368199) (lf 126453166162010) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 8855337977568157040698) (lf 12819226795) (lf 12819226795)) (node (lf 116562394103954) (lf 891787499989942280) (lf 116562394103954) (lf 116562394103954)) (node (lf 3244303) (lf 909818391173873702) (lf 3244303) (lf 3244303))) (node (node (lf 7674638256168252833928) (lf 954875276826345496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825655833) (lf 8634103152771341254720) (lf 3825655833) (lf 3825655833)) (node (lf 15504023779) (lf 8781623033578455236620) (lf 15504023779) (lf 15504023779)) (node (lf 3375445) (lf 7674755369545411149892) (lf 3375445) (lf 3375445))) (node (node (lf 14832378013) (lf 8855464061865049227292) (lf 14832378013) (lf 14832378013)) (node (lf 46734412161093) (lf 116554273046612) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584161865) (lf 8781559988681230073878) (lf 7584161865) (lf 7584161865)) (lf 105562444922904)) (node (node (lf 3288637449) (lf 8486340043499488362550) (lf 3288637449) (lf 3288637449)) (node (lf 972891882211819716) (lf 7969669054559328321544) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 974899) (lf 7453313356075991760928) (lf 974899) (lf 974899)) (lf 1026922978950807610))) (node (node (node (lf 1269899) (lf 1080992562758418538) (lf 1269899) (lf 1269899)) (node (lf 132504104607889) (lf 1080966172667199546) (lf 132504104607889) (lf 132504104607889)) (node (lf 12618104419557713788998) (lf 7231799293808627335180) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3440925) (lf 7674755355251759988778) (lf 3440925) (lf 3440925))) (node (node (lf 1745053) (lf 136347495612440) (lf 1745053) (lf 1745053)) (node (lf 1414164371814629418) (lf 9150503904843137646664) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 130307497681061) (lf 7453205264187376533526) (lf 130307497681061) (lf 130307497681061)) (lf 3490139)) (node (node (lf 10625612834976674545680) (lf 7822257251347178405932) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 125908377182341) (lf 9150666041026793046100) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071986469458690250) (lf 7010501423015074758682) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 774704907143184412)) (node (node (lf 96218878664867) (lf 900819987072614454) (lf 96218878664867) (lf 96218878664867)) (node (lf 44535388921869) (lf 720650714149552136) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798647) (lf 972865487422292000) (lf 7986798647) (lf 7986798647)) (lf 1080969472745799744)))) (node (node (node (node (lf 1597575) (lf 954875280248963148) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 1053942375477067830) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 6789167505832317108232) (lf 5436465227) (lf 5436465227)) (node (lf 16711876792) (lf 7305793448880598712356) (lf 16711876792) (lf 16711876792))) (node (node (lf 647215) (lf 954863182198259736) (lf 647215) (lf 647215)) (node (lf 1515685) (lf 8633977051981774651456) (lf 1515685) (lf 1515685)) (node (lf 16711885001) (lf 7969732107153134878732) (lf 16711885001) (lf 16711885001)) (node (lf 3522871) (lf 8781587024572645507120) (lf 3522871) (lf 3522871))) (node (node (lf 48932092846103) (lf 8633895967397272535068) (lf 48932092846103) (lf 48932092846103)) (node (lf 12819325111) (lf 8634103157169387765832) (lf 12819325111) (lf 12819325111)) (node (lf 135805726941383) (lf 7453250300183650320406) (lf 135805726941383) (lf 135805726941383)) (lf 3539307)) (node (node (lf 11611185315) (lf 9150485875051465343020) (lf 11611185315) (lf 11611185315)) (node (lf 57729259987013) (lf 1117021358502264922) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194347) (lf 7453313352777456877594) (lf 16175194347) (lf 16175194347)) (lf 1026915282369413164))) (node (node (node (lf 1155205) (lf 1117009264881107028) (lf 1155205) (lf 1155205)) (node (lf 3288719403) (lf 7379562422871689527354) (lf 3288719403) (lf 3288719403)) (node (lf 132505178579089) (lf 828737105206640648) (lf 132505178579089) (lf 132505178579089)) (node (lf 3514795) (lf 7305739406784581795878) (lf 3514795) (lf 3514795))) (node (node (lf 5436088337) (lf 1053947873035026456) (lf 5436088337) (lf 5436088337)) (node (lf 135802505322663) (lf 9150539929242110165056) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777873) (lf 7231952416195958210572) (lf 1777873) (lf 1777873)) (node (lf 3293511) (lf 7969930289725995352120) (lf 3293511) (lf 3293511))) (node (node (lf 102265051635850) (lf 8486403079600620503068) (lf 102265051635850) (lf 102265051635850)) (node (lf 4765294659) (lf 1080976068271849548) (lf 4765294659) (lf 4765294659)) (node (lf 7584161895) (lf 828744801788035094) (lf 7584161895) (lf 7584161895)) (lf 3449251)) (node (node (lf 8486322024707295297670) (lf 1053936877918961708) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 7674476113383164837896) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454063665) (lf 6494001599448057430048) (lf 62129454063665) (lf 62129454063665)) (lf 1053942375476805643))) (node (node (node (lf 79791760533807327459983364) (lf 136348770959450) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040583343) (lf 8486421110491804434490) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522516036) (lf 909801898499457032) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162391) (lf 7010555475006696325162) (lf 3162391) (lf 3162391))) (node (node (lf 1269907) (lf 116554004594712) (lf 1269907) (lf 1269907)) (node (lf 8120705081) (lf 8855473088855513284672) (lf 8120705081) (lf 8120705081)) (node (lf 15772475619) (lf 6272586621870053474326) (lf 15772475619) (lf 15772475619)) (node (lf 3490133) (lf 936856481612562500) (lf 3490133) (lf 3490133))) (node (node (lf 2214846487) (lf 8855491083462813499420) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853827) (lf 1080980466318360660) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076604459) (lf 972859989864153110) (lf 61030076604459) (lf 61030076604459)) (lf 9060401176)) (node (node (lf 7046733833) (lf 7379562420672666271798) (lf 7046733833) (lf 7046733833)) (node (lf 972891882211803272) (lf 6125012661583527231496) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2023651) (lf 855771897110446112) (lf 2023651) (lf 2023651)) (lf 1116994971229945914))) (node (node (node (lf 42333143932933) (lf 1117024658312331376) (lf 42333143932933) (lf 42333143932933)) (node (lf 1080969475564880016) (lf 8486529196882861523002) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1777753) (lf 675616916899020812) (lf 1777753) (lf 1777753)) (node (lf 3211553) (lf 7010591507102250238000) (lf 3211553) (lf 3211553))) (node (node (lf 17044108140563) (lf 1080989262411497496) (lf 17044108140563) (lf 17044108140563)) (node (lf 104466155454634) (lf 8486457146985404858440) (lf 104466155454634) (lf 104466155454634)) (node (lf 129757741858980) (lf 8781370837496880168982) (lf 129757741858980) (lf 129757741858980)) (lf 3375461)) (node (node (lf 12953329809) (lf 7527136367765052981292) (lf 12953329809) (lf 12953329809)) (node (lf 8412670170696942895236) (lf 131948912263254) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1071985919098699946) (lf 6272640667264605274138) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 900805696709787676)) (node (node (lf 129205167038635) (lf 8855337975369133785142) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495237412451287052) (lf 6789140484234552836104) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130743) (lf 6789149506826970382372) (lf 16712130743) (lf 16712130743)) (lf 918844284206678088))))) (node (node (node (node (node (lf 548875) (lf 109960491614280) (lf 548875) (lf 548875)) (node (lf 8633913991695816810634) (lf 8855355989767643299894) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130306155323589) (lf 6272640657369000624136) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121147497) (lf 6494019616045590200356) (lf 8121147497) (lf 8121147497))) (node (node (lf 95118293082253) (lf 1080949679992307736) (lf 95118293082253) (lf 95118293082253)) (node (lf 1532083) (lf 8855473085556978401338) (lf 1532083) (lf 1532083)) (node (lf 48934106505241) (lf 6789095450437302304780) (lf 48934106505241) (lf 48934106505241)) (node (lf 3457321) (lf 828759095439196208) (lf 3457321) (lf 3457321))) (node (node (lf 84023517546404981246148614) (lf 1080992560946429976) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 1026930672914841672) (lf 1564735) (lf 1564735)) (node (lf 65428391796839) (lf 738672809240461334) (lf 65428391796839) (lf 65428391796839)) (lf 3539301)) (node (node (lf 11476967587) (lf 8633941012189639344172) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 1080990361923141718) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177957) (lf 7453232287984164061210) (lf 16175177957) (lf 16175177957)) (lf 1080949681804935196))) (node (node (node (lf 1597587) (lf 1053954472319729740) (lf 1597587) (lf 1597587)) (node (lf 130303739125901) (lf 1080963973643976758) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 6789194527430081380360) (lf 7449731143) (lf 7449731143)) (node (lf 2023615) (lf 936838889426518052) (lf 2023615) (lf 2023615))) (node (node (lf 1433739) (lf 900822184887795736) (lf 1433739) (lf 1433739)) (node (lf 31339772698647) (lf 918839883140268096) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558295504352788506) (lf 7453232280287582666764) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506491) (lf 7453367412465659838520) (lf 3506491) (lf 3506491))) (node (node (lf 10330573028833030774806) (lf 7379562406379015110684) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 35738356162593) (lf 9150620998433449492552) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846502) (lf 7305703369191469744150) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3482023)) (node (node (lf 125905692565637) (lf 954857684774584364) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745223) (lf 9150639028225121796196) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943791) (lf 8781541976481743814682) (lf 16040943791) (lf 16040943791)) (lf 837769595577647158))) (node (node (node (lf 13221798021) (lf 126453166162006) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 7527172404258653405242) (lf 7449468971) (lf 7449468971)) (node (lf 1080978823225868432) (lf 7453367386077380771848) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3178765) (lf 7453340380972290916390) (lf 3178765) (lf 3178765))) (node (node (lf 14026940557) (lf 109956934729752) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 1080969471202082880) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832771233) (lf 8781478918390379118604) (lf 14832771233) (lf 14832771233)) (node (lf 3457357) (lf 1071957873766760504) (lf 3457357) (lf 3457357))) (node (node (lf 156132798865434) (lf 8855355975473992138780) (lf 156132798865434) (lf 156132798865434)) (node (lf 15235326147) (lf 8855464088253328293964) (lf 15235326147) (lf 15235326147)) (node (lf 62129454227529) (lf 7674728322658879438870) (lf 62129454227529) (lf 62129454227529)) (lf 3416479)) (node (node (lf 3825606695) (lf 9150638997438796218412) (lf 3825606695) (lf 3825606695)) (node (lf 119310502125765) (lf 6272568599774962565128) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507124990160) (lf 7674638256163890004000) (lf 132507124990160) (lf 132507124990160)) (lf 1116992772475125814))) (node (node (node (lf 109960827576454) (lf 1117018060974129252) (lf 109960827576454) (lf 109960827576454)) (node (lf 91882494649641645491191824) (lf 8486457139288823463994) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14832804051) (lf 1071931485487693832) (lf 14832804051) (lf 14832804051)) (node (lf 3408153) (lf 7231952432688632627242) (lf 3408153) (lf 3408153))) (node (node (lf 14161207443) (lf 1080980466318344216) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184567) (lf 7822338331533634011208) (lf 136902151184567) (lf 136902151184567)) (node (lf 8634112179769926238370) (lf 7674539171474529533974) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473751) (lf 936857581124190278) (lf 3473751) (lf 3473751))) (node (node (lf 1318945) (lf 7527091331768779194412) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 8855464092651374805076) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407546245347) (lf 6789122479731647971354) (lf 131407546245347) (lf 131407546245347)) (lf 126453166161944)) (node (node (lf 10920940896786848202760) (lf 8486367065097252634678) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 99739700883462732043010058) (lf 693629116385280008) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1728691) (lf 891800694129475616) (lf 1728691) (lf 1728691)) (lf 954868683179196480)))) (node (node (node (node (lf 1138821) (lf 1035937874518523976) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 8412670160794827784246) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 7305658325498614562824) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500640313) (lf 765702103586127908) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6346382602072256233604) (lf 954857684640038936) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388643) (lf 9150666026733141884986) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865689) (lf 6789122472035066576908) (lf 66526426865689) (lf 66526426865689)) (node (lf 3391789) (lf 7674737344151785357360) (lf 3391789) (lf 3391789))) (node (node (lf 10134634630) (lf 7527046286976412385308) (lf 10134634630) (lf 10134634630)) (node (lf 11732417495893935505438) (lf 1117002666804428872) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 65428391780423) (lf 7231871356900223533078) (lf 65428391780423) (lf 65428391780423)) (lf 3539303)) (node (node (lf 12013854883) (lf 7822320301741961707564) (lf 12013854883) (lf 12013854883)) (node (lf 109964519030918) (lf 1117024657037197398) (lf 109964519030918) (lf 109964519030918)) (node (lf 15906676909) (lf 7453250302382673575962) (lf 15906676909) (lf 15906676909)) (lf 864785695783780396))) (node (node (node (lf 2483101701) (lf 116557292945492) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 9150611981338590085174) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901283135817486237712) (lf 7969786148149640167432) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 991297) (lf 7010528451209908797478) (lf 991297) (lf 991297))) (node (node (lf 1140957193) (lf 1116994970222805016) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 9150503900445091135552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810589) (lf 7969759128750899150860) (lf 1810589) (lf 1810589)) (node (lf 3350935) (lf 7674737348549831868472) (lf 3350935) (lf 3350935))) (node (node (lf 32437673631771) (lf 8855301932278463594524) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691389089) (lf 954875276960628812) (lf 106115691389089) (lf 106115691389089)) (node (lf 9076870067985174806694) (lf 8781442895090918227990) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473779)) (node (node (lf 6912663591) (lf 8634031084182186917932) (lf 6912663591) (lf 6912663591)) (node (lf 57729796874309) (lf 9150666053121420951658) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584211049) (lf 8781559990880253329434) (lf 7584211049) (lf 7584211049)) (lf 918834388870463542))) (node (node (node (lf 581639) (lf 136348770959446) (lf 581639) (lf 581639)) (node (lf 12819243183) (lf 8412616119798322495546) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 7453376393276635529224) (lf 6107619411) (lf 6107619411)) (node (lf 3326221) (lf 882796793409601574) (lf 3326221) (lf 3326221))) (node (node (lf 11879587985) (lf 1053952271081603096) (lf 11879587985) (lf 11879587985)) (node (lf 4362543159) (lf 1080969471202115648) (lf 4362543159) (lf 4362543159)) (node (lf 6913040483) (lf 7969930265536739541004) (lf 6913040483) (lf 6913040483)) (node (lf 3244369) (lf 7969885260326791331908) (lf 3244369) (lf 3244369))) (node (node (lf 10805813403) (lf 1116978477548617756) (lf 10805813403) (lf 10805813403)) (node (lf 14161633475) (lf 9150621000632472748108) (lf 14161633475) (lf 14161633475)) (node (lf 7047258185) (lf 891795196571336726) (lf 7047258185) (lf 7047258185)) (lf 100064618266648)) (node (node (lf 7046897703) (lf 7527109351664846848054) (lf 7046897703) (lf 7046897703)) (node (lf 114912455598217) (lf 7305586267904576503816) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506990543024) (lf 7010591498306157215776) (lf 132506990543024) (lf 132506990543024)) (lf 954865384912748602))) (node (node (node (lf 352267) (lf 1080990363735162982) (lf 352267) (lf 352267)) (node (lf 106114751766673) (lf 102260621885498) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804037) (lf 6272568601973985820684) (lf 14832804037) (lf 14832804037)) (node (lf 3277083) (lf 7453367404769078444074) (lf 3277083) (lf 3277083))) (node (node (lf 14295474323) (lf 126450683002904) (lf 14295474323) (lf 14295474323)) (node (lf 34638576115739) (lf 8486421118188385828936) (lf 34638576115739) (lf 34638576115739)) (node (lf 1603336999258325028) (lf 6493974572352735019030) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391835) (lf 1071975465952804952) (lf 3391835) (lf 3391835))) (node (node (lf 10625612834976808796184) (lf 8633895976193365557292) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 125907571875973) (lf 9150621005030519259220) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407411962059) (lf 6125057707475405668378) (lf 131407411962059) (lf 131407411962059)) (lf 136348502523928)) (node (node (lf 58827831894059) (lf 7527172402059630149686) (lf 58827831894059) (lf 58827831894059)) (node (lf 128656485138570) (lf 6789122469836043321352) (lf 128656485138570) (lf 128656485138570)) (node (lf 8121147479) (lf 7969930276531855818784) (lf 8121147479) (lf 8121147479)) (lf 1026926277485690944)))) (node (node (node (node (lf 1138823) (lf 1080973871060746312) (lf 1138823) (lf 1138823)) (node (lf 1351106279510458404) (lf 9150539923744552026166) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8707854109071898132620) (lf 747672311913824264) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16712122552) (lf 7969786163542802956324) (lf 16712122552) (lf 16712122552))) (node (node (lf 7527046286980775231620) (lf 837769590141796376) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416606373) (lf 900825484630753344) (lf 12416606373) (lf 12416606373)) (node (lf 14564368585) (lf 6493992581253686394892) (lf 14564368585) (lf 14564368585)) (node (lf 3359031) (lf 7674755358550294872112) (lf 3359031) (lf 3359031))) (node (node (lf 48930482233367) (lf 9150359765465805717532) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953575611) (lf 1080973869248626760) (lf 12953575611) (lf 12953575611)) (node (lf 131407143526599) (lf 8781397859094644441110) (lf 131407143526599) (lf 131407143526599)) (lf 3441003)) (node (node (lf 8338730055520019054755) (lf 8486403088396713525292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1117018059967332442) (lf 1646665) (lf 1646665)) (node (lf 62129856929895) (lf 7674638252865355120666) (lf 62129856929895) (lf 62129856929895)) (lf 954857688331354156))) (node (node (node (lf 1122437) (lf 1053958870097805396) (lf 1122437) (lf 1122437)) (node (lf 1062944631225090188) (lf 8855491097756464660534) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178579145) (lf 7305739390291907379208) (lf 132505178579145) (lf 132505178579145)) (node (lf 3318163) (lf 7453277330577507614758) (lf 3318163) (lf 3318163))) (node (node (lf 2214731785) (lf 105558888153112) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091735) (lf 8486457142587358347328) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810649) (lf 7674638245168773726220) (lf 1810649) (lf 1810649)) (node (lf 3211591) (lf 7674755362948341383224) (lf 3211591) (lf 3211591))) (node (node (lf 85232590831888008332066826) (lf 900805693153017884) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115624272032) (lf 8855392030659290234956) (lf 106115624272032) (lf 106115624272032)) (node (lf 7047274597) (lf 7453313350578433622038) (lf 7047274597) (lf 7047274597)) (lf 3375481)) (node (node (lf 1035923583015338118) (lf 1080958476085805100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 7010393326728413020168) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856716849) (lf 6493992592248802672672) (lf 62129856716849) (lf 62129856716849)) (lf 1035927979182309430))) (node (node (node (lf 1630343) (lf 128652189450330) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 9150485882748046737466) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 8781541966586139164680) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 972868785957175334) (lf 3260687) (lf 3260687))) (node (node (lf 1204243) (lf 1026932871938015256) (lf 1204243) (lf 1204243)) (node (lf 8120639543) (lf 8855464081656258527296) (lf 8120639543) (lf 8120639543)) (node (lf 15772459235) (lf 5903651740395191353366) (lf 15772459235) (lf 15772459235)) (node (lf 3391829) (lf 909834883848290372) (lf 3391829) (lf 3391829))) (node (node (lf 14832345229) (lf 9150611967044938924060) (lf 14832345229) (lf 14832345229)) (node (lf 55530505183301) (lf 1026937269984608340) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121032777) (lf 7969930271034297679894) (lf 8121032777) (lf 8121032777)) (lf 109960223064088)) (node (node (lf 7046832165) (lf 8633913996089433210934) (lf 7046832165) (lf 7046832165)) (node (lf 936859236700815496) (lf 675614717875765256) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 811091) (lf 7674674284960909033504) (lf 811091) (lf 811091)) (lf 1035930178205564986))) (node (node (node (lf 1400971) (lf 1117021359509012586) (lf 1400971) (lf 1400971)) (node (lf 864788446912544912) (lf 1116994970223034426) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104419557713788950) (lf 7453160222693544607756) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3490077) (lf 7969903260431649685546) (lf 3490077) (lf 3490077))) (node (node (lf 1745029) (lf 126450683035672) (lf 1745029) (lf 1745029)) (node (lf 1414164371814629402) (lf 954873077937373256) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 125909316706469) (lf 7674566193072293806102) (lf 125909316706469) (lf 125909316706469)) (lf 3539291)) (node (node (lf 106113677893777) (lf 837764094731173932) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670172896167502018) (lf 125351037190230) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1071986469458690218) (lf 7305649328194964455450) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 819740903416971292)) (node (node (lf 102816082665643) (lf 8412616117599299239990) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 6125057697579801018376) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986667575) (lf 1071944679627227168) (lf 7986667575) (lf 7986667575)) (lf 1080969473014235200)))) (node (node (node (node (lf 1204363) (lf 112159514902604) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 1080963973643943990) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 7010528434717234380808) (lf 5436465223) (lf 5436465223)) (node (lf 1941725) (lf 7453367401470543560740) (lf 1941725) (lf 1941725))) (node (node (lf 81605370723245044590002182) (lf 100061329932312) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12349489316) (lf 8855337980866691924032) (lf 12349489316) (lf 12349489316)) (node (lf 136354006204616) (lf 738667311682322444) (lf 136354006204616) (lf 136354006204616)) (node (lf 3359035) (lf 972874283515314224) (lf 3359035) (lf 3359035))) (node (node (lf 31338296188937) (lf 8855256896282189807644) (lf 31338296188937) (lf 31338296188937)) (node (lf 12819325103) (lf 8855464086054305038408) (lf 12819325103) (lf 12819325103)) (node (lf 135805726941351) (lf 7969759134248457289750) (lf 135805726941351) (lf 135805726941351)) (lf 3244399)) (node (node (lf 125905692565667) (lf 7822338316140471222316) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 1117024657037197402) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192090799) (lf 7674674281662374150170) (lf 132507192090799) (lf 132507192090799)) (lf 1053936880133685292))) (node (node (node (lf 11074117765) (lf 1117009265149542484) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 8412580091001303466042) (lf 4228259887) (lf 4228259887)) (node (lf 16174948553) (lf 7305766411889671651336) (lf 16174948553) (lf 16174948553)) (node (lf 3547567) (lf 7453313359374526644262) (lf 3547567) (lf 3547567))) (node (node (lf 5436219409) (lf 1080969471201902616) (lf 5436219409) (lf 5436219409)) (node (lf 135801968320663) (lf 105559156768832) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777825) (lf 7453313345080875483148) (lf 1777825) (lf 1777825)) (node (lf 3342663) (lf 936849884542795832) (lf 3342663) (lf 3342663))) (node (node (lf 837755303000948874) (lf 8633977032190565351452) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 5033746499) (lf 1117004865827684428) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755017) (lf 8781478923887937257494) (lf 66527500755017) (lf 66527500755017)) (lf 3473785)) (node (node (lf 3288653861) (lf 1116987273641672748) (lf 3288653861) (lf 3288653861)) (node (lf 57730333745161) (lf 5682272789415183171592) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192107217) (lf 747685506053357600) (lf 132507192107217) (lf 132507192107217)) (lf 1053942377691824182))) (node (node (node (lf 79174032212100) (lf 1035953267681312868) (lf 79174032212100) (lf 79174032212100)) (node (lf 1450033) (lf 8633995063081749282874) (lf 1450033) (lf 1450033)) (node (lf 186922681647172) (lf 7969930263337716285448) (lf 186922681647172) (lf 186922681647172)) (node (lf 3211543) (lf 7305703380186586021930) (lf 3211543) (lf 3211543))) (node (node (lf 1466515) (lf 116554273030168) (lf 1466515) (lf 1466515)) (node (lf 66524816023577) (lf 9150620994035402981440) (lf 66524816023577) (lf 66524816023577)) (node (lf 15504007363) (lf 6493947550754970746902) (lf 15504007363) (lf 15504007363)) (node (lf 3539285) (lf 972885278631592004) (lf 3539285) (lf 3539285))) (node (node (lf 4228128799) (lf 9150638988642703196188) (lf 4228128799) (lf 4228128799)) (node (lf 125907571876035) (lf 1117009263874195540) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630363545429098570) (lf 8781623039076013375510) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 9060433944)) (node (node (lf 3825606665) (lf 7527136373262611120182) (lf 3825606665) (lf 3825606665)) (node (lf 1663051) (lf 6272586614173472079880) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 7674728328156437577760) (lf 2023635) (lf 2023635)) (lf 1116994971498381370))) (node (node (node (lf 42334217805837) (lf 864776894657298456) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080969475564863632) (lf 8634103149472806371386) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 48934106603593) (lf 6051225687487578062860) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244321) (lf 7231952435987167510576) (lf 3244321) (lf 3244321))) (node (node (lf 47830836387863) (lf 1117018059967332376) (lf 47830836387863) (lf 47830836387863)) (node (lf 104466155454618) (lf 8634031099575349706824) (lf 104466155454618) (lf 104466155454618)) (node (lf 125909249589412) (lf 6272631657866327261206) (lf 125909249589412) (lf 125909249589412)) (lf 3391845)) (node (node (lf 105563922071696) (lf 7822284272944942678060) (lf 105563922071696) (lf 105563922071696)) (node (lf 8412670172895966150788) (lf 136347495645270) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177963) (lf 6789149501329412243482) (lf 16175177963) (lf 16175177963)) (lf 918820095219302428)) (node (node (lf 129204361715875) (lf 9150485880549023481910) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912724082885) (lf 7453223270889304653832) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023655) (lf 7305658340891777351716) (lf 2023655) (lf 2023655)) (lf 918844284475113544))))) (node (node (node (node (node (lf 548883) (lf 109960223211592) (lf 548883) (lf 548883)) (node (lf 8633913990596238000266) (lf 9150503894947532996662) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724033677) (lf 6494001586253917896712) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121032793) (lf 6789167521225479897124) (lf 8121032793) (lf 8121032793))) (node (node (lf 112710479126669) (lf 1116978477548142616) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466531) (lf 9150620990736868098106) (lf 1466531) (lf 1466531)) (node (lf 66526426882073) (lf 7010456379322219577356) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162411) (lf 8781478938181588418608) (lf 3162411) (lf 3162411))) (node (node (lf 84023517546408279848181766) (lf 1117021358502264856) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35738356244535) (lf 1035937872303800392) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029942616135) (lf 6494001593950499291158) (lf 61029942616135) (lf 61029942616135)) (lf 3359079)) (node (node (lf 12013838499) (lf 8855301941074556616748) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1117019159478976598) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177933) (lf 747682207518474266) (lf 16175177933) (lf 16175177933)) (lf 1116978478823964700))) (node (node (node (lf 1597603) (lf 1080976070084001868) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 1116992771199811638) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 7010555456314998652936) (lf 1712209) (lf 1712209)) (node (lf 1958079) (lf 972867686445547556) (lf 1958079) (lf 1958079))) (node (node (lf 1433735) (lf 954865381221548056) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 8412634137495366893632) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 6494019602851450667020) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522875) (lf 7674728341350577111096) (lf 3522875) (lf 3522875))) (node (node (lf 10330573028832560988168) (lf 864776896133988380) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953509409) (lf 8855491107652069310536) (lf 35737953509409) (lf 35737953509409)) (node (lf 1071983720075411622) (lf 7674638250666331865110) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359091)) (node (node (lf 15369281669) (lf 954857685043019820) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964745) (lf 9150666049822886068324) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911023) (lf 7674755346455666966554) (lf 16040911023) (lf 16040911023)) (lf 864791193073483830))) (node (node (node (lf 73735) (lf 131950455947350) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 7822320309438543102010) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 7674728314962298044424) (lf 1728595) (lf 1728595)) (node (lf 3195149) (lf 7969849215037097885734) (lf 3195149) (lf 3195149))) (node (node (lf 10805715081) (lf 109957203165208) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651826838) (lf 1116998268757917760) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564335777) (lf 891789699013197836) (lf 14564335777) (lf 14564335777)) (node (lf 3490125) (lf 882809987549134910) (lf 3490125) (lf 3490125))) (node (node (lf 1279039888305635340) (lf 9150503880653881835548) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624729795) (lf 9150611993433217990732) (lf 13624729795) (lf 13624729795)) (node (lf 7584161893) (lf 882787997316579350) (lf 7584161893) (lf 7584161893)) (lf 3383707)) (node (node (lf 3288653833) (lf 9150666019036560490540) (lf 3288653833) (lf 3288653833)) (node (lf 110514274869385) (lf 6493929528659879837704) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507124990128) (lf 7969786161343779700768) (lf 132507124990128) (lf 132507124990128)) (lf 864793392365174842))) (node (node (node (lf 1138699) (lf 1117018061242564708) (lf 1138699) (lf 1138699)) (node (lf 106114751783085) (lf 8634031091878768312378) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916741) (lf 5682272791614206427148) (lf 14295916741) (lf 14295916741)) (node (lf 3490073) (lf 7453313361573549899818) (lf 3490073) (lf 3490073))) (node (node (lf 12013756563) (lf 1117009263874179096) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 918844280918343752) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 7969687076654419230742) (lf 1876069) (lf 1876069)) (node (lf 3227993) (lf 972886378143219782) (lf 3227993) (lf 3227993))) (node (node (lf 35736342732825) (lf 7822239236948668891180) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840344261) (lf 9150611997831264501844) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407546245323) (lf 7010483408616565243930) (lf 131407546245323) (lf 131407546245323)) (lf 131948911722503)) (node (node (lf 10920940896786848186376) (lf 8633941017687197483062) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 112163810721930) (lf 6051252706886319079432) (lf 112163810721930) (lf 112163810721930)) (node (lf 135255098540210) (lf 8781541979780278698016) (lf 135255098540210) (lf 135255098540210)) (lf 954868683447631936)))) (node (node (node (node (lf 1204357) (lf 1035937874786959432) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 8486457137089800208438) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 7453232278088559411208) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13872496543862660726840) (lf 6789194542823244169252) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7526974222789667537028) (lf 94563771711512) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 7527172407557188288576) (lf 12282388627) (lf 12282388627)) (node (lf 66526426767385) (lf 7969714092754625363980) (lf 66526426767385) (lf 66526426767385)) (node (lf 3457325) (lf 7969885249331675054128) (lf 3457325) (lf 3457325))) (node (node (lf 12215050374) (lf 7822194192156302082076) (lf 12215050374) (lf 12215050374)) (node (lf 11732417495893667069982) (lf 1026930672914874440) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029808136231) (lf 7674593214670058078230) (lf 61029808136231) (lf 61029808136231)) (lf 3178857)) (node (node (lf 15235080355) (lf 900814489246040108) (lf 15235080355) (lf 15235080355)) (node (lf 1035937878814244998) (lf 1035953265466703962) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906480301) (lf 765696606027989018) (lf 15906480301) (lf 15906480301)) (lf 900814492534374444))) (node (node (node (lf 2483134469) (lf 116557292978260) (lf 2483134469) (lf 2483134469)) (node (lf 792728653582860428) (lf 8634112154473037873206) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716465226540187664) (lf 792708308187611144) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 925761) (lf 7453250308979743342630) (lf 925761) (lf 925761))) (node (node (lf 2214731789) (lf 900825483422728216) (lf 2214731789) (lf 2214731789)) (node (lf 93696104703966975552176150) (lf 954868679890862144) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832804045) (lf 765688909446594572) (lf 14832804045) (lf 14832804045)) (node (lf 3440961) (lf 7969885253729721565240) (lf 3440961) (lf 3440961))) (node (node (lf 32437539397651) (lf 9150449837458353291292) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691323553) (lf 954875277229064268) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129454243941) (lf 7010591492808599076886) (lf 62129454243941) (lf 62129454243941)) (lf 3506547)) (node (node (lf 88859811120685952352403462) (lf 8855392013067104190508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 5534653800828964536328) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856913489) (lf 936833391868379162) (lf 62129856913489) (lf 62129856913489)) (lf 100064618561590))) (node (node (node (lf 1122439) (lf 125353654517850) (lf 1122439) (lf 1122439)) (node (lf 16040468655) (lf 8486403096093294919738) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 7674737322161552801800) (lf 14295916739) (lf 14295916739)) (node (lf 3162383) (lf 7674737338654227218470) (lf 3162383) (lf 3162383))) (node (node (lf 14027071633) (lf 1080973869248479256) (lf 14027071633) (lf 14027071633)) (node (lf 35737953558553) (lf 1116998268757950528) (lf 35737953558553) (lf 35737953558553)) (node (lf 7181475939) (lf 936825695286984716) (lf 7181475939) (lf 7181475939)) (node (lf 3293521) (lf 891820485338775620) (lf 3293521) (lf 3293521))) (node (node (lf 10537361549) (lf 1080949679992815644) (lf 10537361549) (lf 10537361549)) (node (lf 15235375299) (lf 9150639015030982262860) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642313) (lf 7674755344256643710998) (lf 66528037642313) (lf 66528037642313)) (lf 102263909990424)) (node (node (lf 7046750217) (lf 7822257256844736544822) (lf 7046750217) (lf 7046750217)) (node (lf 119310502109321) (lf 7453160220494521352200) (lf 119310502109321) (lf 119310502109321)) (node (lf 974947) (lf 7231952427191074488352) (lf 974947) (lf 974947)) (lf 102263910219834))) (node (node (node (lf 614411) (lf 1117019160485757030) (lf 614411) (lf 614411)) (node (lf 132504104607917) (lf 1026922976333447226) (lf 132504104607917) (lf 132504104607917)) (node (lf 990910679573217476) (lf 6493929530858903093260) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3375389) (lf 7969876238833885413418) (lf 3375389) (lf 3375389))) (node (node (lf 1745043) (lf 128649974693912) (lf 1745043) (lf 1745043)) (node (lf 34638576050203) (lf 8633995070778330677320) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603338648727093284) (lf 6789122477532624715798) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3440987)) (node (node (lf 10625612834976808796176) (lf 8855256905078282829868) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377247941) (lf 8855491114249139077204) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407411962027) (lf 6272631660065350516762) (lf 131407411962027) (lf 131407411962027)) (lf 136348770959384)) (node (node (lf 58827831861283) (lf 7822320307239519846454) (lf 58827831861283) (lf 58827831861283)) (node (lf 1679437) (lf 7305631303900850290696) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 936836690403262496) (lf 8121147447) (lf 8121147447)) (lf 1035933476472012864)))) (node (node (node (node (lf 1204359) (lf 1117002667811340360) (lf 1204359) (lf 1204359)) (node (lf 1351106279510458380) (lf 100061598629942) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8707854107422429315212) (lf 8781397851398063046664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905708208312) (lf 792723701350400036) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 253969) (lf 864791188308672536) (lf 253969) (lf 253969)) (node (lf 1515699) (lf 8412616123096857378880) (lf 1515699) (lf 1515699)) (node (lf 16711885013) (lf 7010501415318493364236) (lf 16711885013) (lf 16711885013)) (node (lf 3408183) (lf 909823888732012592) (lf 3408183) (lf 3408183))) (node (node (lf 31337759301641) (lf 7084369465202851627036) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575607) (lf 1117002666804461640) (lf 12953575607) (lf 12953575607)) (node (lf 131407143526567) (lf 6494019608349008805910) (lf 131407143526567) (lf 131407143526567)) (lf 3457387)) (node (node (lf 1351717) (lf 8633977040986658373676) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 1117019159478976602) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503516619794991923246) (lf 7010591495007622332442) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 94567328825388))) (node (node (node (lf 11074084997) (lf 1080980467862077524) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693858444) (lf 9150639002936354357302) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174948557) (lf 7674674271766769500168) (lf 16174948557) (lf 16174948557)) (node (lf 3350935) (lf 7969786164642314584102) (lf 3350935) (lf 3350935))) (node (node (lf 5435957257) (lf 105559156588568) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841255) (lf 8634031095177303195712) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810641) (lf 7969786150348663422988) (lf 1810641) (lf 1810641)) (node (lf 3227975) (lf 909828286778523704) (lf 3227975) (lf 3227975))) (node (node (lf 102814874558611) (lf 900805693421453340) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115624206496) (lf 9150539935839179931724) (lf 106115624206496) (lf 106115624206496)) (node (lf 66528037642343) (lf 7674674279463350894614) (lf 66528037642343) (lf 66528037642343)) (lf 3408249)) (node (node (lf 1035927981061849222) (lf 1116987273641639980) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333810761) (lf 7231754255613330292744) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584161873) (lf 7969732118148251156512) (lf 7584161873) (lf 7584161873)) (lf 1053942375476805639))) (node (node (node (lf 1122313) (lf 131950724382810) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 7822338323837052616762) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522516036) (lf 7674755336560062316552) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293455) (lf 1071947978162110502) (lf 3293455) (lf 3293455))) (node (node (lf 1812127763) (lf 1080976068271767576) (lf 1812127763) (lf 1812127763)) (node (lf 66524279136281) (lf 9150611986836148224064) (lf 66524279136281) (lf 66524279136281)) (node (lf 15369789635) (lf 6051225692985136201750) (lf 15369789635) (lf 15369789635)) (node (lf 3424597) (lf 8781560013969997512772) (lf 3424597) (lf 3424597))) (node (node (lf 990879889489084556) (lf 8855473069064303984668) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042054213) (lf 1035944469373567060) (lf 55531042054213) (lf 55531042054213)) (node (lf 108807751488355205487820872) (lf 936831192845123606) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 109960491499544)) (node (node (lf 3825508361) (lf 8855274924974350483510) (lf 3825508361) (lf 3825508361)) (node (lf 972888033719779464) (lf 8781325793804024987656) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 811059) (lf 7969822190140798730272) (lf 811059) (lf 811059)) (lf 1053944576715079738))) (node (node (node (lf 1663115) (lf 1117021359777448042) (lf 1663115) (lf 1663115)) (node (lf 1080969475564880044) (lf 1026922976333479994) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 103367511405016791359471638) (lf 7674521151578461880332) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3522845) (lf 909820590197129258) (lf 3522845) (lf 3522845))) (node (node (lf 116558702723204) (lf 131948912263192) (lf 116558702723204) (lf 116558702723204)) (node (lf 1414162721943142426) (lf 954873078205808712) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 130307497435301) (lf 7969714098252183502870) (lf 130307497435301) (lf 130307497435301)) (lf 3318163)) (node (node (lf 10805813393) (lf 9150422824656682041388) (lf 10805813393) (lf 10805813393)) (node (lf 7822338331541218279556) (lf 126450683035734) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1071986469458493610) (lf 7453223280784909303834) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 837755301926486044)) (node (node (lf 102815948431523) (lf 8486403093894271664182) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 6272631650169745866760) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040055) (lf 6272640672762163413028) (lf 2040055) (lf 2040055)) (lf 1116998269764829248)))) (node (node (node (node (lf 1335435) (lf 1026932874555457612) (lf 1335435) (lf 1335435)) (node (lf 130304007577771) (lf 1116992771199778870) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449747535) (lf 7305676339897124077576) (lf 7449747535) (lf 7449747535)) (node (lf 1933532) (lf 7674728330355460833316) (lf 1933532) (lf 1933532))) (node (node (lf 1187979) (lf 1053942375476805656) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 9150485886046581620800) (lf 1499191) (lf 1499191)) (node (lf 190221619183690) (lf 6494001588452941152268) (lf 190221619183690) (lf 190221619183690)) (node (lf 3391803) (lf 8781623053369664536624) (lf 3391803) (lf 3391803))) (node (node (lf 48930482233353) (lf 9150404801462079504412) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819292335) (lf 9150611991234194735176) (lf 12819292335) (lf 12819292335)) (node (lf 131407143297191) (lf 765694407004733462) (lf 131407143297191) (lf 131407143297191)) (lf 3285391)) (node (node (lf 15369281699) (lf 918828888023990316) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852103) (lf 8855473108646722584676) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194343) (lf 7453340374375221149722) (lf 16175194343) (lf 16175194343)) (lf 1080958477897957420))) (node (node (node (lf 13221601413) (lf 9060434006) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 8633941019886220738618) (lf 7449485359) (lf 7449485359)) (node (lf 14027399313) (lf 7453340364479616499720) (lf 14027399313) (lf 14027399313)) (node (lf 3383707) (lf 7969822193439333613606) (lf 3383707) (lf 3383707))) (node (node (lf 9731940489) (lf 1116998268757737496) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 1026926274868330560) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1712289) (lf 7674674273965792755724) (lf 1712289) (lf 1712289)) (node (lf 3408201) (lf 8781587028970692018232) (lf 3408201) (lf 3408201))) (node (node (lf 102264984453258) (lf 8855337961075482624028) (lf 102264984453258) (lf 102264984453258)) (node (lf 13356277955) (lf 1026932871938129996) (lf 13356277955) (lf 13356277955)) (node (lf 8121032807) (lf 7969849206241004863510) (lf 8121032807) (lf 8121032807)) (lf 3506553)) (node (node (lf 3825524773) (lf 9150611975841031946284) (lf 3825524773) (lf 3825524773)) (node (lf 99135754527527676485877768) (lf 5903633718300100444168) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132507192107185) (lf 7231916398394055458848) (lf 132507192107185) (lf 132507192107185)) (lf 1080963975187660854))) (node (node (node (lf 900799099506311300) (lf 1035953267949748324) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362477613) (lf 8855355991966666555450) (lf 4362477613) (lf 4362477613)) (node (lf 186922882998340) (lf 936823496263729160) (lf 186922882998340) (lf 186922882998340)) (node (lf 3227927) (lf 7453277332776530870314) (lf 3227927) (lf 3227927))) (node (node (lf 1728659) (lf 1026937269984591896) (lf 1728659) (lf 1728659)) (node (lf 8120639513) (lf 8855491103254022799424) (lf 8120639513) (lf 8120639513)) (node (lf 15504007331) (lf 6789095455934860443670) (lf 15504007331) (lf 15504007331)) (node (lf 3359063) (lf 1071964470836527172) (lf 3359063) (lf 3359063))) (node (node (lf 2080595991) (lf 9150666010240467468316) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 1026937269984641108) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630363545429098538) (lf 1071939182069088278) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 125351036649479)) (node (node (lf 7046897713) (lf 7822284278442500816950) (lf 7046897713) (lf 7046897713)) (node (lf 50033081294923) (lf 7010456377123196321800) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023603) (lf 7969876233336327274528) (lf 2023603) (lf 2023603)) (lf 900825487650652224))) (node (node (node (lf 80999653353768227677749252) (lf 918820090991050776) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 8855464078357723643962) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 6125012663782550487052) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277089) (lf 7453313364872084783152) (lf 3277089) (lf 3277089))) (node (node (lf 47832447000599) (lf 1053968763756265496) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466155389082) (lf 8855392028460266979400) (lf 104466155389082) (lf 104466155389082)) (node (lf 1062975421309026468) (lf 6493992586751244533782) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3424613)) (node (node (lf 2885984291) (lf 864785692227010604) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 1080989262411497558) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906726117) (lf 7010510430214329516058) (lf 15906726117) (lf 15906726117)) (lf 85771235835932)) (node (node (lf 129205167022243) (lf 7822338321638029361206) (lf 129205167022243) (lf 129205167022243)) (node (lf 121509793849541) (lf 7969732104954111623176) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023607) (lf 7453232293481722200100) (lf 2023607) (lf 2023607)) (lf 954873081225707592))))))
set_option maxRecDepth 524288 in
private def p26661 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8ca1a2c3450686179a116c22d0c3d1c8e01a8f168e4300ec7e442c781b2043215fc2bf0bbe0b1a38fc0691f211bfe2108fa687130ee4790405b808e016a099c06b026502060348080826b01ac09a4387809a0e1a03fc06900fd0e160268384835f01341c4404b809606ba084c0490211040e0248102820b012408241078092041a080c04902010f9603783e4810701a4041405d80a2017237cc73b0e551b8e39d86e28d331cec34c46e78e761bfa346c7450d1919c63a2867080131ccc00446b18e661b9a327c7410c9d1a9e35886a68d231ac434846778d6219da334c6b10cd11bce37c86f28db71be436d46c78df21b1a33ac6f90ce91c5e39287168e171c9438546c58e4a1b12360c7250d811c0639287008c671d1c31947118e8e1c42383c7470e0d1ab635687228dd31ab437446d18d5a1b4237bc6f70e4119fe38f867e8bb31cc42ec472d8e5e1762393c72d0bb118ce39385d8801318cc0044f8781ae01247c34fa180a63e8279ec0751e793cd603a8f349e6f01d479b409580e20252048c071012106ce02981b287d701dc1f541bb80a606ea0dbc053036d06d602981b48373014c0dc420980ea0822100c0750401080e03a8202840b01d41024f0380ea3c0a103c075040d01960278064811f01c4047408d80e20232049c0710125018602780609def01cc77b413980e604e209ec07302790e3e02a838e872301541c84fd38bf2184a7e8c34707193c3e01b8f0e9f9305447e4425b84b602a27e7c4e100513f362c0861e8d1f1c94347410f80a2043a7e5c58b0c3d3f260608071011e3c040464dff8b1e08c2085c05102151aa614d8dfe872701541c946818d021ccc35446c38d5a1b0a7e3c0690162084c017807e9f8b00941be4fc380e63efa782c1830351195603a8f04817f013c01b8060813b195404e40338066013c05f4fc1806e3c62794c0371e513efe06880a89f233e440404fbd8b6a10b27ddc43d0b993e9e023806f0c6e3e9a7dcc7290e113ede03a824901510fa603b83e89f6b09c40544f8d813a3e340814fb381863eba7d8c5b5085d3ebe029824b01513eb621b85cc9f570a9c3d24fa9819a13227d3c41b008e0cf41d183869f071b2421646598cb20272327c64f01391ca63a287290bb1196e32d87410cf205c2320c6410e6619f40b846ab8e3e1aaa318c009013a3e0c318410d80a2043235ec6ad0d793e467c8809c8ca3194404e4f8585de02747c281329f4b093c2e24fa38c5a28f27c5c1831f153dee0298f7a83e301b40f8469f8e8a1a7a7bbc04f006a3dda7cfc04f1f3d3e5636886ad0c99089e03880c3044e3e527d0c24b03651a1639286848c7718ec36d4f7b84963dea376c7450dd91ce639d87388dab1d1436a4f9f819201727cec179066d3e6e19c8f7f81823dfa15ac05105691a1e3a086869f3319f47cbc7330c811d0e024809d1f1a042234ec7470d39191e3a186469e9717647a586fa9f2b00f404646898e861a227c9c17906713e4632787410c8918de35e809d0c6e1962329c65301393e3e04e83870ca61ade39986b680bb00d402e46938d26027232fc7330cbd3e3632f87330ca51a4e32a86610201195e04e85b50cae099431ac6350d253dfe03881511efd3e2e12b8f8980a60acc0d9466d8e3e19b27c3c15f020119ae3a1866a8d671d043594f858cd63e0e3a18650827701cc09d40bf817e01727a5c7470e4d3bee77d8f4b0e293e0603a8f8087db01dc1f647138e8a1c4a15ac2b502153e0612982049eff00ec0464f7d80a6095c7bdc1830365018e02780629ef3014c12b81830369017e01c805e9eef031c02e413f80e604fa34dc59f0c5118f61b284af08dd063e31e869a831b06340c785e69e7712cc79d463b8c761cfa7bac13102893dce2f8838308e53dc60c380288d2b1d1c34a4f6f889611627b6c0ff05591cae39585d88ce719cc36bc73b0dad1bae37587470cdd3dae2fb86289ed317dc30a46678c76199a7b3c5f70c253d9602c848517a518fe31f86eb093d3d8e21b85c49ec3128417a8f5f8de61be43524f5d88ae127c7adc6d31eb31d1c3754f578c3a12dc2e24f55819a09d27a9c179099118e623983e30dc6127c31c86ee9ea312b40ab4f4f89423d362ec86ef1e971cec3954f498da61b7e3a386de9e8f0bf417f829104053d1619b8f4384e609ac0544f41804600942724f3f8966021c0bb81569e7b064c12a82029e7705d404381569e7303fc23a4f3784a6080279ac25104053cce23e8f318892115a797c00f004a0dda796c2fd060201d40c2825304053cae18a82fc9e53013c064805c9e4f0d1c1f34f2580ee0d1c1f64f239e4631741d08c509e473c8462f83a5189d3c861db839f18a5198638f86609e3f0a1414e4187830e06242f3438d80aa0e3278ec0df08a53c6e25584148c3317e430c4f19818e3c5e027805c9e2b036407b44198956106230dc49b0c353c4e2c7861e9e2317dc30b4f0f809e032403043e780ee0f9a786c4c50c3d3c2e25b861e87fb12e430f43cd80ee0d041fe405f809e032c1e6805e87fb0ff41f34f09834e067c0144f078966187a782c25504093c0e0c582008ac30f8c2b046fd8e8a1bf2780c58f1dff12ac30f4efd87c6129277dc4cf0bb13be621f80a89def03a409c4ef58bc21774294852304b206ca779c44f08a200a2778c281060e0bca777c44d093d) (q (ReplayFast.packedGroup 6 0x213e1968331041601c40f582ef18fa2ec44274c7d842208346594bb18c3e01dc0068075003e06a47ec85850c5621ca40ec77d02622072430c07100e608441068c82909f325c1078e10904701dc0388437082919d67fc82e717b235c433a861e903f06643c0c4cf09d519d604f8723003e0a6c05281b300e201cc33a87750f6204c43c087ad00fa2ec463e4781814a007c0d9820b013e162c2c085870f6609e48594675813e1c8c14d90b50cea1e04859857d103e1df440e81310332358240fc071103e1dfc42b807d04c2066464a481f903e18ac3c2481f80e201d4039813100fa3584641820d19011e0633a820b0536027c39190b5014a01cc19582790b7e15f431485fd0f021df440e88230262361a3c0c0750f0207ac0cc8e088f0301c4039878310aa01f40cc8c7c8ceb082c14d809f0e4642d4052807700ea19d419582790b0a15f440f884f1a36218233ad0b500ee01c403a8073066e0c1433a8fd90afa207c3c0884f10c601f40988261190519d603880730cea07ac3c1882510aa01f46b08bb198fe07045d8467585020bcc35286751ac6161431590b69ac71e046b1884ea16f1e1442b8d6380ea01cc09881491ac6358285ac20b014a027c2c585810b0e09e4859862b10c542ce03a81991ac221540f590b19c0a2fdc0e38df690ab21543c150af87c61572704ce0919fa0a9c6fb50ad87c6127a7b6c5f51ed9429e224848108b12f667fc87dd17b235c43c38f498262216a735c5f501fe1204717c4751e9211626b9c01d001a03da68dc1eb07c6346c7354d71895a35c268dcd1b054e38ba6b8c07100e635be0bc81569adb133c0f583e30ac5358e1098d889ac301c403a807318fa35bc1078d7099af18740ab4bd9853635b46b080a5003e06cc04f8071001a01d4039876f1e2e429c63e8d7319ae35bc5ec820f06560cb40888d62a14f01dc03a80730332219c7ec887703d62f740e08d7a9adb35843e280a5013e01dc0068075003e01cc14d81b31ada06644338fd91e2e21dc85481eb1af535863e282810f46358485350ab889a3bf26b6cd6d054e335a6b0c7a30f8a029404f8071001a01d400f80730ede0a6c11783311e2e06cc8548d6117b6044466c50a9854e2ef40e08cd6a14f027c038800d00ea01cc17a86a10dce1dbc8518233045e16342c48583032e219c43d8877214b133c2a384eaa1470cac1988ce11e2e359c0888bdea1431624119509f83d60bdc2af86a38e2e1a8a84ec70109d1426e0cc90649b0f14fc0d68d8690ab04c442a4fef80ee01d47f75099801a007c0d450978d3e1a5a84ac22904f1424e7878338a12318ac3ec508f84a2062c0da4463819a42340c18fa10c02092c0d4827504f2161426984f9065e0a0c30f85e70586118c0a98f14a11b092c844508b8b9e175423941918322064c2f35089830606d26c0cd8507ea360209ec2f90279100625584010c3d421e06680a8a10b092410d9083830a0802840c025061e3bcc07b507fa0fe30bc0e58e38a0ff077c0e281dd182941f62a48543164541ee29b853d0a622c7283cc4cf09d941de83980a900e60c0283ac6d70e291ba631789e68c8715ec2c083e685631ba432142a98552174c158507380ea094c05440e781ce04fa7c6c0491f191a06022802882ff05fc10881f0861f13740c0c6010bcd012e1218181054e012c340830ea0e309b42c78089046541be2128507070d41b6070810aa0d717ec171861684fb08ac061809084ef09f40518276a0d30c4414582faa0cf0ce47f384c8854738fc1518d10a0cb133427550638952187a830c4a908dd417e3398148a0bb178427c505b85c60b0a82cc57d0c3d415e2c6861ea0ab13a4373871486ff16142e6419d89b2067427d437586ea004c1bf5053818a0242828c34106ed413e2f184fea09b0a14180504b8daa1bf427485d508ad412621e84c8a08f0dbc27f504583f60c02821c6d70d41410626a8572a07f05e419a503d89b200a281dc6ef0dae116281cc4d909ae00a281bc4ab1f993ed61348fb4a06b05dc054503384de0cda337c69d0cdd40c60fd8574a05f135427d502d8d8a1bc2815c26f0b9140a60c28202a04f1ce438a50259ebe129a811c443015140862678562a03f162430f501d8896129280dc06f0846193a80cc071018202a279dc4b31e7602a403881569f733ee42884fdd82d23f7403f5017807e023a80ac3e907da0d0420c501389b615ca808c0b107ea00c4040500f87ea00c438f500d849e17042d4500b80e602a400b8138a013163c20b5007808a06a401380f306f9401607382850279400e059803107ee02027ecc57f1fb13f3e14b83448a37138c7e74515804a037406f83930a2a146c2f3434b86960d242f34f8580da090c7c250018956103a7ffc34506ed3ff637c86ef093d3fee141829c9ff300740854ff7854a366a7fac00d1e2d3fce26a84f89fe315f47f7c59b0aed3fb62e1861e9fd709d413d8fe98b1208d27f3c24d1f7d3f962c38f069fc703dc06e829c9fc3136c2bc4fdf8b0e187a356c6ad0b2d3f76323867a9fb70d141bd4fd989aa15e20b5c14302d53f5e06281550812023a7eac5a101513f2619f838c9f4f009c1bc4f918b16103a7c1c18703513c863278f828e8f3bc43a2c6a70bb11d0619f83928e7712bc30f4733867e0e3a398c4ad0c3d1cbe19d83868e5710d42e647258b06) (ReplayFast.packedGroup 6 0x13342744ea387460ebc7514d1983d63462172c5fb05ca18525f6c1c1038e2fb41988e149fc317ec1718e7a9b6f06f40e08c2c97db01440278d0317fe04446db4bbf977e046c5f64fc5837a30ba6edc2a71bb53d3e02a80530b3e14aa5fcc1c917f13d260e381c11c1d3c462c681a3209e0a7273dc05300a20a0c1624e6b80aa014c708c4d30a5138260298051062e0afa6b0cd610411367626d857a9b330d041f34d938bfe18a26c5c18d036504260af80d70211361e021837906fa11ac1ec4d8182ae35ee06d813e8adb15b41a783ea9aef1c5c3784d63a02a3c6a68dc10d05912cee2f585ed0bde17a42e885cf0c5618b468d87190de62874562884710922e1418b862916f6169c2d184a1093e02a45c4812b07c62cec79f894b026229cc6b0c28b05f9346e50e8ac5108e21245c283170c522dec2c985a70b4602a45c4855d0abe0f8c0f48b3b20e226d40f5906914e532ce028810d003a02a264bc053036a007c05446eb850204c47a741478dd6051a411c07d104532561c983d6991300d40314c8786ae321626784e899070d542a484e898ff0d5c8254c7389a613e25ecc3f90d8e1c0a5d8c4fb09f201148284861899e41542ae4855899e1bec388855c90731654268855c904b0d741b680289047052c339845c903b003c7e247d580ee01d47f047cf8b2a13447dc47c98cea1f2430a85f70f931ddc052801f036615dc3e886750f921f0443687cb10f51f2631587c88f970b540d68e408f931ddc052801f036619d443887c5035a3904169876e8f4b14ec43847778eee15dc3e886750f4a21b429f854110f6186c40a47a58aa21ddc33a85530a7621c430d880e8eef17f42bb87d10cea18543bb887b0a961d3c43147778c5619d430a85770a8e219c3a7c07100ea16340d182348aef15dc3a787dd0eee42423c5cd211c660a9c73d47778aee1d3c3ee87a505aa19d43c580711ae21df43bb87cb00fa330c29f85550a961f543e487d3087a16142cf85c48e9f15dc3a747cd8da61b7c23a474f8f4a1f3c40e84970f9a1eb43a7481d8cea3c422bbc74b0aed1eb62248e6a8eeb07ac07f8cda8aef35c43ba85770cea3fe43d187870f5a216c3d18d710f0e029403a801f00e604c481b887703d6362c66d82a5036635ea3d6cff9014a01dc0388075003e01cc415807d0f5a07ac43b885b026220e40dd87b189b6168c2bd47ad80e201d40398f4919011a6e2fe869a8f2b066427747898f1231dc1f88c728f130fcc1fa8d448f070cf4318477f803e06ca3bac5770f8a1d2e33a874b092e3c423a5cd711ae515de3a58d710aee1dd43d8813100e201d4039862b0f8231f43de81eb190201f43d6877d8956208a2bbcff90cea1d2c2bb8d710efe12a43be477f9ae2418c315807100e61dfc42b81310f0607ac4398581104e01f416a8c848f0701d40398bb08eff15f42c387948aef1d2c6b887890f0619d47fc85770c5601d403988230efe215c439813103d62ec22bbc62b014a01dc038802100ea007c039881d104e215c03e8131190220e40f581bb10e6168c26d86430aed207663e8795903a1e5442a81eb10c1207603a8073103a0b5441281eb1b151e560528071003e01cc03e81b310711dfe03b80751fb201c4010800d0efd1e0e33a877c8eff16043ca477d8c561e14411877d0efe2f643c18c7d8afa3fba5ecc07700ea07ac63e47898cea1d2c6b8807700ea12ac3c481eb17b21dfc3be8c7d87c60b547334bd983d601d40398861103a2ec616a8d8a90c301c403a807d05aa32a23c4c74b1ae212ac30e87889073321463382a518fd1e2603b80710042003403a80730c561e243c288731072215c4138fd9026201f41be886306b232223c4c7891fde21523c4c6751fde209416a87888f3b0d643ccc72d0f2f1b6c22b47938db61cb23c8c5850c3d1e2603b8071004200340398c851b360fd41f98d991b3a10f41bb474b8f1219d47fc879900e61d2c16b8d710ee604c466f80ff0f2d19d67fc82e717b219d45d888610f12029400f81b318fa35c43b9879100ee003400f80730c3e1e64098862b0f3e208c2be85850f261e740d483e31b0a35dc0de8d929047161c4114795882e1054219837a8f2317bc3c884a90f291e463c8848d0e951e4630e82cb19061b6c39f862b0c1e1e7c2aa85cd087a1e42641c74b214e1e5a63ec861013e029413c8d710ee635cc3cc813120c601dc039857d0b0a161c3ce879b0f260f8c2a58daa90c331f431580a5003e06cc3e887c110c21634641861f095a1e12641c14120c635ca430c7d100e201d4431829b046a1f442a585ef06620cac165809f00ee01c400680730c3a163c2c1822902ae209c4398785099e3c5c3b58c830e0213a41a88857026221846c090a92145320e39e860f090e212263ec07100ea0a6c1174bdd892a11ba5d8c67505ce2f643c590910fa301c403a826f214119d61738bd90cea35c43bb8d7309521f4430f820b00ee01c4006801f0c561f642be85850b0e1f5c3e981a90f96066403e83e31931213e04f8ff48ceb19d46b8884e90c3319c63f82a7190d213e2548d728ceb0b9c5ec820b001a19d41988f19109e2f740f58861176235825eec0a5003e06cc03a80731af636240e38bdc909f003478c8331014a007c0d98075109e0a6c63e8c83180a074c7144c83838206f460c4c7d814a007c0d980752161))) (q (q (ReplayFast.packedGroup 6 0xc4408682bea2ff13442ca855ea2fb0bec19b917b8492030c13c517385fa0bfc03a9172a2f301cc03a82fea2ef45cc0149175826e453a8b2d15f026e04348b2517385220a4c01451718bde17b44f04f4785fe0bf403a85df1e8d45be18a8334a2db0fb420b516b84c627aa8b4c24904053d1e18a8f4705fe459e12a8628a2cb0a2c18d85ff22a20b222b7c2fb0ade179a875c29109b2179a24cc49921d5458e0d89161871a14a2639c58b18e5346e2fd828b05f60bf479a81371a35457e145831b05f94576145831b05f5433e2fe90cea2b71b8c3775159a2b2150c2a78b1aa2b32e8c2a48b26a2af092c2e351558c02454e26f85e6a2a33cd417d514f86020bf41298202876f161c39d43b1876e0ec41d28eca8e371c6c33b814980fa05228a6c44d134940ae2c4902aa2970a2c1815149990a1e5e3cb8702a28f112c8a2c44916f9450e2f98f4ca2830d647ad46f78bbe185235dc6f70d7544fe0d9852ca27b0d641ab8aee8d5f1b9c357504b86b2412a89dc43707d144e621e85caa26f07a4810511da23a1c0a89ac5cb0a4e137c7d0513388f63d9a898c50109f60dc481e47ff896e1ffa7d2cfa50b9944be30082c482531b743348128a25b10d42e2512b85963da2894c49b0c25449e21e85c4a24b0a2c18882fca247111c22c5121807a023a88fc0c5011d447636d845ea2370d647984347868e0faa88cc5f90a59445e2a18545165144567af82f6a2271c5c81051118c5a2b7a887c34f07d944367da85c8a2171b6c38151098bfa14b2883c131203931ce1b38c7281c30b0c0708138a20b41d422c5103809a1c7a880c0d104f543fe2fc85229c973c742f343899c960e227adc44b203a3d6c22b4f21817a3c8287ec4d10e8943ee37c87150ac51e4e2668792834b069427f50f9886a0d9c1ea50f78df21c5286ac6a705ed409e0c5825104110f261e485269f0b409c2b14d81895a36023e5c1611f091bfe29f87ca8097058c02540b7816e1bfa858c42721a93d260e58f488a570ea485843bd8a560ef283ec53120f943d612690868e57161c3954bdd89522f72879c0e1021941062979064a05f16148174fd7850a0bea79ec57f20813c0e01d8fd68adf15bc79e4e1384a23c0a615cc2b17fa071c7094c2b837a070461550f1892a1322877c183036543b624d8f668e330a2c16044a78e321bcc25350eb88de177430950e9862e364a84dc5352135439e12581b88d071bf434150e5830606da871c3e71fb1438626a857f09f5190e3218574a1bf179416250dd8662432286dc28505f93ade06280929cd33adc762855b1cd143661ac9078a1af23ec46b835911c914e62a285390a9e2e8286ac3a31c3d42ce30084d30a453c8e2a8853b1649392e7258f228713392c62f838918c1392e72590b2a1a7154c2a88b1ea0f72db41ac8b4c922314bc2a285431649243e58f907b163103a6074813e921b24344888359121d43460c281a8a19f179c1a290cd89be00a279ac18b1e69432e13a858904f54326066817d218f09d413d90c5895a407a01fc03f0119430e22584569fbb02bc7ee50c18982187a85fc39d1db542f622985e69c3f387c1d783b51dc942c61d090b09c3f387c76550bb8b0a31ca85bc1eb1de142d659d860ea14312a407b4bef874a0ec462143bd97de3b341de8ece97df0ecc85a452b873a0ea41d38edc896f14ac5f784b7074e0ea402a90a100a60a6c7138ea383823952728c1c71d39392e1d383a907463ba225bc52b17de0154859852b17de015402984b71ca2073c77344b797de0ef41d984b7072a0154767861f185f0284202907108892fbe2958055009e2fbc7918c5300aa013c7918c6100aa013c791839f18bd2fbe29584bf072a028402a805300a2013c72584451d4642dc1d28bcd181a2fbc08a8c2f0b82149c62a85090ec530be027805500a630340e48c2ea16f3a8c85b8395014211148388f0aa16f0154027909198a60e646254ea381420e5422284b7009e015462883950c3e3184838839b1891392e2958e2300aa013c7258e4fa16e3142725c055009e392c62183b118a5392e0278399074a312a617c055009e30ba711c4051e1530be6178c29074a30b270dc11502b605c262bc5a30c5114ae25d8e1b1c4614ac1ca84b518ae0e5c027861f189611ac85d4c579c36388c295804f18bd2eee62b83f5177514ae1ca804f0036002c1d0839b0a56311a711ce1b072a0154027801b0016313c71183ad0a56310a711ce1b009e01546294e1b9c360e741d783510976015402990911c9e0a6c0e08e229c3712ec1ca80550036002c70d852b1d463a9a70dc4bb096a386c23580551c963b2c1d48eda9c9701541d18e1f87763b3a70dc39500aa014c14d861f2176387c1d18e490382386a70fc0531c96070470f50bb8036002c1bd858b06ed14ae235852aa173162c78350b798920e6c630452b86f60ddc2c5852aa16b0ed477350b3a1660ee41dd8ee6a1673b8c1de8ee48c77183c3198734820718ec30740038d721adc33086530006040a858c39b188d42a626984fa9f8b3f1460a452b802e002c78380f68a4f14ac2ed8526a14342841de90a3874e3ac2850ceaf07523b02848cead073a3a9a838c01b0016161c2c283789e9f17f47a750558b0e15f41f550519d4630d2684c1ad1a11116e2fa84490f9a116a827c62705913fd62c284f89fdf) (ReplayFast.packedGroup 6 0x18ca4ddc4490d0717d407f8e2e84331a0c10c49b38c8e020a3aec5f922511b5e22691e088b70d5c2a29148855317dc8dc41e7a2ea460425681e702f23d1c18a9165066e0bec12482030032009c22992190552187c7a18590855304ac1f6920106a20aa490884a10dde1b5c8618b5d0eba2852154cb6316fa289c8e688f883cf079c2fb845b137648442fe89b3055227145a78ba906b2115c4cec6d90e02426a154c5fd0bfe17dc2f48f5b167a281c5a682a9025617fc2fb899c85533cb417e9105053a0c14165845911b21b4c07f86950dbe0aa24d9c5f7242217fc8ba810b0bfa2d744d88b7115762cdc50a8b6d07c6477c4ff812b13663bf2154c2a908ed27fe2fe85f716da17fc50a8b710bd20bf48a78301060a188c01381e907d64084473871501fe1a6437184771aa60aa628782a8937717f42fb8b9b16c62df45a18b97089214d48d647979e96410222dc5f707de47ac9088fe5243617f42ff87970c5e116c57047978bee3f942fe8bab138e48443cb812b094226ce37786e721351e5e31282fc88b72b1c4f58ae315ba1654882812b23c222fa0f3d01d03ce116c9088797236204ac4dd9165136526ee1ac88d293672cf44ceca0723c223623d7c35715e51e5e22d921116ba45948d88a1502561d768f088e688b72e6c5b189bd16fa2d0c267844906b2115c36c8701033213b20f3c1e722520dd41f4845b0eba112c226914d16b21ebc46d475da25246c40958d1b20da0fa43ae8797227a234e22b8807a33a1b4a3cbd129236204ac68d906d23823d6c25086ef0dce346c3cb8ae706ae45da3cbc4a10dde1b5c861835713da4784460475da2520dd468d9217133a44a41ba8d1b09421bbc373875d0f5e47844ff879713dd1ebe5968af50f2f0f8c0cc825f1c391d7646988c306aa45da22dc45b08961134557445ba2520dd48d8812b1a3641b41f4845b0eba279c56185f5205a22ea3aecf5b22a1116e8948aa1242e277c5578a9107c60d5490a8d4283cf1e5c256861f0b2244a41ba910f2362346c83691810eba116c505844916f2285c4d98b03167223a4167819904be01642a681e721b11d763d7875d100e0b3c25b445ba252408c5058b2f08ae1b64380845b13762c4c8bbc54d0f29116e22b86d30dbe1b6438084cf229213b4644917708b606644d95177833225a222dc5f508b611cc07f852b118d2cbe1ac917694172d4c5058b2f15ee23741aa80ff0a9a351a3cbc79715954076903901ca21f0c742d08628a03b3f9490d918122ea46c49019205063604ac9059211203a18bc907501d8bce132c902831d02563f948c084ad15c61fdc570920d23fe443c56e852f0b2a452480e814f2395486e55d862f16e5482e1f791eb959e18bc8f55207a2ea46048d89203095a3f7c90d862f2372467e00c800b009e0154903920b0596467a90dd1b90fbf0064005804f00aa481c90587df059612da90cc5f7240947068a683751a360fa44ce8f5b13160d5c8e0499d92ce26944c6899d06aa0f8c44680ff1a85485e5ac8a110bea40b44715151951e0d5c8a89148a42b03fc4595213a06a13228bbc35715d11e5e3cb8ab0a0e70064839514d88964532887c4df22ee443c0219200a423112c2268b5ca41f2dcc51c8909171a112c8f0520d868a0d3c900520b83520a72904c4b70fbd481e24d843307b148162b78628a373179c8c091b923fe12b4078814d0992126c8878fdb2401480e2ee845300360d141a6920122cf0c748b382faa40312b48ff8411010e02a28ffc439015147f66bb8efca3f73d0c19c51f98aba35dc25150cd89ba43328aad155005147de1308d28a3eb01141bc91f3804e06a28f8c3dd093d0c46142917520d20b8479a8310a3df35dc81051ed8b3e171c7f385c4a20b0a1418081e92209466e8cd86faa3d72e747f28b42a3d31bb425051e785a20b5c45951e58e6e478e36a8458a3c317d481651df85a20b3c47351dd85d23c7a8edd10b08b20d4436c84110e2e0f74810502d81fe40b28ecc35906ae2bc28ebc449099e1e628eac44d2059474e7b3870308f61b6c8614e1d86aa016470e8e891e5231128e8c1ad1a2540b68ad84a087f340b41fc463f8c7e1bea8a8c54d151d1e5e5528abd13020d64224879721b11c6614591510e31473e36a90a6a2eb008c8ba51cd81fe116a8e5c35107ba10428e4c4cd0e5117ee2fd91c785c618528e2c0411e09441688291c3899e157a341c6910e09079e34181e6a38315348a451bf89a217cc2ca8511835a14428add15b08e9407680e91bd9aee15728ddc02708a546e618e8f6b04aa3f5a885c45d2216321289bc199235d3d6e1f1835921863d6c36c812b0e2e44dc18051b7868a0de28daca0d11be03fc5aa4981833226028d8d14f0602008c8d851b386960e4a8d8c02708a606428d7c3592186442c27751ad86b245228d5c47b08b143ae01390eaa35309646c551a788921e628d2c5fd0c51468e1738f68a343164c1828f6aa33f12dc409519d9eb212828cdcf59231146661b684fca32f0d442804d1b8636346a7a3c3151e8d3cce1a98f329e9b3d3477e519589a613f28c9c585215146462c28500a31f0fec1088562a31b0fe436286d8a3170f8c7ad518988963bf28c3c011004e0dda0c0c4d30301461629f855515f5460e2f785eb141d1d5625b8754a1d7008c22990eaa30301cc00f914e8623)) (q (ReplayFast.packedGroup 6 0x1ef43dc924324751ab62fb84bb0c2503f63de87b9146a493c7b580fd087e490c37440fd913e043c25d8a1b07de0ca44fc848501fa140c50d89f9088a0e441c180cb1bc631440888d4a81fb17dc25d889f021e0fbc1f48a230f7a1ee47b58fe714361eec3db912913f2111405580cb00b23d946318c2d18b203f411f83df0d5a1962928c5fd0b4e18a2514c7bd0f72152429e8a29145e49262c29167a3da1a6a802c04306ed3e461f88dec8d5f1b5437686af1446430c24f835106a60d5c1ee8a031f2228a2357c4ab08ae0d4c5014329865228d491e84bd24a2185c35782e713cd0bfe314825522ce401417f46afa4960ca692887bd0f7212f419486291faa05ec4f3862d1ece28da194c4bd097e49443de87b90c4e43d492985c913ce161451486af059618b451b8fd3065228ba357c61724910ca625f81650f7a1ee4182862721ea494c2e489e70b1225b412f909b0d5e0ca2929c17b248549462fb8a37247617dc51b817b0f7a1ee425f8621015218ac51a826b0b95493e51b924d8c5628d2925c62f146949263168a368ce7112c22c86731ee9491e92192458c520cd4843c333049e421a921c3190151490618c8629049e3e7291fc17b066d48f63158a36a47718b44f35239846e08d41338208a42f485c13c441780e201dc20b4e4f877a393a91bc4d706c613e2906d20d0a0148d63168310a467178c2ed82c28a3b14742f35231851e04fa917c4d9243d3a8e7138ea318c148b611a823704d20822656c15701d632b2187c283061d08560f58214a45714fc54c50738a7e2c1a730d07308fe12245494e0b8b3215d2656c07300510d0603b83409937326c7308cb70422385264dcc9b041a084c6564c9b9936083c7055229813e029413a52278492081290bc249049e15d2817d217205d48961248200a44707ac17952218072018a90fc58509f548760c28206a4330cb486d52178b0a13545d891fe8daf2df436b8b8a86830d04014521587d6135c1a084fea41f09bc11b520d86ee135c27d520b84de08c419b920784a608221a6c34d07cd481608682c4a40730e474181c71c7d480612b81b4a3ff13542c28f3d0af206148ef5145a42245145b1519f8c02467c2f34f498e22157a612cc2517f63d246fd51eb858a479e07285e6a3cb0e841dd8c34a3c313ec2f1829ca3bf15e42ce8200a3b713ec26b84d9239b03ac01451cb85d20a728e0c287051200a28cfc28d238130968cf8c24a3830a3c01451b984b206d28d8ce791d920bbc6d8519f83a606f460448db91d2236a8cecc3b1d0a071c720518181da00a2612ce331e9230928bed17d059a0b64451517d93d60b4c45f507fa0fe078c0ef81cd180d037606e80df0bcd2d4e5a98e33039e30928bbc7f70a7e1fba042c08502ad354e81a80a9010a36025a9c1c903c23022459c5830e610c4e18980a8891722cc6a9848b08fa22d2459caaf1522121445948db91b62aea474cb5308fe2d4c24688b491bb237423f848d11d1354e4578481152505de0f3847b1aa605da8bac24904f1354e0bc8d71062a0cdc7eb82491aa544462fb82e70c2d23be888847f091a23ba882c48711c92d4e55784871165237646e848716a5102e882840a8fbf1f7c8ba848b09022c324d2cb73121212045c648db958e120445f41779fca05da154d015082905de0f381770551223e244848f11b52236446847f091a223a446c9a5090e2232888cb59090e238a0bbc0f308f605dc8885151a2a2122423f8b08a2a32bf42418b58a22318ac3168a9d158a11f455c50739522120c5574177850a12b421984c902ee053417e914f20e60c02882d10511de11f4466510589161204584440b96b2238c2428afc855312b430f828522a203cc0f3847b22ee13242058157055244423efcb5d11ce121458042a9a20a0aa48cf862f0fbd45de14280f322ee17dc0a691b0a2ef454407981e72223486c888917591a211f44795151a1da454445f862f121145964d889b70902224a8a8c1e701e643b4888d21b09022e343178ac6a20b45d48c0920293ff27fc37d50ab9526276c07f88aea0ef279c45d80ff1585320e2678c828f1f12dc3c7502d8c564442810c5dd08dd354e6a984ad23fe484a80ec44320ed2a86267855c83cf03cc0f34a0b862a0bea4ddc5331755205e21e83d88daf0f8c59e4311896e205a0f3caa114162a8418886d703ce2ce43158b89146a26ec48246d79542282c36b4b2d8e6e183a505c179095a2cb42ef8a0b0c3d1b5e1428aa11e8e0c5417d8179066e0924101801903d204ac8b281e70c5635c4256861f0b2245f48ff86d71c3a152c8ed46d794262d845ad86d711c93d6e2268b5a9c3b112c2248b7a9aa700641014b2d9ae205e418a82fb066e09ac10180191e852a861428aa0954b03fc69c4aa1965a079c3168fe522ca2a845528acb1552279c1ac85ef21861b6c39f8e1d05ae22ea552cfe522ca2a942258f5b13ba17bc2a591e30e6e183c16b88b0954b3f9455283590a96346c8a44aa19fca2ac455b8aa113be17bc8f38d530e6e38762a5860e9aa70f8c3768713204207a41808aaf025642aa596cb2d03cd261e316862b130d2cb6315862d167645945968acd13d2112c2a58d5323ca183a6a9c2d71179346e225844915792ce63158b6e965b18ac3168ab88f5f0d643d74a0b862a0cdc2df862883cf0a140f349ff889a) (ReplayFast.packedGroup 6 0x124c08f87ba8d630454616449397fe04545e04455a0c611540b2849289e300841bc4493895211ac26482b5066e0ce4617840508ce010c249858506f200847fb4493985e10140218445013e1894249802501ba13c41bc449380860a5c1a285e7207a0de2248c315027d11565de8323056202bc0b9867d1f2e0b1c0b284a908d613246318069072a0da41e1901508aa0c8c0b9867d0d620e5424881650952412435b86790992220c6b8875f0ed21d9c47d8ef9047231642a584928ebf35c422a83950922059425484c917ca1d843af8ef9047231642a8849298b32f4c6288c5902b610843274be58a8614bc2498c5120623162441c8830a8e2212248cbd518c212446294bbd8952059423583cd099119060c88200880310046cc42b1977a0c5415843a583223cda158c4a902ca11ac0a0813b1f320ac41ca8c6302862ef415a83391f9219041d28be08c830e946c88641038e3e2c6c14be3a0162f8c0888ce6977b05942548f9905620e5415a83368f73057467043a58f720e9c1d28be48f732f8c1d48db08c832f846ba81d31b210ad630f84051d410ac67cc81430282318c0b28323095211542359063080a03bc1588335066e0b847f680d11d420f0c15a810b208e02bc3dc8e1b177a338480a815d0c810ad609d8f5f1fae029c10f8278856303bc7cc906308d6318c15882b49d433fb43abc0d108890ad6617840502ca010c0a18323056a043482387571f6e3f9c2c6862506723f3c1bc42b582820c5409d42b188d603bc7cc9063080a05046318455087e0f0c7508165028602bc1919081056a1ee470d8bbd023e40541588492856b014415a810b0c360ce42848fe7045220ac03e87a2a103050c08683230f72386c674860d19be0cac8404e1b815e045470d5081977a33a40f08cdc892311c42484e1b9c3619f47cb86b1202a12442388be0a08f402c3dc5031867a10841c350158056016a805c11f022a2ef23dcc0af17c6339c015815b02221ee40b84ff79fda110c92183369f7b17bc2f689f09f6f230403e888a9f330594254846b09913dce2c48587133601f45794ded801e37b27b2c28105e93d7e7db8fd69d430c648054c6382ca12a401c8c630196132424a80629c17236459e80ff140d37b601283788cb7056c32d810098c705942548c629bc7017c2644ddd9fee3612631c03900be01841e784c884a3062c12881b2945343bc511c03701463c5a48dc57f123522362c482308d8709640dc431386263f5c7db83328d13167c29141298252117a32cc88d22c9194626d85248a130b847fd43e5808a0d020f8cf5f0941020e28785091d6101be19e8421009a01bc0af86590ca21b0c344864707ca07c409880829437161c2c78276940702f47de49d5831a06da4b6c421067a0e12102c3c31f91064e1028201032615ca48dc4d50ae9227e2cd85c68f7b166c2ba46bf8daa1afa3ddc1111a051abe1538ea08ae3136c35744738ae20faa0b4c44908e502d605a81690f733e6402d47b785020c1c15546e58b1209bc2e346e188c2179a357c58320611ab61f4858722764052349c51f2371104e2be8e0a8823162c823419d8b1a0672194c02721010aa6024869280070124001414b8826187420840fd8652052c51b80fd0f7a1ee4316862b13ce28d418a8f4481fb0ca407e8a23029628dc4ea82a9142212a42648a1b08f612544fc86ad0dde1134250813101e6246a356c5ed0f7a1ee439c862d0c56279c51a8a290c1e0b2c8fd42a99446286c0a58a372476112444f814b146e123422c814b146e275419487bd0f721b4c7ac84a1025604c448d82a9066e3d0c92642a9865212b40ab814b146e03f43de87b90c4e490c061862b0b9628d20a5c14b2346279a0a5c89f0552246c0b3814a85531ab43728497142203f419487b71446126c4fc8a1b089211ec35786e11ee628bc3de87b901520aa45018f330da63d64250812b0c3e055c317803b04fa28d42cf85ca8553021c154414b8d5a1b9424b8a1101fa0ca43db8a231436112424d847b08b21b4c36e8f590cee127c0a580790f760aa6154858724951eee50889f914060d4c1f9807d1bba25b482b83748f6f1ab425a86e48dd3010c79780f68dcb03f444f83290f7a1ee426484a9095a12ac5118a111236280c50d80a9089a120422c86d30dba3d6433b84a1093e04ac09889d50dca279c0b38ded07e6052a372c315066e09b47a346ad8bee03f444f83291446286c3728627049e1ba426484ad05fe275419b86ad13cd1ba637285a7145e286c511844d01fa11ec24d849713f2284435786e11ee51b9650d8a23089a028c2fb80fd113e0ca43de87b91ed6490c18e825713ce275435684c908f6126c24b89f914221abc3708f73145e1b06293852509ba0e32356c4a9095a284448d8481077f059c33940fd81fa280c21b8a350dd20efc2fb889f01fa280c21989f91436121421c87bd0f72490c31484bb0152169c517839100ca0e0c02c8c50877f03f45018437249d03f63de87b901fa110c21e8fd5077d03f607e8a350d5a28d450d83ef084e227c4fc8445090a18ac0518a370b521b9424b8a1106a63ccc36c86c10aa601641e046e5946a18ac7e98a368d5b43b491e43bf81fa12ec4fc8329113e286c24286ad146e28a42f68427021e1edc34d8a2f0722288c1c1844d1bc6352c23981110dca1b041df47b78886)))) (q (q (ReplayFast.packedGroup 6 0x2ca04ec7a510f501be037809d1f1202c209acc290a16301a058c0a50f920c8204ec0b300f7029400f81b30bfa3842037c0b31f4e01dc038806700ea01cc186884f085a1d243e288770ff245e47fc87dd0a0e0c1c5ef8c1d176a30fc6138bcb03da07ac0f780b108420cf40af80d700de027431883e30cda01ec09a45339f121f72216c0b3014a007c2fb842d09a63fda216cf671ed63e9c052842c8a0f01d40398c1f187a2f82216c5a90b0a12ec2e6430d80e201d48bc85770b1a08ca120c0a50aee0c82059c84f016506ee03a80730636452a059c0b30f6606ec2fd8fce837717fc42f88710a9a44a4407413397f22fd2059c7b3102e029400f81bb00ee01d40598133180a303c3e08c1708420cf428382450b2e217c435871d1fe21adc4368545070d04ce03b801d00ea142c42f87b50266042c2a6876501fe2f145e78bd70482108419e855b0b2e1aec83741338a162112059c1330a16217c422850b0f6a01dc038801d021615343b280ff175e2f3c210833d070e1adc3668547039221b45e38c7d201a2f4405983f3085904ce052801f0376007409987b5108a042c5e180ff0ec904ce052801f037604cc7fc8bc28267029400f81bb00ee303c2108071176601cc5ed8075180a013406b8627181604cc2388c13097612f46088be90166050c3e5413380ea30140398bdb18160bbc121815f01ae01dc607842100e22ecc026809f00ce14cc1ca896d0d6a1ae435b866b0d56194c099830d015e0504191817d17d114ce402853310811f06602855b182d1ece62a869b014a027c0398bcd1ed20b9c17190db04f61f0443187ed0f661f4c1318307184d1f0600e810b0a8e1fd43e0876b0fb20c1c5e580ff10912f365e6886698ab31547b4867f90ce2f342a6867f103140063fc862f10f53e2603a8073209921ce3cf887303d61f6262ac0a5003e3e24626c6270a4d2f362a3887a977b17f426d8bbc902f205c5e685fd189a189c62a4c3d85de30f27fbc1b30a5131560398be100ea307c00a8021001a30f48b982ef0fb9313603a8c1f00ee313462a85230ab6136c43b4fab8c4e148a606c07700e2216c1f1882b08663c6a5e6c5f90c2a0b8c2fc80a500ea007c03981b30a52178c5e683010ce92f36052801f036630340398be100ea307c00e830102160c845e68c3d05de3eaa40bc8171f9e14d47b480a5003e06d460681ad05c61eca7e7c53510cd30d61f1885a8cff0084006843d0efa0f6433f83d4902f21c461a885f0a9a151c407881710d930d6052801d003e06d460681cd021a21143b28c35179a03fc30891c70f693f1e2c591309f8b162c27c4fb78bfa454a7d3c07500ee3f620d2c58d06e606927ccc2350186023a7afcf1f008234727a5c62b15893a861ac8c84817f031c05f4e1b8c5622f2707c31f015136463e885768e1b063c3864d8f899a360e7a584e891d72bfc3158b00880f101c80b45d5891a23aa2b0c4410b99129e6ba83e30ac217542534d7587c647e268ec1fb03fe06a2288c5f30a21338636190e70b8d318e17383151ed6421c8b74c598b4615d2617c52d17ca0adc2f34be584ae362a5f1c0dd00512f0616291eb02191eee0c687ba977b168c291488380223e9a3ddc257056e06ca3dbc03b01291dfe143829c8ee716340d190a889f7163427d47618bfa168c29246b1835a0a0415546878d0e3f1460046878d0e071c0e08e168d0f380c0e98e388cff0df424a83788cf7107420f8e928c97087c13b463f8896133c1ac84e907c618fa322c44d2159104e26d84128c27162c2804491886e400222ac599202510065c3890309022db217cc06d00d6363a158c2570365074612a820882ff17cc0d687b682df05fc0e8816f1d0a06f472041d183a207540e18e3283a3383c0e48dfa82ff05fc0ef81d9039a37e20bfc16f037e074471c416f9c2e380c0e28e1881db125c30940618026018204cc0ed013104f626686ea81db14fc2a58551173d026604c8ba70a762e8204cc5350a8e2eaa03fc54d174d016e3bf80a8805b00b402d402f864612a40578c63056211ac16384550ee20264076861f027a124c017832b0d623f1c32581d303aa19fc0b7815b17a900be0578c6308d60b1c22a84a90562026407681650c3e100409e8493005e13242028d7100860c8c19b82b51fda0d6c1b482f902fe082c03f864b0cfe05bc0ae815b179505fe068859102fe09e217cc1110ee505fe053824f04924604271857a827b0594264840500f2055c27b8491066e08a4803411f838e344204ccc6308d60b1c22a877105620c8c33d820b0ec202bc017807f0c8a192c343867f02de02640ae815902b62f8c06d813b05d605fc09e811f1a3a0be469f413d979604f45e2467b98c611ac16384550ee219ec3b047718ee21eec08a811318711eee3b88bc902422f4a3b8c11f023a044469c467b8cf612a40b2846b09920ad41918c63056211ac0b284a909920b1c22a867b005e1dc410880d120921eec088811522ea30823ddc77322ea2f123b9c11f03b6356a3b8c0af0ee21dcc03f8fe70c9619fc0b7815d02b62f2c08f8d3e8cf71154163846b18c61ac433d87bb0926074c0ea8bd48f7705943b3c29b067119ee0578c6308d60b1c22a82b10646056c0888115022605bc61c867b0c8e3f1c3b0c29b09251ac6358811f022234a2358c6b1178d1d7e06d81388927) (q (ReplayFast.packedGroup 6 0x14de349851f004e0e4a299d07b1741041e0ad8471020d142e009838e8a0f01141be44af952e076e3168b1e83b3166432840079f1a000c00383848387070c70c8e41038230ea0e1c1d9039e070c5fd41d99bf6076c60441d783ae380c0f18bf483af075c0ec8c1488f341fc5a9919c83ab07546d981cf17cd10b667c8ddb1b7907560ed81c317d104ce225903b093d011e34381d5008e04ca1e1c0cb00c9075634381d503b6070c60342eb87460e5c62542e5875a3b8a0f7cbb106e907b62be8f670b3612ec2e241bb89a242ba02dc58509a6167c2fe805b0a4504a6257878c80ef17842ee8688802b112423f8458801301dc1758015037607b4094800900e20074006807303de215c2a785371012214c854919519ae0da407b4015802a01de0f680091f1215443ec401583da04a400a80710042003400f807705ca0f0c3c241ef83761d3c0f6829b03dd01de17581bb1f4e07b4004801d001a050407b874f061218ac3cf887300ee209a184c58b061106ee0dd81ed83da00340948071003e005401083c3895a32b20f6c0090efa0f0c7c48c7d0c5a11e421681ed095f12bc3bc41ed801a007c0f681a90a1112be3f887eb0fc6105c3e3447980121f442a587ec885b00242a5879a882f07ac03b43c39ae60dde2c2906280ef01dc038807500e601f46558c8107c604c43eb430d892a4122185c36920ba2f72184c4af06de105a0ddc2e50376218a172c62b0011054e03880751fd104a604f815302fa12b41728791013e054c0be80f305ca1df40b28009004200341be862d0c12181c3a987e70fda1f8c2a483590fc204a421e8057097a0f6a172c15300120726316862b0fe9054e0f68153039214241708f890c3e42642c281ee82a700740068153214107be7d3809f001a3c5c0528279001201d42a8876b10e60b7c60d81e11cb107260e4800883db3e243bb41c98fa21d3c0dd855110c506ee2a58008825f0b8418b82c2825b0f8c8de849e81f7161c896404b814a027c865861e80130024010804b071a1d741c9404b801203ec025812d0f463e243be882b00ea104c43b87dd03d6216c1f1805b0b0a213432291ef10cd04b602580fb0012162402dc0210b3e171421e838c809703ec2818009070201dc03a807310f6016c800832320d235c43ee878703921e8c0f6887721d20c5c0dd812d0b26147c42d884d105604bc0988645089a36346cf8d851aea1bbc02585cf0dc611e20f6c5830fa9072602d900101f600246b8878700ea41a43ee8077004201cc87485930b46216c1c6884d10ee04c422681eb1b1a12842538c0d0de220ac2c587172386219a0ddc00900ee01c4255858f20123c6c1e1812c826b163c783405b81f6016c2d180b280b700240528015013e008400e8877071a213408590011ae21e1c42d8135060a45e402d8577025e06ea09acd710f0e11343e28135062a1f742bb81311eca4094097cc0d07c604ba0ddc7c500ee01cc3ee8675026237746714135814a005404f807322f2016c3ee86750262365c0e68d7e825f163c415412d8aa6206207dc00900420e4a059c07700ea3672058c5df0bc6148a04ec21503d63d24345407b9b9a0444697406f8752387a004c06f001217ec7b48015013e029402d807b0536029404f807100ea3fac023407b85ca01ec3a54047839e07840ed8df8801300246b8809d10ee01bc0e78047014a005404f807700e2019c03a80730ff202c402d87c51f121f747fc8321060e38b46bf8ca31c8a342c72181ef03da02b4015815f01ae10843c140b18ff2002404e887700de07840e78047014a027c03b807100ce01d400f80730162452c3ee80b304ea1e8c0f58e291cbe39746538e5b036a0ea4210833d015a0c2c18485031f1d02ce05280b28163002403781cf03c2078c04e8877014a06ec3ee80b10167027c863807100ea08cc2c68589179902c6052809f00ea09d43d181eb1c520acc72c4009801214ca03dc31522f1002604e887700de078c0ed81e1039e015c052800d00ea007c00481b5036602c426990b30b2602cc07d87a303d60854345869d0e22157c2eb850905c20bcc72c830500f503ee010800d0b1a187c27c84ab09520ddc78584b507b102ce3a780a5013e01d413a87a303d6381414d8e58816301bc02b867e813b01d47d388670a6a151c438841310f500263c3806f013a02c4059800900ea0a6c6fb40b380ee1aa2058c29b1bf900260f587a300de01c41d488190012327c64982291819002619e842103de07ac0f6804700ce007403980ad005602c461a871f010219247cb8009202a03ec0868cd8816304b40978630813b011c03b807100ce01d40398e3d194235f471d8e2b015a00ac096812f08420cf40f681ef0c6101be04f800d1e2e02cc03780b1061a02742fd88710a8220647d38877003e02940da8077026a43e40e4882b186a303a04ec0b100de17ec04e430d80de17ec059809f014a01bc058830d085a1d3c13a442d816221c40598fa710ee007c05281b500de027c006807500e644943e887dd0f4607ac78b842c861b029404f827b05ca0272058c06f0166029404f90b301620c343a78278861b02cc037859f216502c62cf884f1f4e01d40dd874f0bf621dc43d87dd0f4609840f58c1880f7118c19a406f816601ec03780b1061910b660f850b18090c36052809f04ea3e243e440b18e9e) (ReplayFast.packedGroup 6 0xf1c6a6829b00be355c0af8a29079e060c027804d083a288c03381218c024222033c32502ba0c1405c8d5b246634ec06e8121180e05c4033823d0cf1057e1e38f771bca017c6f7841d079e37cc01b8183009e3ca45148f170066372414f809f014602ac648908900d2180460380d5051e036406d80df19f235a428e847102be37d411f8742980f0a64336434b8c0242cc269834b113530162338f1c97f713442ca812c97f341142fb8ef70bcd1ee6247848311e1058e22185c882c305840af815b02c6359a0b0c7b902b2058467847b98f7233525f1cbe319f605646754be382be056c6b5472583f61c92504c47f2209227629891489137013c01a8be281073b140418e408cff1eb45c646538ca619fc451847f113919fe240848d143d194e44d8a09090e285211dc41f0cfd01b6036823b0ca52fd619992530671105618b82e1248900fe25584370b9a1054061803e8433097c0cc821897e30d6488e8778881f177c2f18524807f105401f840e97d71134098884483f307e40ca4be9863e4942296c7ed0a592f9e0988bcc97c32f345efd09702fd2f6e2d1901289e30034278424b836a423c125822e97af152c2aa8a9697a304c422581f183e23d925e7c05507b248223a9c55112590ece3a98257076502be0578080979b0c1c7b245b1979a37142d88df0979b16ec2d78dca8487091c1218e2a8d03177c2f286809797178c2ef85e50322409c0e88524978f168c3214639889a18e20b5c15902d521c626d887084b7033c12d40038176000a083c115020d012e173804a85d70e84175412f8bfe04ba501cf8918c505fe166817e89cf107c501417789ce05da0f3c4e703cd1d263a4869a843b08748bd4bc580e23eca248c58709211d8626d8760815b02b480a488d84de22323dec57d0f792f0e2c4920e8a9305442a44bbf829a1d7a5dac57f1fe511562be8454880f0314203432980420ca217fc31d05fd2ece2c4920a96a715f48ef47df8b1248b23a4cf4f23d9153e2a787de89330da424c465180823dc20b5c0af02d508e60db81b5053e08e415443b98956132219dc39b06750ece2ee90de874f0ecc32883a7073e0e6462343b38e920ee41d983ab189d0ee676583b918851d263a48ecc967f414475649bb84ae06e2439c4cd0a6211fc439496d8fce1a6a4a1c2cf060e2352358c5f30d6115862c285609223167c874487390e63cc23a0c3db0e820f62487c1b1032923561408f6c918b12b4833903e81c317fc8af828b06360382447c4ad1ea521ee2438aa490e7427436c482386b2112441147498e923b8a03dc07b186121c62d190130af6160c709486d8bfe4812435c4db09be0822433c43d0939218e1b38ff48a9f153c241888e8a9f153c243848d15e9153e461847f1189084e109854f18d9217e0d680ff055d215e29d91be90a70b1c003c2c3058a095c003484f85c63fea30bc2e70c2d19be0988167060e3dd43378f648c2f0a742ef86168d5315fc22784511e12119c354484587c647f42ae484182623d92107c317041d209e2c08f06902f0c5492247298afe1aa20e1c2810e5106fe0e181be8f37476457f83551669124e0298051009e21943d0876d0332124c3cd45bf8b7e187a146c5e3051e0a344128ff4900b13342f885d88c270d9c30947f9988e0fcc62247f58f12350a109c0790a9e33f41098d168fdb0d2c1c647eb8022008c07b47e784ae0c823f1c0a302f91f660118027230e3f1c1bd47d787ee0fd474a47d581e203ac86647d380863f6a060c0c101251f2e1f6814a8f8f166c87447b58076055a3d9c1eb22fd1c361ac910a8a231ac438685108d47157c35182f28f4b160c30f430f85060c3c8aa47198076447a2a4c0c10a7b00ec047424f86960e3a0ebc24f0492190a0e1c1c3039a075a29cc7190a721e942a4853d173d1e9629c87a5174d06fe0e181d7039606fc60047a589ce14e44dd479b8f361e945f581c11b751e960e981bd17d11e6e6da8be7038e36ca31bc33b084a18da007c023001e06a210cc21909d51e3681c84fc8f0b161c77f47838b3618a23bec58904de17322cec59d01511de61ac84e88eef134c8cc42c180821422107c2830a120b84199833505820104231420d841e32e464e820d195d1dc621984188ecb0a2c91847538bba1794161474b84de0cca3a4c651075e3142397c5890b1e11121fcc3e307f21912091c771024507fe2bf81ff104a3fca38fc47f22351c760f58e78813b1654268809c807b030c01e80911e0e089a108ccdf028631c2107c20f1cc6084470b420f8426083c7064719921e41f44888b2a8d27060c336418d888a1a4c7894007831a06d2001c41d02b604541cf8471000600140034003822a0e7c0ad847100051c4601b80628d5710741cb872e8d53135427f46938956111211bc583046d1a2e1278fbe8d130ffc30f45218a3214842f3451d8a2e1472343c50f070d0e1606483d48007000c1c246818322082219ec33d070d19fe2da8f2081c7038c8f340c9809e0324054423d82ba08f4327466d868a1a0205ec0bd0b7610ba335c5ff063618a42cd87188ca3194462483a31db119461cb839d18b9192614e8631808203da2e7c8d512862cfc5988aa7077e29620f0c1e103a6389a091c12317e2375c08b8cf682472efc08c812319dd153e2a78211041a31ba2a7cc69041e33fa19dc33b20dd))) (q (q (ReplayFast.packedGroup 6 0x2f3a099c4a9061902160ba808482430c548bc8816820304045d0854d164904062a08535163d02f605e8c5f217e3b9206ace310396308a058c5e30bbe179429491a90161032e2b9857904aa190205ed0b105d6314a040d159174a445c5d6407f8d220852035c06b0a96434c2aa8b1c80d701ac03f8b2a80d7151c869405f87360b9202ecbb51a39013676e8ee7072e3ba2024c049153a18ac54f40498c5a18bc595403780021c42018c2631d0900160e4900080072b5c3178ba6800300dc78b80cb0006000402f83d2800700dc0c180011eee28a478b80a321120a6414d83cb1e52180400280f905860484782820b0a0602ac04f829f00660f441ca804f0006013405e80310b26148c26e90cd0faa0fac06a8159009201740ad806b0c9a198c08081131cfa400c658406b883e1af4368842f0b5e3a448188e9680bb370c64580811b7d012620f823f0b6a017436686cf0d92197c31a8265009205740ef82d91f0e35a2024c04900d6056c0998dd280d7406c327806b1b3505660248159047e057c6ea8eb51d4e32fc0ad8423201d057e0ae81df1bdd057619381130cb505666e28e811b2a3a2c65a81130fae050c43f41339b9e32340408dd4817b180402784db0e4a02f444d4031800a03e40c18001006e3c5c0519089053628a4300804d1eee0a641e58f290586048478280330006082c04f829f07a20e5402780310a2e226c18d80bd9aa60ca2018c50301f2148c5f184dd219a0fac06a8133017a36947498ed11bce3acc0188cc8817b108481886b50d721adc32386610d9a040405e811302b23aaa05ecdf11b9602f46fa41599d0e4044662413381f22f8c74c8ed71bd6332c75c8dad00630c9c089803102863f72090c09f0c4e0d2a08dcba316fe2e4c3228b44822b2e8c5c98b6523122d12084c3e32281041e7b78131100d041612f8263138d0206018841b07e610ac7ca808081af0f8c09940bb8f021c0439e90b4817348048dc8d92815f1134558409b813628b416d89e281370b541668ad680e728e45718307151900161638a29006e3c5c05190890c02471c14d800480d31e243fa806918e90016002804d94520a0c51480371e2e028c8448601013e013c161804d01b64332026c0371e2e28a405190890c02027c0c1889b07163eaa002ca29006e3c5c05190890c02027c0198fc10306013c00285170506147477980dd1ea203da002c05f000a28a401b8f1701464224300800121663c14105804d09ba148a034c3f71a9d013651480371e2e028c8448601019602ac04f80331e523f040c1889b09b6351c6ab8d2b18f633e46748d5f1a9a01a40188159083e08fc8814005945200dc78b80a32112180406580ab013e00cc7948fc100020e54027805f0a46001426d84dd219a01a4075804c80d30fbc3c483eb1a860fdc63a405f945200dc78b80a32112180404f81830a320e2c44d404d945200dc78b80a32112180406580ab00663ca47e08001072a42cc29184db09ba001402f87cb07d6013202fcf291f820ce2002cc7700d20012026c5cb013601cc21586cd0d6e01342dd806711ae059c4a2404d9a5a349419d8d22800b33d46ac8d271a9233946a2823f009a056431b40038b1e1dc2000c395006e013c02f83c7079e00140048fc11e5228a478b8033014602ac844860105061a4c00080d901ba036c26985171e0a0a6c2e5820b01d603bc30c881d07de163c119886b224a000c67a8d271aaa02e469b40038136000c6738d5d1a9634a40358159047e013411d40038006236a04dcced03be33ba001c0030b760c9c2188c71042226cc36540039a5a31bc66e8d210b5e050c306895e800328a40028283078e0f3c1ca80f9145200dc78b80a321121804281829f00663ca47e0800900be013c34980d501ba036c26985171e0a0a6c2e5820b01de186440e858f046621ac8928001013602bc05d841f0cf6000c7598de7064e019a057c41d084a3a6c7758ebf017237c2000c3ef01ae000423881af0d7219840838109020a046c6b240018002371c0ef8dd6800301240ad81150226040432e86630c8e1af43688387000202bc6668cd309ce32da08acec31d06330475d823f00d208ea06bc3ef015602ec21586cd0cbe035c75781df1d1d035e06b8dd103be370206bc15b022a040205dcde11d1a3b8c75680b9864e236a039c41d083e106c77040038b6216ec2d78e9f0b7616bc69680031d25019e56a854b15c5017620f8fb0800b0f3c1e3805f02be01740338073000a3ba4772847101b636bc0198ccf028603ac440407382260454036c29b1d81001603380db01aa057c02e815b14520a7c1e783c7072a040432f867d000a368c0b58033198d001606a815b053e040433186bd0176037c06d828f030610740398503035e0e1c238800500da14747768f29047e3a72039d08f05f208e2033ca29006e019c78b406d82b6107400182a901ae36c2033c183009e027c0518121180d01765148183009e019c036805d01b20af404f8c0680db3ca469540679452057c1e3805f072a00dc0c1804f0172019c0ae8d571a9a350420e804d1f16480415d82b71a76140c193806d01b6037c67481810a3a01ac0ac8f051abe082c11f865680db013405c83e50cda35440398075067a33a468f86b702b201b20aec04f02b9019e514804f00ce057602e80d905720af404f869280cf) (ReplayFast.packedGroup 6 0x430a17cc44b05f23d9c23d90c30db21b4c38086df02ba002c58388cb101e17dc20a89f70bea3ce217cc1730c5e2a648e98fee85df2c7431791a3152d091612382a90f620dd414f853904ca23ac2ac844b06b239c46d08ed507be0adc17782f11d8e189c2bd8edf099613841228d83071e3b3c28682f920610ade1ac8a55149e21cc5244247856e091c7b583118ad2187a123c2a9056e1e9414f8247061b17f462b424786ea14e413288eb1c2615641ac8ec71daa39341ef83e1048e187c2b48edf07223b3c287868705f31aec2cb42ed94a62cac59182ed0bd6363a175c62b14a90b9658a862f15290b4657f862f15210b362f884cd0e890af658e82bb8c5e2a5a15cca530c5e28ea15bc2530c3e160c312864085532bcc3158af0853f2c54147c62b162d099658f862b163908fe3168924847b2c043d78b1e8477002c28d42118b4615c20ddc5a50c5105d627083e682e714ec2a38b1882db15f444f416b8b16106208fc5870831047619790c88227002c07891cc81c7038c46882cf13f9038e16882dd1131029e071810c81431fe45db409797aa047467c4091822e044c5f9407b834616348f040558e5e09e2029c58b1dfd014607f8068809f12345f8401b82e6025c0b6400b80160b2c03d8f691c12006c02787c2803701ec00582cb1c120b5400d404f85a61db200dc2df0e990066224845a802f13348d3400b82ea005c25b80550c56204c401805102d61eac00c800b10f61d52005c175002e015431584b7102600640b587ab0eaa12dc3c287fb10060284028801b001603fc24e84a920c6407c8389055012234c469a83f518e1006625b87850ff605ac3d58803014e0284028801b001600643aa848701fe013c24e84a920c61e4480f905920e241543c781a90122080c0348fed0425013e03d805300a2013c6888bd3035a047c406832b0d3501560ba80170c5601ec05380a100a601440278055108e06ec25484950ed2121c30f816b0f7e03fc6888bd31a72047c84a8bec82d705ac03d41bb82ea005c02a862b00f606ec0b587be837701540ba80170c561da4423883701fe2cec224847f0479040e30787370daa3dba02ac175002e3d3c1088103026606ec02a853f10a1015621e804f00aa0f541a88f4f089a14fc3b188330a96020c42e86d321f216147ac88210b8a166c8568868837705d400b843d009e01541ea83511e9e084408185ed026608ec30787370dfa1b543898f31106620bc7f7883121f2161440d85c50b26166c0dd8834820704cc11d843d00aa013c4168843107e17ac1ea8351218614fc081423b84761d6c23f8758842310f402a804f097a0f620bac2110c361d540ba87ff096e200c22484811fc21a0c3d5423d8f9a429a108c2e700f505d603d8159892e444200bc311002e12540ac4171850a282a0acc17106a20c4402a804f02b210f41ea4159802e0c44425876d02e220ec0ac84b502ea429c36c870b10f221bc03d80a70c3e15fc2d4887521d2215c3e1417586a20154027886506b220a421983d482e320ec00b847b02b221bc4258f310db21c0411e882902e208444324171862205644378017107611ec4258f310db21c0411e88290e2e05c421e858502e905c641d801708f60564437884b1e621b6438b86d3089217c403d80a7003221e425a861f0afe163443a82030f4213448bf863303d609fc0b8423d895608e47e58864847314d47f74211899a14d43bc41758b8a164c2cd887509a215741f1885882e3282c3ed4017802e212a041c4811e61005e0ac831100f6020c00b81790eda01ec41d8051009e1eb409182e10f85020e43780830ed905ae1708e08810712a442c844d00a2013c041843d086612fc43c882902462fec43a80a70142187c14d857f0b0609e4249415986220154027817107b20c440b8816b086620a4213887500aa013c1eb835102b2212a0b8c4bb06223d3c43c84951076212c23d816b10ea17f42248055009e39ac1ea886506a2151c8a4411f80a6014408f8d2880f701ec05380a100a6013c0b8827502e9005e00b800b01ed05c60b88589002e002c831873101ed05d614d804682e3014c02780a7014209ec023829b00f505661fc88588107015402783d880f7020c316807b1ed2020c0ac821080f73da4041807b0c5a1db203dc0830c5a3da411c883b1096429c36c8701002e002c07b84ad00f6065c0b888790f0a41643c8882910ea4364432407b82ea3da404180a700a2013c7fd8f1f0f860c843ed830700f505d67b4817510963da411c8175107608f407f81590f8508f62408165024a473c332423b891a121c4164239814208e4079817c847308e4028804f092a048a11cc0831ed248d40ac80830c5a3da40418211859a1f0a0bac62d010505c6317808282b317fc73d40838106056405380a100a6013c13d84788107020c7a787ee8107140c0b8860322ee05640ba817101060b7c3a841df86b221ca041c05500a6020a0bac15900a601440ba87a70c4e0afa0bac17102b2014c37f41718fee17dc0ac86150fed0566165920902e21fcc0278159087a2f3a0acc2cb241205c43f98f4f0fde11ec3f481750be2056424a87f70fca183c0d7c7370daa00520bac1710fe63d3c165815922ed05c616592090c5643b43fb416b80aa014c26d85a32211057e0e98c1282bb133429784e882b3482421e804f0936)) (q (ReplayFast.packedGroup 6 0x1124581433b8b3e43a419d8afd160227bc1f184cf050217bc17a8ffc8677167c225833b16520f8c24f86f10dca1c5c19e433b8a960cea1c3c2810bde1be219dc00b0d360c642cf863f1022408c8a8902b235e06644cb42f989b61154793833b07cd0aae0ae82ab15ee2c5c5978b1110e62c0a155c15d05560be457e8b0115f614c42f5838721d227bc14082f5099e0f8c37c87270e2a1c042b18d6d20ca07a44c6819711190e1e57e84cf0b260bd409642f988960be45948b25099e18fc1c385930a0a43a437289fd13360a0487b8d6c870f133c09642f98a9618fc1ac8b2110e62c22155c2ab05ea1f1c4f7828116022bec29884cd2306166c393870120ca1b940cc898c85571f1c1ac844b05562c944fe84cd050217cc0808d8285571f1c2be859b0a96112c1ac82ab13ee0a042f78d83099615cc1ee8b070e3e1b4c7ac8eee85570d6426685eb10e6360c14089f082bb2c3c57c8b1f08960be458d83e307362c642fe859f0d3643a40ae830513ea127c14085ef0dde1ce434c86f909960e1c29281ab0c120aaa1c3c5ef070d0e6e1f1844b163e13442f5812d0b2643a44fa82810e4e1c5c2b181eb0dca264a1c3c60f05ae232217cc59b0f8e0be42fe84db08aa1a6c1f38f2706320cee013913e85f32c7c58c853f16321f1c4fa8af90b3605742be8ce10b8a06b48608e5485db0bb458b862d15290bb60738085095e0bb4192844b05f20cec54d87e107c6127c37887490e2e16246b689788677112c19d83e30c5a127c40c86f10e921c5c2c4833d9ada266a17cc44b06b20be454f8a9b1532398444e42f985f20cf2178c4cf07c6112c1ac810922361e6436c82f122250cf631f833b8c5a2ca2176c2ed064b2c043168a9085db02142cd82ed0bfa136c22a869b06233c9c1a68c2e85db12bc1ac82ed153e2a644398a9285db0bb417cc62d02010bbe005857d0b3617140b68c7d0ae63f9c2ed878285db0d643168b251fde1c0c36d854f218505760ae8b1e8553002c7f38d9282bb11fc58240e7810a29345238a4b14aa0d6422580e714a20f8c1768f5c81cf291c22582ed21861b4c7ac8a4910e6293c8f88454810b039c0ae808515d21ff45228ae505f22a3c1548931048e0a3e23d9110848f112c083408581ce0574147808515ee2c5458984cf0a8e44cc5f84085851e039c0ae8247010a133c14f880115fe18bc54882a9126604c417782f5889a2bd2177c8451dfa164c37a8f6b21d21a9c1828f6513dd0a7e1f1829e810b0a3c073824715fa2c9c89e844b0c5e2a6c042880708b90aa600585f70e6216449208d52810b20440958131010a24f2147c0e702ba091c5878af916360d3c54b828f23121bd435382a90b263dac87483051eca27d2154c00b23121bd435385f70896202c42285d705ea0c141739244851f202c09581311272021639880850b21091e5288a4d148e292c52985470c7d05760ae82a8848b002c2ff841482bb23ac073826502ba2c54593806b0c7d0576147800b01ce0dd4132835902ba002404083e307d216dc2dc85ad1da63a243458ed682bb0d6407483e3190a21842d98bd881d318ac5944085801612b430f8179010a1ed466b924304fa0cda073c0e9067a03a40738325079e039e12280e901ce091c1ac82ef162a2c440ae87030db63d9c23d911b16050bbe1238359048a03a4095844b1ece11ec469424785de03a2073c5f709b6039a074c245048e136c2fe80e781d2039c2f34247855223ac1228539025609941888359162a2c8c1238fee86230e1c1ac812b02ba0a3c123c6fb1eb2112c2504245848e091419e42f98c5e2bc2122c24707ca0914123834d05f21e941888f6b1e6e0c9e01191ba848f0adc12342eb85d6294a176ca4708fe292215bcbbd0ec23c9c4384247855223ac1228539048e111c1ba826506b2368402482b716562c8c17685eb099a3b1c6c18317050227ea15bc38702ba1c0c36d845c848f293415b8a46848b091430e8247064e136c5ed8f2707a10c9e123833d048e0c9c12383cb06b20cec1cd8b1486770f2c1ac83e106762c421f0c3cb0a8e091412383cb07c20d641ba8f671b4211ec09890c30db21c040ae84ad12750f9625a8f6687c30d645258a53149e474c0ae43cb85de091a1a7c62f1639091e122861d048e17f426d85a317b618a47938c2e848f0aa412288eb0a720dd413283591b42091c58a8a53026212b449f4247851e0d646d082b7026218ac2568940848b09141ee8f27048e17dc1f3834f0bce09fc1e883cb15d22bc45728aeb15da112c266862f151e187c2b390e913da0f7e8a1849e87a317dc2f385a322321eec7b543cb87960c9a1e7c62f15fd0f2e1ee83cb161e2c545888b2f02ba1c0c36383fb00f21e944c8807d126e18bc6b78a9487970f7414f82ee87372c8c7b3847b21860d2e36c870104710a7e1ac844b1ece11ec7ae4247855209147938bbd048a3c9c14f88eb048e14e41ba844b0696294c5958b23163a1e6c2f584cd1b4239c41788d828697112c123853906ea09941ac8da11d9e39c415b82f106960e1e3158b24869713346c1850d0c3e159c76f42478ad6187a122c247048a0be419ecaf10c5e468c54742f98f621e9417c8b0f15ee2c545888b2f0677057438186db118e020c58142f98f620bbc17c832795fe18bc192d1a315210be61ac82f913322c8c7b3847b133a) (ReplayFast.packedGroup 6 0x161c2558f1322ce25e484d8a9881c3020c0428145152e076c2458a930892116436c8701151e0d6400587e10bee443c14287ed015208e422182d91531020e0b98085028a076c14f878506ea002c2fb8f89221e02a42218785050a1fb416c8083160e2b9c266853506b213a438186db08ba112c5814083801617dc7c4910f0152110c14287ed05b21e1404182e301c1020e0dc810f010623043d689ec81070d6404181ed069d020e3d68083069627da1a7c3590892226446588cd035a14d46868e4908e246b216cc59f21fe17ec89a4173810a05140ed829f1272232416c816702e62c12168c7130e1105ce24090a70dba19a409280f901fe05cc4fa429f853e44cc0f3429f960a431446487ad13ea0b8c33541db828a02140ed8a97153e1e144578a8f06b22a4c4398a990d360c6c3d689da83cf12b4862905903cd076e0ed8145010a1e141ba829f0c5a2344579823d1282059c586849d0a9e208c6ef899b0972407a14fc4ad218a41642a781e6828b05141684173850a17dc18d905a828b051454e8049152e02142a388af053e05cc4bc834f06b22a3c77f858115262a6c85386d90e02207a1a7c34f0db21c043ca417382e63c045474173915e2a5c2a38359069e1b643808173190a2a6a1a7d0a715250a7e0428a970a8e12b41cd8a9309162a3c2248359223646b436c8a9b0e0222cc277819912f1051614f80850c5e233c49f8b0b02ce120485386dd0cd219dc0a282d9025604948af80ff13f505ce1428bf90422132c0b98778853f021402484ad069e0e6c317879b095a0e6c58584490e62233c04184810db21b4c38086df053e16444cc83cf13f617d407f847707022ef484d8b22853f12b41cd829f15e10f3e18d915d0ad23daa14fc8b3164e0a7c58a43cb8016484a1cdcf13104e05da19ec9790c5a266a17cc4cd0be21e5a175d04b16590b9626682810be61d145e642bd82622f82104c5df0bc60a1c3c18f370f79041e10481d104a618a2042c1070f0a021215dc08d00260fb215cd05f1edd08fe21b85870b361712107c23f1281057623d84c8827b160462c412d82623dbc8218f64820f04b48d182d1025a021408382b91ed23c04171813d162a2c7454e899913f6112c0ae8535164e2c8c2c08bdb1fa22ef209ec5470575041e096808505723c0408382e480ff01fc3c0410788960af40838a9d133204f44fd830702ba2c9c2c08f0717a224fa0aec281099e07ac77886a10df217d4585413d889641ac23d88cf027a0efc49f413d85c60a0c783829d0b0205740cb820f164d041e22581070c5e25e4175892502620be454d8bd1060a3dac2d18a93153217d409e42f98502133c0f582f70d421be42fa8a9285d70a04783858115262a6c2fa84cf03d61be4350871505e646842af4107889618bc4ed906b08f60bac083892485d70b8c1418f07053a16040ae81971536083e36c87010f0105768d5906a825b23ac0358049010a0994175812d162e206412289fd0502112c255861f0b022ca42678b0d0a9e17d431986d31edd04b6042804904ca0bac3158b15102a112c12289fb050217bc77f85810b1e2c9c4cc84cf0c661bec40f40e78bfe083a042c0e72346039c042812d15d22b94575844b05f22bbc26785fb02b90cee84d819904be01fe03f870482bb2a3c52285f713da0574576859f12da1b020aec30705020cec2f9815d0ab61d1a19dc2810be6176435186a703d62f344c590c5026224c217cc7fd0bee166c2be878302ea094c0c982f58016408c886419384a6064c1a683a4825b039c042812d15ee291c57c81ed15fa0bd400583e310020be457d91670b12263424f8d771ad90be600584cf07c6200429a849f0dde1bc4373871721361e042b1898d032e07a42c48fb50461057614083de825b002c073808506ea04b41ac81ed06760be44048b1302ba2c447e9916708f616244c8833d1e622c0a19ec6d90e02066486c415d83da0cec17c8b13067a0d641cd89f30a6a05748d642f980160d64225829f10220be45908fd322ce167c34d847b0c3a162486186d31eb2128425d84bd025604c42e5893d049a09d4061815685f3112c1cd89f90a6a0be21cdc4cd050217cc89987988677292c14f8a5085f33fbc38186db2186057623d906a825b002c30185ab161e2934405844b025a140c7e991670d360bb423d858907d22c6c4c98f8107c607ac24f8e771cda1bbc378855709761b8c38b870f160a39cc2b186b30d56422a096c00b149a2c3c225880b1632057458d83e309a204b47b5849f0de21c5c2b18b0503d617c44c98ffd0b123ed414081631c1e27d2096c5930259057658c8b0f02ea07a4847815d0be22c120aec59b0bee1e0c182857d149a112c17c833b02ba0bcc26586a50ae61bcc8f8433b889609fc83582e308f60b1407c8e2f160905d67f881750f790be61828a4d13ea0c84140825302ba132c3de40e7810a039c5748af3148a2b94575844b05f22a3c19d839b0b3e1a6c17690e9060a2bbc4f684cf0bde1be435086e52446262a1cdc33b08962bac5798aed099a17ac39686db002a2b9a19dc7fd050209144f642f98c5a2bca176c69b0b3e17f426d831108a90aae0b682a90b89057637c8ffd0d420f7417981e91fe1039e04280e705da057415585fd0b3e1a6c874831905f20cec5898af7162e2cbc4f984cf050217bc2a58d83067b))))) (q (q (q (ReplayFast.packedGroup 6 0x91456a449f8c3a11ba1c3c0db01ed0bb630c88a485cb161c7d641f1826211340f842dd82f235c429c41758502051e0f580e281db43cc86d40c18b3615f40ba4083810616dc076808301820b740a34265a066166c25f902a828f051c52a8819018203b404184a904ca407c4fe899b050214b44a08b0d09521e1482c8af3165207ac0718b16828f03042dd814685bb0b7418a9179095241647a3834f0b550b7604180ed032716248314147832614b40a382e484cb43a418b8084828f020c07680c10952407c073878520b2051c4f98b030952407c07389911f7a09940f58281118e086416b82dd16221a6c1828f6d212e0bca16ec5310c1e1cdc37e909a84cb12a482c8b12828f407c0738fbd05da09940a3893515ce2c24098871b1ad9051e140844d05ba04c40a38387099e07ac2ec4387919a2c8424382d7099a14c431d42dd92620b7449e433d83d643ea132c26513e227b44fc83258262113431b42ed9216263c4c5899712c604c42268efd099e0e1c37742e58182020c07684a9203e2924073878520b222944e58a4514a2292c07f84870bda11341f1915b093d0b7677d8d6c841f14fc58c419381822934192828101da020c254878520b2407c5828aeb1636264c0f580f312722c3c071c3e3089a04c488a84a48183030407188d0828f04c434d83051ec1038e060862d115d030604184a9041e03b480f80e30f0a418c82c8193153e3dcc0b38b2915e62c340a08b17089a0f8c0a3812b22be030411fc0ff13f9051e0a384a481830a148a7810f004e0fac63a80c119e5064e0c982dd0b2d064e254901f02821e1482c862d032617fc18d915f0272364a0c9ca9b152a2a3c1f190ab021e0ba41f48d3481c712bc071820f14aa16e4586899b01da2c5c2268193165218dc3c28af283272c3458b844d14aa2a7c076823f03260bb42ff8b2505ca27f2071c4af041e03b419e863505ae038c16e85ff152628ec0c98a9b152a04c422686370f0a2a3a31ac0ed041e12bc3168a930bda121c51d87e1067a2a54098844d0c6a2a6c31b8a8f0b0e47a439b860f0a621d2454c4637a3fa35b231aca93152a113451d80ed0b3615f411f819305da176c2ff8a990aea276c26681e90502176686a85d88c33121c524460d87c205120c9c59b0afa08fc0bac783032605d2071c0e313b5083e296820e81db020c07685b7892e3d9a192c80b048a27d2132c77b048a2462076c60d16562cec4678b2b01062c2c24384a90a5a24fc40a826501da09144fd82d701fe18641928a53050218d44cc806b0c1e066439b873501761bf434a8b2721360abc2db8b228c6b2cac40a80ed048a27ec16b861f04ca160c593806b0176183c39a873f0d2a199c15781c1024d0c9629683248c332c2c182831514a6235434b869f1eca04c458a460d8c56206407682450c1a14b44a08a550b722c3446889fd01fe01ac087813b19d1183607685bb8a5a15722dcc131162d16de0d587608b630b5416f88988b5f16a431445ad862a436c0b884a90c3e087c2d5cbbf066d16760988efc8b2f0b7c45742438bfa14142f340b79a5e34dc6998bc91a6a090c05b43f5a4a202a21f9cddf1f2237a208bc0690142045c1fa859707e60fc465d45979d4a0fdc65e40a1814215c65dd83f107ee2ee21faccbf1d6a0fd4753456f862e090422d456795ce03fc4f6456398c2045c6ad452d81e6020a238c27b045d086658b88c7090e2c0a076c0490bee03b404141638bc217942964085869e48fc218408382c6020c238808482c70214041821911d602140418163043308642aec315064b1d7c86d42d9a0663c343be4219862a45e40bc833704d60862149c62b13f504e677b8139052615ba10cc49d079e05120b1c08501060c548bc824502e2436c24e854f20da058c2558eff1e26160479a806b1caa3b246ad82a713f618ac4fe41638106021418a9179048a12742a790db20da058c0b8837500d6094476e8e551d92356c1ac82a713d9058e58289f5119203fc0358d5a81070c948998082828b12b41e54083864a020c57c814502c60212049c0c30125079e266821882c7079c49985f7221e2a4440082850f0a02a4572844302c62bf426782d9043215744c6421980fa086216cc5f70a6a2bec3f682d88abb110c40081738b120fec2e641639522230c0b3878515ca17dc400910f0152166c2be905902e6058c25a84b9131a030c03e8c8e864b020c192400b8016491a090c00b0241156600586508aaf002c5fa454180161aa212dc00b04b514e600588c48a37002c92241ff801607fa287c00b0f190a36005828c8a1b002c3ec450580164332281c00b0fa90c3e005830e89cf002c7a244e18016167225bc00b0d15124e005919e8917002c81c447780164922238c00b1405116e005924288ab002c929431380160c4a218c00b1fa910be00591da8683002c1a0442b801632b2213c00b23811096005901c8847002c6a94421801647ea20fc00b219d10760058fc68837002c412432980160ca220ac00b21e90fee0058fb487f3002c80c43ef801640d21f2c00b1e750f86005902287bf002c7f343d180163f0a1e7c00b1f7d0d3e0058f428697002c78440a9801602a214fc00b1df100a6005802883db002c77941db80163bd20b9c1fb02e903862c487488107002c0418a9308921f8454b81450916116436c870101c2) (q (ReplayFast.packedGroup 6 0x1732042c627010910762f5841c8b3b178c143828908363fd22b8c54b0a7e29ea2b6c2db05aa27922aac44b0b3914f6012801301ed13ee52c8a6f0c8a29da25bc29d01e2109a21dc131231510be2cf852486e30a74007863085cb167c34d83190bb2096e1a785ca8243150c19985cd04b60ce203bc00908ee00f425b862d0c0e17f42cf869b05ca18641c0807717ca149a024c049024219aa0d2c371085d048602481210a7e069219ec281067906962aa84fb0092197c32e843b034a16144ca807d0c5a181c54c9063230a2c4415c812b02623d1c52744fb834a161477f42e58b56168417284370b6e09d221dc03d0c0600242c4820f0346067403d84fb2322135c0218303241a1754174441d8bda17bc50c4121895a0482149c64f04610696024820e82431e4410740498092107401e84d30242067400481a503da163491b80e38bfa179c1c680b080931554301843b0092048407981210aaa10ec041853d052618ac5938af1127e04e4585867b14a62c5414080e28527155401e843b052515862c7873a827317f418a8f47027218a229ec4d30d0d14ae1b18287060501be037852b18860eb462743a9a3ca30dc1d48eac8a6f260c56981eb147912de004859f0d360d1e18c834f07c2172a090c41d0ee610ec2aa8603009218ac2aa843b083a134c01e89fb0a6e067c0d382d50bfa014c5788121095a187c27b9241205206cc0b885290a4a19ec1a384b7052a1fb225bc0091f2639947158f0f04fa12dc0e7857082432bc401e89fb05aa266449f809500fa0a6c090921d0cf632a229bc41d007a4654854858b0bfa401419f80b1068910ee20e800908ed10762aa80828617120c2448b5481f71634185403d81f600f420e843b06d2002427ac19f034e07b45ee443b86d219e220ec41d007a03ec004843b0cd60a0c0cf81a70ccd10ee20e803d01f600242c29237033e0c0a20ec0fb007a198c00482450d250fce879876505910f668298cd681f318b4520403d807a03e4004843a878f08d411880c30a7903e600480fb17d2134c2ff83f301f20a7c053841d09ee0f1c1ec831b01f60fcc07c800917d20a7c2ff8773015200f41228277034e31cc20e84f7078e187c256809501a6059430384f487b30a0c2ff8629059214dc1ec84b9896a187a20ec0fb09a617fc5f4800901f20a7c05382830302107425c86270a4913d631687530c56290455c8673159912e6269800108eb0e2c78e441d8bfe18a420e82c881f300f4004824501f103b62ff831b22ba423c076445781ba03da20ec53700010fce14181810bfe1a0a1c2c53f16d50aa623d83d70a9d0a3670e845881f318b4330403d81f61614154828301f200f4313828c855714fc45c428d801211dc2ff91b30d160aac1468cb30bb20e142b0403d801203ec23b80f90c06196c24e80fb0b0a0aa431380fb001217fc2c284770506193420e82a92366091434582ab014e13d43c8803d1c9e15b432f922b07c2183425c83f302ce197207cc0fb0b0a0aa4313800901f616148c88699243e11dc26c865706a20a0c122868b0bfe0b2407c8cb30bb21584064874108f6115c316853f1569115e3168d1b08ae181436986df08ea14fc560428d8bfe13d4004828d0bce1a2c23b82ab01ca0432155d08905910aa600485c50552171a01ec68b055616147fa84d700791a6607d80092322161490f868b055602a422185cd01861ab478d8f2f021a1a2c00485ff0152110c07d85850b8a11dc26c86570bc6413a349c62d0aaa48aa21dc24508751a462ff85af0c520964164443b8c5a154429f8ada86c3162c1b0403d801210ec0b985cd007a1f2a345c31f0b42364a343c36f1f8919862aa86608d0746541a28f1c8cf715442aa8b2714a607ac4cc43df866a0f7c264449f89fa14042f0849e8cf3002427e867789ae1364181466d8bb6178c2f088528cd715543018f230a7e2c8a000c00109f9199e0f681808cc7134c3008009232a0dcc1b19163092519862a88a9c8cbf14fc576465d8a7e24ea32dd1850aaa11fc83944f98012106c24584f88caf06d48dc91568ca3028c04743c7878e00dc708464fa24208ca326c7112442140220ec53f0aaa232a1b0c0090a020d8420e46478dca1df412d874a887710ec05445d58efa100c3c8428b8bfe457479a828a8b2f165c2ea8b54895f12bc5ab848711c112be246847f11d90aae004857d0b360aaa0b9c00902e503ee07d84af0a5b152c29f852c8c77009c00981a8895f0c5c2578009010a43a2107c54b0aaa083a31cd1c50c6f0b1c162463583da179a0ecc4130b3207643728e1281f712bc48880fa892707b4249436b86d600d41ed400180020f522ecc441015114861c584530a41105601d87de8653004c19440fb895e167c07d40ed850603b416440fb895e1764893858901f61a6c15991c51ff503ee2ec84af224e187421e80fb0afa105423d8527070218b430cc6190bda152c55f46198a962afc5698aa70c722b2220ac5cb0c02002426484150c5117663168bd68b7700241f080a91f52172a181c0f5060516e6582847f15f116de2c382e50186358a260c61d098217122d5c5871ec5150e30e85c6895f12bc0048244895f180c25785430c5a019a181c0ef00510a2e145831b059243cc0868303004635822cbc48708fe237a29cc62b0c5a2b52296c62d15a112be004862b0c5a) (ReplayFast.packedGroup 6 0xc1483b82ac842b18b402482d50bde183c39b86d5009e180c1748215156e117c1a88f1115a618ac8258adf0f0a2aa213ac5131e2108560c9902c811f18b416a85ef009e40b415d8ad30092183c39b80f3156e412c7f28aa8809f023c027862d112d013e316808f0c320124047804f072e245c16f89610f52180c174853713c602d42c289c903d611dc4f285eb09a2183c39b868d0daa1c4c2af859313c200544ef827503d6085410b819700fa0c244ee453783321e04380873d22e2183a1cbc62d011e0b7c30c80491fca12b43c889dd01e6278c4ef82eb0ba246b2027c62d011e186404780490a6e180c1748589072e278c267906313be013c77f89dc8a6f023c86286188a2714ac14e4491833e472a208c0591871023e0478411082b18b470d44118c560124047862d05aa180c1748ac5070703fc2f642f795720bac555408f8c5a023a05ac58520c60d9a047c0b5011e01242f782d50c1e1cf438582f7115e016c45c84d1035a144c1c188b485ef023c02d82d50c060ba417b80b5082a127420887eb158206dc0d68e3e882b0ddc04743678fd60a1478f8415229d09d612e85c6816b18b430182e905aa0124047839505ee0e5c2c2843d1f763e9491482750bda3d5406483670186376461d8cc302b6044401580b5111201f44584415834e0e1a1cbc74f03463c4478f829d0a56105217bc08f0577161439841498502217a047c5ef0c060ba4024808f0136183c39b869f072e0aec0a4862d125228f429b828105ee04c45644149809217bc30787370ce20a1478f87851e5a04ac31689291306052455342bb8092023c31682ba882b1fac20a8fe287bb3df41288fd6857716242f786030136183c39b86d520c60aea1cbc62d009217bc301808f0136183c39b86d501e60aee5598f6f1591023e316808f0c9e17bc02482d50c1e1cdc37e87130f0232141a883970c9a161c08f843709220f7455085930b92030c15d43978bde0b5430787370dfa1e0430182e9190a0d4432d80830cae047c21b849100663f4459f8397073a30da32dc4951d81195e0418c83033225ea047c64f0bde180c174804905aa183c39b86fd0f02065c14e8f1f050e1f7c01d8fe30cae158404746578b12028c13886810461193e31685ef00920b5430790c50e6e1bf43c080f31fca19360cc897d05d625ea324c9671ede25a231ac62b145518c6509917f141d1866316862b13d1184e53e82eb14b918361e1839d187518263168ac28c0f03fc2e5c10f1ab5104608785ca8613104418486768adf1d3c2c69237033a0c0a1cdc3150add083e259839a8203083c080450d803e143208fc437023d0d0e1a18c0480b7016c23b412f850604ba288c5f30a211816141864886273e2418941ff80ea07fa286c0110a19100625784008a833e9c2a045ed821e34ea2eacea91d620e5c75e45b780863f8a2d5c44923c513d624784f48b43168423f848d11511686453848714c5152e315845a8a5b0d141bec04306f911d62fe84748a4f03d48db42db8c560b6a1adc35b17b913e61ab835514ad13d624188b488eb141431a4441889a070a218c2d701750e4e5ac80ff11c502be0578aae86b70d6c181438582f212b406d815680030a7c0004161a246179a033cf6f16e90126315806701e6058402485a102c216ac2a5843081cb0b54296404981ca012401e84748693179c78e8139804e0d240ed40e582c20e14293816109f20e4a033c0490012019c072836909ea19e2072c6070c5a019c0b08049007a00242ea8885123a256c220892d00a6134c3b985510ada0fec2fe8945012a04e448985b70bce248490e819f03b607ac4a7834d07160f8c4a584531cea32ac73980ff01ca0f141fb87f48bab019c316860902c2012401e85d5146a0e4c4f480530ee615442b68a05012a04e44b785b713ae487403e81eb053632a22eac0670c5a17542f68161070a13e63d684f88bdb019c024803d09a615442b685fd0bce037c07b44758aa215b42db819f09a617f42f3847503b517560b08049007a241429388bd18e61dcc2a8856d0272235c04a8891115601f40f585b7243a23dc1f483e3195516de26985fd0d06179a296c2df1141019e0b080490012180c2db80990c5a019c0b98495095214b2298cad50a622b6a2e5c2d710f516de0b084310b4216ac2a5c54b0f5a2dfa2d5c54b11f516862a58b648adb002429f4551834e1dda16dc2db05aa27a229fc0b10716109a220c55108810fd60bd83f48a5b13240bd845507e9149e29f890089f314fc5c2445b94122d6c24688f0888314fc4ab4393807a0e4a218c03d0a9628aa1fdc43f08b6494414f41738952002414f85a724a2095c0b985270bc208145ee43c98bda17bc50e43938a7e28c2155c6030c5a236a0b9c52707921494102902082c301dc0248161088205ca0b0c0770b1200241fd84310b8d02de268909e80ef14b42c287310a5a012401e860300121684174859d00ee3c7c3af8f2c80ef14fc01e80490a5a16147dd85a1087a01dc2d5810f1f4a3d54190813b02c2449c32a860305d20d9c1f48ce1037e069c0cf84f9004a0e4c2b680b70c5a00f41558ac101fe27922d0c0490a5a16142d0443589a20f8c19e4367886a184c1b388630e56089c26b87ca8a5b01dc2968049087a00241a780850b9516ae00485cd1f4a03222abc34f0aad168621e8009069e))) (q (q (ReplayFast.packedGroup 6 0x2f202acc5b1846156c632402f824e0564017847b031a322402a83ad20c2113c1b0c38d04970ef4848405588f60b8408784a919120814203829b01de092c03583610aa615bc02a424b88f6081415a804704a208bc1068893090a26da102cfc9071106360c6847b095232241d1861f040a41842f2844f08a20a741a5838d00d60ef461d4205991208141b9806b214630ea0c6c76f090a2132017c12702b200bc0c6824b052e322427a83af084d13d61c884278976393a1ddc2e11f1219d2125cc8905c2101c14d80ef0216092c1b7856f0eae01542358553076b31840f0c1e11d39092e170820509523224035861f080a1644441824b016217f4293424b849612ec751418d824e05640178c89031a0eb405e8297072202f41d7c5fd0fd90eb6035829b0cf106367e48c8908d60e2202ac90912be2e344e38a3916a2016403e80ff175d00be254861f074600bc1c68205089e11bc2638339066a03441268054805f32240178e4f098e0ce419a80d1049a063413c402f8952187c203837300d63b0466184c7005e37621b9c4f706c60dcc14e8ffb1e3e109c05887c8874732241d18fc9076a0ebc1dd83ad18650ebe61d83af1d510ea67bd877f1f410e8e1d48c3b1d7a0e8c75842ff8a120a0c31c4127824e11ec888854e824f468c24e82ff161a2c0446890a70dba19a427a82e1021e27f407f81270fd60a6c68181c103a634447d08d2889eb206424e824511a22c340878aa513f910a6302860101b9104607f8a2c86db2d7407f8a1485ff10448d1849d0a320b84087852f09ea014c214853705fe03fc59e80590aa60db217fc55305fd14de2a985ca89eb154c00c8d5b09ea03fc29b44f589ea28b217fc2ff140d10a647988d911f210a41a98f3307c64632297c5530a5d14de27a8b80803323cc00c88fc8a5f12744738b5d0c0e285228cc411234612742a98ec08823468c24e8909171a2dcc85386dd0cd2104417085188823242464484108a3328e407f8059024d144e130819900fd144638386d289eb0d5c88e8c86893307ac4d8448f92922d9c5358a1516c6133c2fa92110dd5047626885950a21020608e81250101120e14e80411e290fd628c82c4824b120c5c5812512ba241c5d68877048a28dc07f8499091e12045b884a9021e418c0638b4f065a2ea40d6853b07ea03ec4e280f504c201f404a8c6b21ce31ba1fac5911a26423c0dc90e521ce03d4328822e865b0fec264832d07e9123e24181250932241c5c58877048a28dc07f895d175a1eb45b8810f018e123c5d4853b1ab5123e43b824520c628dc2fa848f0b222e6c2d691d502622a2a24cc907171621dc1228a3701fe043c24c828522de2efc795449992ba2a2c5cd81310276337a0b2c5fd07f6146c22a84c8824b120c09282e1146e12540b2448f86d20a6c8ca41659716241c3d68b70824b12542418b8b08f6241c5b8848f214e28dc36986dd01fe1a54334812502ca0cd418288d522de2a2a247c8770489120e173861a886f23fc51780ff17050a3e50881ad16d1020608e8081051e241c59484851715020608e91a3120e2ca4040805905c228dc1c18b8b01fe043c6448bd486db10a41b640818706020476043839652154c5d6408196522eb443b849d086e02041228b8b120e0e0c51b44378952257421b89c50aa6187c2c58b4f085201f475e8eb719850ed675e8c37076a3a9a21bc46b1e210fe678881a30b6d0c2669e8d370b6a348217fc42900b20db208ecae107f20c2423d8adf0fe224ac3ae8ad920d6279c2f98437156e12a424c8ad3158641dc08784cd035a17dc565844d0dd628fc17f829f037216bc2d484c91a1e047468a85b51a0d10de45d848115850fe61848a9b117612145614309a1da0c221e0c52f072f13345f8430991762a6c56f8309155210a42a9805906da2adc24b906b20ee172a1b6c35307821afc22f43098fe20db41cb830906de125c0cf81a703da41821cbc8bb156e2a6c02c8ac3214e1b7433481270bf641da1b6c8bb15362b7c569854506da2adc63f83570cca117c36c870109de065c02c8127109e41da1b6c4ab15be125c8359077021e3c4c4c2827723ed0d7621b8d628617254c0988b92811b3dfc046843909910aae523848314c50a4618585b8842b068c3a78f11053a0d741b68426815f346c05741f7899e360a05ac29103ee023e3af8300809f023c02780b4818f12a431e83650866113c26487210f95013e02784870c12023e316808f11d2013a047c62d011e182c027408f818e013c27a88af011e222430180f310fa18ac45e81330fc61e141fc83e9116e22c41f1807d0555031e31680c7009e123c243847b15260da483085e11fea3d2a063c62d009e123c243808f1e96020c09980f30fc605f41fc80c704290aae1748cbc842b249c4bf810f0f0a2af41f48aa307c601f463a81191771023e10a808f095218b4315901f1179023e04782158556013a047c62d0952013c243901f1e95013e027808f247502d631688ba811f18b4027808f147e0a0410a898500920b542f7860f0e6a1a5430182e920ee0abc15681ab035a0c1456c869b021e09dc56f82610f15023e02782d5011e08544c2860305d20a1478f8f2d20da0e5c05a827715be41dc1308d20872f013c16a8215009217bc30787370c060ba478f8041032e1cd434a86fd15a643442758fd70bae) (ReplayFast.packedGroup 6 0x16440a58fd103c5074603b80e68397012421341c780ee131c19c833501a2093413c41a1844e3e6a0b0caef022e23320adc19f019f0d8c181407780ee142414e8287019e06dc0df41438976038e1c8806e819f01dc14e82871e3e14247808bcb019e0ce42a4822e819f178c2ef826d1f42458401080e280ef006403b906304520ccc7bc8478819b18ac07240778342066c0d1801900ee03342c784f11bda07b414c841e80ef01dc0cd81a300320ccc14c80cf20c217743f6831703b5033e19c84c70532020c1d7806e819b418c00c4077803208a483140599d7a3aa41fb8cc28057355c6a383f718f500666448019005605b40158059019a0eec1d6801921c215f4139807709c2171203bc54f093a01da066c3ad0a9e127400c90e10b6e0a7478f85df01063f8c0ec850b1c9d016600c802b20b215f402c80cd066213142e640cd80b20064015857d073a03342e680cf0665033602c814300560e7400c90590afa09ac84280cd0826058424e83910b820e240e84059803200ac82c857d038e016419c8543066e173424e854f052a16647c5862303962ed4080815a8397011415241c7803200ac137827304d6071c17383bb065613840e541d181062ed481783ff23fd072e2be85c503960f4486d41cb8a9e1274841891b00ef01dc04141c7805600642cd81c6819b033430a9083206e177c2ed857917620dc20e3c02b04de00642be816122de42120b0c91b0aea178c1b8402b803200ac28487eb02c212742a790e1004b01ac0124161875a00ae0a1802a82b739547288c6082870064066c285008203dc81b80db0dd20174180402b803200ac0cf81a309aa15fc0a1820104aa15cc81b8bb08057468c066854f00560cc4170849d003201ac0418c611d3a071c72a90e504a243bc26d82590af640dc7e883751c9d0336015801902b601ec0cf84d50afe03340b08142819b033490b415ba346153c1d1802b093a01ac7608c6103ba072c74e8e55065e3dec8469233085100ae14d802a82872ed42bf84d5028500ae015833900322ed42bf84d5210a050e7ec868903dd00ae1d383a30246468c2a7806b18c237cc19c8d5b02b63b04191822719a200ac0a1800f0c0a3dec0e58e548287082c0d08fdd02860e1c6d841619e6e0cca02cc2e706710066644816100b2006478f8bbf2431006600c81610a121fac15880470032058428487eb00b207441588331054216148f042b1836e0ac434d41d1911a0744372405982c21fac284801906f601641428f1f06ce0e6c02343678efa2f0c781901e80b300640b085090fd60dec1d6854f093a2ecc103836700b10a860b083ad054200621b3c16100321614280921f09ae014c80242a18fd6081c2a7849d00b3016404140779fda0a841b340599d46153403b8a81174a26fc47e81eb00b230821d6c2e707590e6e135832b04060bea1bdcfa105620cda0afc15f1b6e2ffc0e38e1482bf38dc0af8e00857f010c22b41a780860dea0b0c7110032100c2058451034e0cc40b0837f0a7a0e340e9c389010505862018019057e100c20584512222153c00c81d302c2393c04141d3808a074c15fc5851e19033e067839a834f100c20584510032103c0d385850a31069e20783a30806102c22891110a9e00642e6832f0a32069c23182bf037a14bc1c489fd113201dc27a452f871a0e4419f90ba8a330dc414381a90106004c261c38d0711103e201840b08a244442a78019098616142c385bd0b860dc41ba83330bca177c1418be50106103c03644c39e1a100a228c019093a0b9c30a84c30bbe1e441b8440b880600643be85891e19100e00c829b008203dc00e8420873b1f4432342a588063ffa151c5c32181015602a8e68839f073c0e58eb1073a3aa2150c40306e9071690182a1038a072c61642a19826077471b41bd837a0a843578d3885430a941508d3e837b0a8c72340199912006204bce9d1c4e06f472a40918122025a1c1c95b146a2dbc544812d1731006600c83a70816114430b85090fd60e0c012cc61004a389a228c01908160e9c88883830536444427a8450870701241c144f5874612162b18ec088a3241c315890488530b8421440e981d22c9a1d6c6f705390e9e8d1849c83a747cc1bd41279ef63df4199401999120062036c3911c9d00960e98e9d1f423a8a00cc019024e014c3744019824e1fac00c86030a9e127402480250a1246540db8ea2804b049c00c86030a9e012424e81a70346039c01285b100d90096727838d004a03da093c0190c06127404181270032180c2a7849d06cf393c0b0c391071a17f426e801308ad049e1ba8eff080a081205fc29702c102f63158a048033049c16580bd017e0a742f18fe3093a153c1d18043006a13f41d3801881c7177c00540bf817a049c165849d0a9e0e8c05f807b034e0d9c644921d075a158c14c80f7004a037c0298f2f01c60e3c72784279e462caa071c4d30302038a1d6c8d11212224c45685530e3902fe09382cb017e02f400c812705960e8c2a7849d074f01ac2b143a3821e0a0c24140198a9e006446841e380de020a0e6c38d074d0066484801911cd035614186010c6d02f6895812680ab035402a81cd017903560f181cb01aa395c2ad8e52817f02fc8494373898e0ce20c6cbfd1806156c5fb415990aa1e0204ec8cf1196222c04e88a4817b1f04607406f80de)) (q (ReplayFast.packedGroup 6 0x1642150ca8d12be28e45b9812d17390a5647e8b67172a2a044aa83bf15ad08fe11f8908834f14f40d34273887e13220bec17d099107b607a81ec84db2a040f589be84bb0974530426b886e26ac0f58a6484bb2ab450389a3216e2d3a0aacb71093229aa02fc23502aa187a026c04d0762097476d839f1d9d0136026805f1db20e84766425d87560e6477242319f3208c212cc25904ba2d9a10cc5db043109761a98357168d09661aa8357166d095621985810831092e86b845f11c907b60f6835a847f28e407f8b8c844f251c5308a07168619bc55642198afa2d4c2b942138f0241045d4420b80922dbc509843116c90816483888711e623e445688fd11b20c9444941ef929229ac4d88b3716c60db403e813118cd078e0f1862b03de2dac5ad8a1316ca29a45b084cd20ca0a044ff41ef9c3a116436c86db0e021cfc85a81ef05ae28aa0f7c4ef20ca0d645a541e38c56435c478890111ca21cc47d41e192922d8c5358b3717d62d720eecb7312be2e743398a8c82e310040b841d996e619fc51c41d1928e2cdc5a18bd114c1072e5b28f6f172506965a88ba717560e5c5b9419d86b22dca0b8cb971ede2db205bc595016d056e4e089ad072e26820a1c28308ae120c1fa410b827e335a074c0eb01e20a5c24585e681c711ac37440d18222344a04ec083005f393c1de8bef0495004664491a3001600bc888800b00220b72012c2c70909004614d800b05ba002c079854f013a143428480d100220eec012858b0349034600582dd0016027407984ad111e0ad407882971f3a18947ff40c589a619b204ec00b05ba027400590b900160274008888f07761114062838501e20a6c287409d801603cc008854f013a35c416e888f087201ac14d83b51f5e3a8a04ec00b01e6153c0088179111e111403580d118c21d9c0f04019896212cc1ba401180160044079879100323f7c1ba40198032002c04e82e702f235c4210409d801600be079849c8033002c16e800b222203cc2a780110f22020c7278297075e0e42008c4ad0017322404e802f003211ac0088019095200bc00582050f22020a005c019005e119c005829701ea004425480ef07760b8407182b5008e107c0db402f80160a6c008800b07760b9c00c802f01d211ec25490610bba1784227861f010611ec26185bd071a148c080824a81d3006400583bb002200bc04180e9021612ec08f410b80160064074814301de009c07a8297077611d2074c00b003203a400883bb005e11bc227815b010503a62548018812b281c59e80ff008900be04a802e81c70edc441846d0f2102562c284d909fd00be2c284ff09ae0c0a008c0e3005e07440e5802f0032002c17080e3050e0b9c041846b08da008c0858011033a0dbc870809501d2076410c875f1e5605c452a89fd12822c345798175133507660ec804911a225045868af3133601f411f8c7883b30ed419887570991072e01780e3039607460cf80828397002c01180110776143c04141c781fe084a0b8c2ed0c5627ec5788999127e05d4585402f80160a6c01741179c460e22017c0e3022e071c0178e23110500be08b81c7003211ac1b790e10eae00bc0b883b50c561ee20e3c117003211ac102411781c6009c011801100160eec173850f00d6045c1b0815b871a393a08bc14301c6006423082871f6d038e071815b0105038e005829b038e006400580e3022e1ccc1c482e1036e12a415a8046822f006407a81c70032002c1dd811701de038c0ad82e1068200a4282833f06be02c41c4840708da0ad430f804704a21474117857b0b21071e00c846b01c505c6024802e82b7038c00c800b06c60eec18140e380160eec00c809d01de05ac041800b00320eec0ad81170286038a0b5c0f50a1d05865ea82a71829038e00c846f0c3a038a0adc00b00320eec07780f5052e11d208bc44f0605038e00c9061003211a430f409d8536002a02ac083097601ba017c00b05960c8c01780808017322402a809d0032002c2be9062813b002c00c811702d60274071815b02c105ae00c811700162ed403b863b206e049c1c6808300de1d5c23c4161a06e47d208bc0e7013b002c00c80778b06418a005c00b00ab142414e85df0bca06fc1d48be506650116034894714c2268c5a181eb0262336a005c07700aa038c0058019013a11ac0ad8045095247d40468116813b0154093800b003212a404e90610bba1784227879122c20e3c041806f1fda11e204ec00b00ee006404e837701050276254809d0f2218ea04ec09d023f0e3403740558016006425480770342015408b879123e9045e2c3835c80ab006400584a90f2201dc00c805520c2177417f40d5920e045c5a740558032125c00580770342047c07782c10952471431d90d101aa0e3c08083eb013a01bc23c85bf021a015204ec2a306e5002e03b801900160744071815b00ee0064005846b095247d430f8405040a020a005c01900ee03bc0d0809d20c2113c07380e30696002a071cf890aed002e83085dd0952187c07a81a903b2164400f8439001502760e3801903a2043c2548461092e01dc0d08299032e049c0ec819f02d607740f180e302e2072c23c825d02c20274466416182c201642b38d3a82c316c416989fc80ab01540b041e380ee006425481d909a617f42f341dd8406081c051831283b70b4c48341d98c3e) (ReplayFast.packedGroup 6 0x440ca8257094a1fac0db853d00221edc08782cb02760fac2288125074202de23180b703de05c41a9891482e305c44e18977136e26f44d184d1073d05c68a380b704c2024c0f582170db2429c0b88a1f0dae130a10bc68f0e2e085c8bf846c84af14f402984d50afe1ca419a82be832b00441dd829b01de03d483181ed06d2122c2bf8bdd0bba0ddc0ca81b90d86095a0bac53502e910ee26c8a8a828f16149179215036e051a1a9c951128e25344918959123e257490883e30be2130a0a3c4d704be131c04983530502136485b8bdf028d0d4e4fe8a07143e289c51b835308fa10ea26ccb9b057a2ea2049ca8713b229e45308a8b035a0f8c03e8e350126329212bc2570c51104e5678ad7131227ac56e8ac714862b8c22681990825135e4b889c312ee245415e89bc898f2d8c50a8b6d057a29aa201c40316e113165138b9714f226f45cd81ad03d638c2261c4d1067912c6258878100d346d40348b30896303f4599839300d112962c2834f1f7512665468b9d12be08fc246c13119d1084e7b786d904da1c04109448594d628545b68b5d08262d9a105c45d083a183c39b862b0daa082c47d80bb1209082e1058f6f07f911be1d688fc83c7117420e81e2816f221c48188ad114623e405b889288db01f45a644638ba6051c2f885f3143d1146228845d8c560a92228c049083a183c39b87350daa1bb434a862b02920ff47b782e796de0f8c59a41498292239447b88ab220e22120a4c41d07fa05247b78b5a8293113417384a5026224740a4895687fb2dec00a8b6084bb15fc48d90851e6e0ff419b41cf809e486c0b391470c5e09744f58add14862b842f48281035a14ec3e7403f809e45f487282e901060404388838f1876390401f91f5039d0b3e167862f047e271c68c8bac877f28e45c68bad16e60efc14084490bea133c3a244398bfa097608783770276059c12e8439081d097632c825c888b2a2c07e890712ba19bc5cd44398c5e24bc45f89eb158e2b3c57081310ee910de3178428844f089c46c4435951603f44838943171510c600184290c5e2a3451c8b8d134a2eb45b9819d050217d48eb442993d62ab45638a43159e2b8446d8abb0bea0bc2213c5fd234a1f9c292431386261d8220fc5050dc10e6e51588fb01fe2dfa15cc131057107660ec890884db2e9c136839a859f18bc51c82cf12110c9629e87eb064900fe2c383ed007d101e56b8a8117422d9c5168407174a451c2f9828121f910462088ad686830d0427f440f948618bc54642cd97562e345468b73174e28e41df844905990efe4af8a8d00e628e44208b9c816f0a0409880b683bb451c22e416795c6257c4d2890902ce07721d8c7030db618bc1d888be86cb3ac4754860d0ba909562558365092a031c0468254877b2b844ae8a8b17362dc41df8906860f40dc063425d92e225dc48a89b1131226f4183812c84b302bc1de914708b21b6436987010d3a101c207825c82ab0dd42a7823d093a39bc0aa826d223a0eba11ec2590479051e0a38a8682eb2a1c4ac8b87172e28cc5a68175138510661908782882f2a1c4ac8b9717ce28ca0cec19d16a1104e14082f888232a041838a2c84db09b45d2440f86b20eba203c4071459102e5a38ba5150225545168b95137e05d45c0414792b22e1c5cb8b4d028e270a203cba5150242dc4df440396da13440f043ff8af215cc2d29082858717fc08682c2873b21dc3c387dd0f4620ac20b885a852b2e0447e829509022d9a180ca8714c229ac54083c115190536256847b073a0c0417d814d063a0e621facb51175608fc4e38b9d16e62eb422f83e309a21b6468086c50e2e463a1d6c8a3115a0a041d643bd942a2d8c5ae8b6d16ce29ac1de9211059b0a0416643cb895a0574829810a815f26244f58add155a290c0578acf15c217cc21a43bd942a2dc44d890b714d50ec656390a715750ebe2769079099a2ea21d6c8a311b2240c47988e70be61334224879c8757242446c890311ce0f0447e42ff85de030417f85db0f790ea64c4892f13d62ab45638a43159e05d4570435d86ba2b8a1d3c41117010e8e3178adc87432eb45a88a39171a271c4af8b9d02ea2a321cfc59517d50e6e1cd88fc873b01d40fa829f07950e6e5b38b81174a12045b38b9517423dbc83a917e87330a7c0ae43978a921c6426443778caa3e04314437389022362067c0cf0dd10dbe4d189c313620f044df41bb84023cdc0dd436192be2a34484836115c50d9e4d281a486bb2b5c46d835c86c726244bb889312e2245433789bc86c328e43378b9c86bf18bc1aecadd155a0f0455d435b938e0d5e317898886ab18bc5564341868a42f2065c5e50bbe366406543358c420f9c2b9433387aa219c1eb432b8bfe21b47a08bc0813b0f5c04e432589ca392a10cc0c107ce0862033c01500cd0bde42484870ed50b865a58b850e3e2daa16dc62b0c5a2cec17b853885830b0416d82e0862f18b4315861915562b3455c8adb0502112c1ac8d8e81f318ac07c42e1809e0b8429c43138b4617f43f3862885ff05b4912802707cd0bb6315862d117a121c56242e788b229a2170c62b167618b417b82b70a610b7626681c285af18ac51842c18c5a18ac45e848d15710ad62fe84db1c9505f621e8495095205f2158c75f229d0a9e53587ad14e90a9622d89a4834f11ac0d342a3880a)))) (q (q (q (ReplayFast.packedGroup 6 0xba48be810f1a7608fc090811d1c8104860db90e50efd04760d683a2813702645d28ba7174228b4208809b023903ee01f8061009e03e63e480f88197162406582d881f3158400884a9092a0e5c07a81ed032a009c143819b02de03e411781f3053e1d0207cc26706620a7c264400b8e9e03ec0d1800b05d209d2065c1210021005e5d58b8d033a005a03bc62b14d1018603b803f206e0624065806100221f24093809901f2073e0e781dd142a28cc51c8a070ca60f020eec0b7228a0a040fb8401099a18cc6c186d3031e0d640ee88d8831f063c47341f7850202dc8a283ad031e07dc5a18b4d0f263dba0fbc28106b2360c26687ad170d063e05b8b6d16ba0db440281ad05a6063c15741cf816e2d9c5d08b81145a23f40d68281214e0b4c1d386d30d2a0aba07cca7514d622b4240830080c3032c0c4903700ee03e4030809902e205d405b9145059a073c0edc62f13d5073e140835506b2360c26683a282e305c455d40f98196018420740cb831200fc81b8077083a03e400887c9024e02640e780cb03b6194c0f7c0cd03cf078c17580bc83c718ac50941db8a960b540ebc2810c1e1cdc36a81d70c560b8470e91c883af18ac0a3c6d505c22d840a38b5a81971f2400881270c6a1f24008812705aa165c065841d0c1e1cdc36a8f6f00fd073e3e48011024e40dc0e781d7139e27444e981df1399075e16a87c90b420044093841d206e0686307862b0e6e29a48258a5e81f301840ed80f9206e01dc0f181d680c3062401f85830c3e40dc03b859b0342020c1ba839105de05b42608061005d078e20e831683b7062403b803f0132068408041d7831200fc2c1861f206e01dc29c859b0342020c1ba829105de05b4260806d00c309c403083e6839f18ac53f40f9831215c401f85830c3e40dc03b8fa301f2166c0d0808306ea13e42608edd09120aaa0d0c59b206e160c21e85c904d210642ed85730a7a0f9a0c4c03f0346438203bc077007d05d65ca8955174228b415e8ad682df0a740cd8302828f1334220412784ca166c090c3190bb240aa065c62b172502de05b8a1f0be228ca05bc5f30bea2e1a049c9b1134625c44e189b7138a0d642f98535089207da040c9af0b5626d203fc62b16c901f629a863e807f01f42bb803f0bca177c4ea82970a360c6422a833901920a640df407d80fa1e1401f82770bca177c4ea82e9053205ba03ec07d0126013c20583a909ae01a412f8175033201fc0404093807e01f414385df041206ec13b80990126104c26b82990f6e0832049c07d007e082404c8277050e177c0dd82990f6e08344c3407d807e0a6401f828900fa004414385770836178c27e407d80a600fc14c803f0bc602dc027807d073a0ea42ce8585012613fc295814706a501f601f80b700fa073a05bc5e30afe032c394407d851201f4027839d0a5605aa03ecfa70a561ca2034c04f146e2b8421d895c807f01a401f85770aae01f4034837100fa01a401f829d008206a40c4863b024e15dc00884a9092a078c83181950b2211e41ef81d702f609e201fc07d00d202dc31d837120c604843c2857d0f6e013c1f5803f22fa089c1b183a902fa04cc222825f014643240f34121816e01a403e8371095201048728277024212540ca8478824309dc05b806921ca322423c40b780d20a7203ec13b00fa00442bb8069053a067c0f681a100a6049c087853d03de0fac05b85850c3e0d3c09040b784160e8405b8125802204940ed80fc8417033422841ef89aa15fc12e83ff08e6438a0b8c4c71291024e26b898880fb014c03487b702e2013c8be822707520d8c1f4844504be079c873922700fa07ac049892280fb32a403e8e6683cf39fc658807d87c601f20b8c57f09aa438402090630a7a0cd422b41199b7234140888c0081032a1c4918a6103ce290a034c1710536043c16582e9002202043c2843d0f6e04ec08c853d0fd60df40db8219064a0fac10385e900d2081420581ef03ba1b64380815b12ee26dc32c89c513460bc44de41dda14e07741ac8b3c82b7066412b83ae80d301a432c86530b2e10042d088ef03d606640d68df680d3012430787370dfa1b54034820b02b619242678213229a3dbc0e189728427267c17589a6841706643ca909b0f0212c41ac8b4880d3019c034411985d2004421e80f5095212540ca874080fb254403e8b4281030a6c0b882e900220c8c08782cb013204ec08c9037095610cc0f187eb064a06dc10385e9041609b40408499098a133c9088217033209841098e170662057210bc971138625dc0e1870910ad084e908819904261212105c099042e082a139c62b0395078e24a8306823305c4174813b01320a6c008810f0f6e046429e87eb06fa06dc0f1849904e611ec32c86530802325413081ad1f3e38e2139c46f06de07bc8a384590db21c041b4879504af426c29941e382e2026416581e3042f117485a87370daa18ac0e583fd03323dbc4d741198132004407a84a9092a04ec0ca8273042e04644b88977122a26dc44989bd01fe123208cc11911fa221c456825711f1046608c819906d30da44aa41199a0a04646004369972a2a041d3848c84e7085c31582731122121c4da427384e6121c47d88851156095c47b427396fe2dec4a58a7304af06640988d78842f3a8c87383b4832b3ddc1398f1682e30a6c02982e90776) (ReplayFast.packedGroup 6 0x2d8c0f083fb02620f8c2d98da681f304541df4079802a04ec03280951e020fa43b98067174a25545ca8b4702620f8c08788fd074e338a039d145151629ac53091ad0ee62a02034c01500ca019c7808095001604b4091847b01f201e4034814b173a28e44af8b8d00e607c20a5c0651e02005404a81158c5e0452034c015027612a40088069021e21343e287870cea216c3b7813105a603fc66f4115822a27aa07cc13b07d203e2091c06700ca3c0400a809500160fa4096813b01f2048c03c8b9d1472257c5c68bad16a204c422682810bea133c7a6412d89520024035849502e601a41b581ed0ada0ba4013816e8247019c0328f01002a04ec04a83e9001603e403c80150276019404a8f0107d218bc09180fd123e289c50389eb02620f8c00884951b51048e254801500ca02547808115002212540878069003e003404f80a50cea1dbc0d98f17038a048c19781bc822b0a041aa892f158e2b8456785f5099e04c42268f4c80f312a43ee840f00f2004207ccba5150225545ca8b4702620f8c6d5406780ce152c0328f01002a02543b98067009218ac1e480e5216a1cdc36a86ed022a06840f380f9099e070c70e8f5b07f903e65b78f6f1731025678085fd09b6160c2d18bdb06224692033c065002a12a48318583009e004424a80690cea418c2c1804f00221254254806900ce18ac17b4067a0c6160c027801109521254034800d013e3c5c052801f0366071411481be80cb005403380110aee0b9403240818aa214fa032c01500ce03e42bb801100ca0fec0408165024a02541828455029604b423d89a50772151c205412d8542151c5408b6712aa28b40968b94829715dc22a8305029611ec32983b9081608140e88163090218fc5be414b860a4514150811b02c6030c48a85131245030e22c86d90e021e040cc89bd048e25da04ac01500ce15dc00883fb010203e42fe8377021e04ec092816500ca45148d292510b260764054817b066e030c08d854702c605d404a847b0cb20ee40cc820502b2120436b4095a35a45241a8814b012905d629e83ec812b0fa404a820482c7123c5ae411b96ce28b45c087ad11f9020600a85fd02ca046c314830501f20124032862b0792039422d83830c1e1cdc37e86d503961e040cc8080823703e40b28067002a0194313811a822b29fc18581148237169c2fe813b009215dc00883fb06ee146c16580a902f60cdc06180c90c560f2422d860f0e6e1bf436a811b077205d41ea835102c614a426584e9039505d679283c50295046e22d80490c1e1cdc37685910236187c0d084b52361059600a806700ca00442a884d30bfa115a0b1c7eb06f503e60338065002a008e2fe85a30c52136c2bb801108aa008c013838b06f64422033c01500ce1a6c190824d0bfa1f9c2cf91390d81008e26d85fd178e06ec0fe86410046114a033c06500ce0052059c0f901660d5a07cc9c7151a257c5d68ae3173a07ac098825f1b1102ce130862f125e290c5708165159d019e189804f0871019600a80670d36167c120834700ce00542fe869b0642093405187e7048211dc2cf80f905d245f40be816300ca309431d800f0ab1019e00a84a90166019a063c495018d019e07c8067002a17f41bb827705d245f41b0840f0c5e05c64c48ae104c207ac72c416583d604c46c4406780ce005207cc0150952019c02780b3802215dc03cc49500d30cb40b2406789b6168c21385a301664694254801107f61154878403f85be225200ac03f002a01a413785891f760042030c0490c26299a00ac01500c201a407c803f1e02049403380790132073a07dc83905a2215a03cc067016e00442c681a3042a1fac1659239228a01e407d81710ca6269420081498a7605220b8c0b702e213440c48175143d06262688281232e1e620b8c95905722e5a0a4c281035a13447dc81c30b2a1a5c11f82ae81f72db45b985950805019e54389d914ea29ac54688ad10ae14448534015807e018407c8069002203ec7808049083a00540a480670ca607bc31a40678a960b54024860f0e6e1b540eb80668293005401f806101f23c04024841d0292194c0f78a0c8293018407c803f1e020b540a44015807e018407c8069002203ec7808049083a0854165817102920624329860f0e6e1b5400a8f6f142d06260c4840111ba112c03e41898c1e1cdc39e86d50e1600547b78b7710ae2dea0a4c54b0c561074024860f0e6a1a5439b86ed0daa2d84173814882e3012420e88ef01fa183c14087370e6a1b5434a81271ede00545bc4127851e0e4c15740fb9e021684024841d01f6049c03b817102ff18ac4eb417185aa183c39b873d0e1605c453d904b14b505c6268885714be2fc453f412794ce29f452e8a8303be29c207dc049083a0854165860f0e6e1cf436a870b01f6049c00a8f6f14d9049e53489cf10ae299207dca67002a29c203ec4d1038618ac39b845b216901a607c8061007e013c7808171228a01a409380fb00fa28cc4ec891f140e289c29a813123363a8203ec4cf016e062403e828102fe1be456e86a1082d01f6543807d14f105fe14084d103861be434b86ef02fe2b3c2aa892e831329844a38b4d155a0af45a14175923e28e4503839f144d049e17483f881f300fc0c980f881f705d4540409b81362a0207cc03f01f200fc005809901f6049c0ed8a38824f)) (q (ReplayFast.packedGroup 6 0x1740ff80db05fa188c6cc8f3c807f0c241308e0b1cfa32c41fb8e80804f06140208f89019e0172011c287092100565cf8a2b07364742009c027002a004c011806902f201fa011c027002a004c09a85771e0e008c92080770151008e00a803f002612cc01390b91fca03cc0bc8011026a046c8a2802300c202dc219815d1f9a0264783862500fa3e742068033178a489c1ea84c507023dbc36c86d30e021b7c0b48b87213626da030ca1516ce0a040c7402380f6276200bca1516e62db40328b708027009c00a8d710026005c0348422802f009c00a8731095a05e40304013802a03cc01f8013140e28545138653002e035c51b4017807e25c45138015004e03cc50a87310afe15f40118a2d013244da009c015004e00446b88013010a0d3c89c4013802a00fc01380111ae203cc03d87310026164400b85fd09a601e200bc281228a02dc00b80670102021c26881c31ffa1c241f1885716a1021e5c387ad1205020648387ad1715019e05b8b9d11f22e5c5cd82d30291005e5b18b7316da2cdc5fd8b708027005401f802702f212b40088d7101e601ec14091450e6215fc0118099016e019c0c78013073211bc00b81990f5a26da009d2410b4a004c03e4017a28a005c04091af0f5a2cf2040cb7d05f22e5a03dc2a71159019e47e8b670f5a2e0201fc015007e019c7f280cc80ef021c03e4067804e005401f84b31f9a3f9409a801100ee019c02484b302f2031c21980fd02ba42d405d87370daa06643244067804e005401f81790126009c00a803f09663f340248fe5002210cc0bc80c702ba42d439a86df0d2a1cdc36a85ef00ee3c1c09a90b900ce01ec7b7807d081a00cc1ea838102d218ac5bd407b85021bf4040881f024d019e37e804900ce207c03d4077804e005401f84b31f9a42e47f28135002201242598179018e10cc0ae90b50e6e1b543898077012701a403fcd7b07c901de03f8f6f172629dc4dc8b8f0f662e4201fc077004e004400a87311ae203cc01f806907f6108c01185910b3e096a01fc015004e1cc42568179007e01866c0822d045600cc0238f9d063206e201fc077007e026417f8048807f0054013807701e618ac01f80111ae21074256817900c210f482c815d0842139c16583050c1e1cdc39a86fd0daa1a540498f6f013603f45108ea11401026e14086b1055a23d407f8b7681271a7c37e80930102259a049c09301fa207c506409385021ac4156826b05e5018600a802700ee03cc315803f0e6205e407580f10796039485a87370daa0a3420e8b65028e284a01fc41d095a15c40499059007e1684030860f0e6e1bf437684fb103e019a049ca7f14e6297c53481df150902064d489a71356453416e40138bb618947ce821d04fa004c321407d82f20e140854077804e004400a80770bfa1dcc269857700f302042f381390bce03cc06e845280ef005407987310afe012420e85850b1a01dc03c82d700fa12bc16a90b50e6e1b54315828c80fb18ac5b54079809201e403e80fd017a1344329862b12de289407281eb07c63e1485a407d80920b540d680930c56387403e407980f218ac59a409385020b54024862b171211fc85a87350d2a0abc07f890480f3078c59c862b09a22d6c5b08079135d01de398858500ee05fc398857f0092161416a862b14e611fc0d790b480f718ac544407987c6113419e4027802a0ba403d80f3004e1a6c2cf83210fce093489c8c890a9e12740e2402780f60054862809b0196013c01380af003e01d400680711ff221343b787c524521e8c0d481c6804f032c00a804f05d201ec0798fe5013603e48628407024245f4013863b040e472c13f809302b606641f486fb1c0e01e434a81eb086902be0658015009e0ba403d80f31fca026c07c90c5080e048439884ad22fa12dc1f58507032e003c90e810f00f203c412c815508f6196420083cb087a065419d815101a9026e00a82bb00f70054065804f00f602bc2fe917d05d21cc4780810f06ee286c04d40af815e005407980cb009e10c207cc42915ad02c626e81390bce02c41c5833f00d608f475440af802a032c027807b0bfa45f417484ad021e415c13b83770137103c167817115c501ee04d82e900f6026400a80cb009e45f43988f01021e286c2098d3b1d0a098c11f409b80f6026417480150196013c8be810f1a7608fc04d80f3086d01ee029801505d203cc065804f00f602bc090917d021e18bc11f8bab1a1228e2065c015019612b482c40cb86260ba400a8731206e15fc2c180f3013209dc160917d08260414742407994c22a1c4ec8a79151606b41f18e3c80e70644083406986324942033c975020625ca01fc2d5007d01961f180fa802b005403280670d36167c80f80690642364406540698b12028c1348253052608cc20485c880cf01cc034801500ca1dcc03380f9024601e42a382a481f301cc0348067002a019478080950ee6042403c80f9024a04b408a82a4825b3c0459b8373167904562678011012a3c041f491450e1a04ec08a4109951629ac53c8a610c7e2a02039c073002a0194780809500d21dcc033812300f2151c5ce895f16e62eb45a881310211048e5468547150101ce00a8065012a3c041f4806900ce4514039807901f20044092812d235a048c5b9412d9e022cdc5a18247128d048e267813b228a46b408ac83d1292) (ReplayFast.packedGroup 6 0x5478080150ade03d4077800b0bfe0a0c2549063021a160c0978691063e00bc00983970102418400380730a4e0a6c0168740805f418c2c1828301de0434348831f025e17fc2358461092a001c0398c89049e020c14d806f0e3200b6880822e802703d400585ff0506113c233802d1912004a016c0391929005600a800b01ea17fc14184a9010201e401682550fda020c08b802e805b01e401684a9056e164430f407980160a0c01683290952005407a80ef03020d0c03c8085011a162c8b6408581de002c141802d065206041a1807901ce46541a5806b825218b41ce402d81ea00542548081001617fc14191b300d600b41a1844f00b900b600585ff050646cc8309063005a18f420281d281030654644402d8952002c07380f50bfe0a0c2f390611f060d141bc802d0e82418c151856509c618a4900802280d7014c00585ff002a0a0c077810d01ea01ac2f08343089e01e4348849f05363de45e040799f4e0d2c394406b8016039c2ff82830bce135403c848a802b002c14185ff08c2179c073827701ea03bc24a801509b63edc0c0847506ee06a4035807100ff08343cf862b0f45005624a8c89001611ac2ff8283049e00540298054802b118400585ff050603bc086800720c60a6c24a85e708d6039c13b80f50f6e01fc2c88101002a08ec10689870f4501fe00580e709aa01e40b54021803a0084229406d806244e2028c2cb00360142033cc9b00cd01362a78083009a0f0c036404d86ea0134041407d869a1ec203dd0b50e6e1bf44c3902d103e14e203cc1c9073901a62f0828317820ecc0da4051807a014416d8295099e0ef2033c98706b5019618f82c880b3006c02c4063839a020a01fc219007d01761eb801280b300f416d8167052a0ec4275405180a200f601e81670a8e0a52028c2db02ce0a548a283bd076213a440f890d009f030c4d8403f81320b6c0b3835f052900e678b843f23660f4a018d22921ba0f3c264402d80723c646f1401b91b618bc15240178bfe029c82740158bfe0e9432085a51b25004e041838f005d002e00982850016282c18a8031002a1cc410f8f9c802b004c0058031062a004400a8fe5096642e4413817701e605e481f84330596057408d8049216a1cdc36a8272802b004c142800b1e5600c409b8315028241b40958a0b04a207a4008839506463e24256873101e605e47ce903f069e092410e80c907a209e41cc80ab01e20a6c00a859107d245a424590eb0bfa005c00d804909fa0d441fa401b8596006c016803f11ed00b60158737216a2eb45b980d716a100ae36a86ed1ede0b9c251401b85960d4400d83f50e6e42d200bc0310026002c00883151f3a0a14505801522d23e241a787310b2203cc87585fd02f212b412483991e5604ac0f4862b228a005c22c86d90da61c5c7ac84a1173645fc5cb402787ee0fc464c401b86a2009c216802b003619f47cb8059005a02b464e402b80a20462013c7130daa03f422f8630802b004c0058315006240fc1428f9d1f120d3c505821d053605e407984ad002209241cc82cb1e560f44064873120da04ac128857f0ad615a41868629013200541d590b50e6e1b54315824a802b17a404c8119009e009c00a8051033225ba013c3510c56009c0cc802a809f026402781a5216a1cdc00a86fd0daa08e4170404f81320144027896506de25ac1758966809f013c0cc8737216a046a028c42d00a201660b08c4080a30704068404f8dfa1b543ca845f16be46d48ea8b54807f2d045bd8051144900c6009855d001500ae4b889b7134601444494029922a06644aa4027968e23f41d3802a804709dc023400b8046004c142800b23963e2401490c5004d00a600580230052004c1079037009e000a014c01300161cc4011828523963e2401f80f10336160c11480eb009e00a4079829b22fa00c42fe80b0806302641ae803106cd00fe009800b00460a148e58f89004f18ec07980f102263c7486881870c4a0bea011c00b0576002c85c8013050a002c07880231f1203ac089848b004e17f409c85e6804f004c142800b23960a6c08781a304ee03c401183dd1f121cc42bf84f7009e453c8be814f004e0bec18e806708f204140318e331a420a7c034823f0b5200fa013c20301463c5c23c400b80163c040138013050a023c02c807b030a477202cc01305d23d7a013c0530017004c1428f8900ba009c04781f5001601e434d400b80260a14047802700fa086c11082230536010402e8211009e02d403f85fd001607d412880f722fa019417e80130a7a043c14285fd0a5a3e24040829f189a145408d81d90612382c2a380588103020c035838d06c901fe1428f8901ea03bc23a400b8b1a068c269800b01ba0d0203ed1dd002501ee14282b080f3162431382f480ef2ab43868aba80d3270c0d68970802f2d8c00b8b3680cf013c56e8ae315c227ac07d8061955a2b841f18ace80bb004c14282e91e3e023c030805d03ea088c10d85cd00ca109417e406580260ba478f804120c60e1a02ec01305d23c7c142808f030a010486882b10b0a166c79e805d079a1712030c01305d2043c142808f02423c7c01381a303f6086c04c804f22fa3a1469d8e41047e04748b5402780260ba478f8285011e061402090d10562135401384570a82179a013c01305d23c7c142808f008243440c282b1004e))) (q (q (ReplayFast.packedGroup 6 0x2e6a007cb63166e129c5b840098596012485a87370e7a1b5434281e50012098c01580bf16c1002637686d5017e1284558400581a612ec04e400180060004862800700162fa42118d7100090006000800700162fa400180130012003c09f80411e7e06a400f80a88013002c00180eb0bfe1cc40038001002616041bb80e714363f945f4813f1e7e02a4038800900fd004e2ff80130c76003c079845300823e0a009c0e70e6212b42ff8283053a03cc078852d0026164434d859f056610bc26f850309ba01c404f922908561c8c89c84bf097a018a009cbe90bfe136c00985e7064e0802000c00700061cc400585ff050603c407984d300a6037400b84f7053616340c08be910da005426980210a42000200bc00b0506001c0c083432329005624e813f00420fbc1ec8144800f001c14d800301e203ac00b801500160a0c7808f0510d900560058003000e0054012868b21120a0c256879105360caa012c017002a001c005800305061cc42c8819b01d60a6c43692010585005e003819f0006002c2ff82830e6213cc2f3829b058e01a200ac0030016001c2ff82830e62160c2bf800f01e20a6c7829204800f002c0768003001603cc2ff8007002a005c2c4805f020e0c9c03940178006002c2848007002a0a0c01c80eb021a1a4418f8422802b000c45980078006002c0788509002a48a40034015802a000c00582830bfe03cc00b8fe50a5a12b434580eb07de46cc1f0813f028a055c24e80330665006e5c08b95174a19145a3401780061cc400a800b050603c42848277000e005c2c880eb021a1a4418f813f1e7e02a2003c09f014a325c0034017850603ac2ff80f10476179c2568fcd01e60c9c0dd834d0af646e400b40158016000c398857f0a12161413b828301e203ac14e810d0d220acc00a809f000d005600585ff00060a0c07580f1053a03a4245834309f9004e26d813d005d001e78b80468007002c2ff828300063e24076831b22be0ca487982c903620c0c01f4003801617fc14180030026010414d801501ee115c241801d01be03147c180e1000d005614d80410d1617fc14180ef240a42240c184a900b6407c0d440138016000c345828300261fac00a81b500761a6a00ac003002a006c2c480030026002c2ff8283058e0b1400a801b0c3a167c284868b004a11ec036854e804b000c009853d001617fc14182c7058a00543c2801b0c3a142478e85e70d1621ac15a859f07ce04ec01285bb0062025a012d1930f6e14f41be859f093a219c25e91391f3e00941028295228a0ef4022802703aa0444050818d0332268a013c119005206640274025809218b40128027033226044be897b0c7e2612013ce250232388401388b0804b173c5698ac901ae2aca00dc59f1eae187a00ac00b0006004c2ff82830f0a1a2c00a832518fa05b4060827101510056001800b0bfe1a2c00982830f0a005407b801d0152110c2c28791096a14047ff837f1f3e1d0200ac58500861402009c003076e002c0018283002a1a6c01d800b0006005434d82830bfe004c07a80ef0a1210bc282806b01ea407c2c4823108ca0644903401580160a0c2ff800320c646cc00a85e100363ddc0998c888037161407a800b0bfe0a0c00d9061068a0de421e8d8680371614235849500a900568318585095203d400585ff0506179c370844f08ce020402e401381ea03bc63e857d0476187c23285e68007002c2ff82830026005400d8041053603dc22b81430906037c26584db09a604bc8978f83006e3c040cb853d0a0e0aa402c80250006059c1de83b1214900960248415004a12f4048401b80160a0c0098015007a00b40058509002a004c3f585ff05061d8401a801b0b1e37fc11a808b011203dc13d80d900c9006e00585090026006c00a800b05060b1c89782cb0bfe00b477f858b0276004c3f58761006a142413b80b3009201ea01fd1a51e3a1472016c00b050600540168013007b14f478e851d234a00ee159829c805f136c03e85e6805b002c009802f005a3fec1658509002a1dcc00d803d05b645140018167077a18bc03b402f805a025400a402d8016142400a801305061d8429e82c71e3a44bc0c08050802b004c00585ff05060054020829b01ee120c06f8006802b002c00a8013005a17fc1418eff0b160c92016d037002b002c00a8013050600b40174035a40e0b1c164402f8fd617fc08383250b1a0f1a016c00b0a1214f42ff82830b0600b401a8237046a09247cf9101236600bc26a82bf0e5100d629e800b0bfe0a0c01987190076115c8d984d5005f0df41ed804c805b160c25c40158016004c3f580b90f6e002c28480130bfe0a0c00a80df01b2001c16482cb074a00b401782770036019a017c0db04ee11ec0598049216a18ac31684150e6e2ae48e78ac4805b002c2ff801501be0a0c06c82c9074a001c16580dd0f6e142413b80130fd614f426a8099041a196401f4015802603dc00580350a12008a009c0150ac2002c141801306520054077802f033600b4181402f80160a0c009832901ea03bc00a850900720c3c2828493036207e41f5890f0276119401790630102192c0af82ed081e01d4317892f159e0184098806e80eb2eb44af8b9d16a204c41f1806f9856361201cc07500e2027c0528470805f004c07a80ef00160a0c2308243005b043409780048027) (ReplayFast.packedGroup 3 0x27c914815304f5000e005800300120044174808324421ccc00c829701e61f4c1ba86110c3e10141c4400b8006002400882e9034e3d9a004c007000600441748611052e32241278054800f00447b382e8800b014c071400380220ba400280031ecd00164dd86c31ed5000e644801100060a6c28091910b1a008a001c01105d217dc24b82970086014c7ff4001800e002c00185ff050612b43988be900023e2418d915f22ba09141f780a90d3646941f9812b026e07a432582c30b26168c0d5851d0a2e062c28f828b088e03c47809057044a11d4296800500ae32240a68009001e02fc36c86d30e2e3d6400d84a12386)) (q (ReplayFast.packedGroup 2 0x17e414b829b1912001407980070692178428180a51b15001e00880070a06002402340078bce04e48b0400599120a6c001801105d2001400f800d003a029407b81b31fa611a40258046800b0a5c00882e9000617e40038005001603bc07a841e8017069c04184bb0a7a322408f4005853600148ca4009814a) (ReplayFast.packedGroup 0 0x47b38f6909360b8c00882e90006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26661 : (runProg 6 (evenMask 217) (s26661,get4 s26661 0) p26661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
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
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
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
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h74 h76 h84 h90 h94 h111 h112 h116 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2433 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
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
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26661 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4476,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1070,(R Z5456 u109 109),Z1070,Z1070⟩,⟨Z1956,(R Z6804 u116 116),Z1956,Z1956⟩,⟨(R u121 Z3059 121),Z7497,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z270,(R (R Z4742 u76 76) u107 107),Z270,Z270⟩,⟨(R u57 Z1248 57),Z5575,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2246,Z6920,Z2246,Z2246⟩,⟨Z3501,Z7692,Z3501,Z3501⟩⟩,⟨⟨Z514,(R Z4895 u76 76),Z514,Z514⟩,⟨(R (R Z1498 u94 94) u125 125),Z5670,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2612 u116 116) u122 122),Z7209,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3780⟩,⟨⟨(R u1 Z823 1),(R Z5239 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R Z5805 u107 107),Z1765,Z1765⟩,⟨(R u126 Z2806 126),Z7324,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4534,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,(R Z5482 u109 109),Z1108,Z1108⟩,⟨(R u7 Z1990 7),Z6825,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u111 Z3254 111) 127),(R Z7544 u116 116),(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4810 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1346,Z5598,Z1346,Z1346⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6961,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3593,Z7737,Z3593,Z3593⟩⟩,⟨⟨Z565,Z4976,Z565,Z565⟩,⟨(R Z1600 u79 79),Z5698,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2659,Z7238,Z2659,Z2659⟩,Z3824⟩,⟨⟨(R u90 Z907 90),Z5264,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1824,Z5855,Z1824,Z1824⟩,⟨(R u127 Z2860 127),(R Z7375 u116 116),(R u127 Z2860 127),(R u127 Z2860 127)⟩,Z4246⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4600 u107 107),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u7 Z1141 7),Z5518,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2075,(R Z6854 u116 116),Z2075,Z2075⟩,⟨Z3353,(R Z7595 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z362 71),(R Z4838 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1389,(R Z5620 u107 107),Z1389,Z1389⟩,⟨(R u112 Z2491 112),Z6997,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3656,(R Z7764 u116 116),Z3656,Z3656⟩⟩,⟨⟨Z652,Z5000,Z652,Z652⟩,⟨(R u65 Z1692 65),(R Z5729 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u20 Z2676 20),(R Z7263 u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3866⟩,⟨⟨(R u20 Z973 20),Z5303,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1844,Z6750,Z1844,Z1844⟩,⟨Z2914,Z7437,Z2914,Z2914⟩,Z4360⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4680,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z1195 20),Z5540,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u74 Z2166 74),(R Z6879 u116 116),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3427,Z7639,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z424 65),(R Z4863 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1421 90),Z5648,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u121 Z2550 121),Z7179,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3718,Z7822,Z3718,Z3718⟩⟩,⟨⟨(R u7 Z719 7),Z5209,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R Z5765 u109 109),Z1744,Z1744⟩,⟨(R (R Z2743 u54 54) u61 61),Z7294,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4026 u76 76)⟩,⟨⟨(R u20 Z989 20),(R Z5434 u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1876,Z6772,Z1876,Z1876⟩,⟨(R u121 Z2961 121),Z7469,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4484 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1075,(R Z5464 u107 107),Z1075,Z1075⟩,⟨Z1965,Z6808,Z1965,Z1965⟩,⟨(R u64 Z3089 64),Z7503,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z289,(R Z4771 u76 76),Z289,Z289⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5581,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2256,Z6924,Z2256,Z2256⟩,⟨Z3519,Z7706,Z3519,Z3519⟩⟩,⟨⟨Z519,(R Z4901 u76 76),Z519,Z519⟩,⟨Z1555,(R Z5676 u107 107),Z1555,Z1555⟩,⟨Z2620,Z7217,Z2620,Z2620⟩,Z3786⟩,⟨⟨(R u65 Z847 65),Z5245,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,(R Z5811 u107 107),Z1790,Z1790⟩,⟨(R u126 Z2813 126),Z7332,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4546,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,Z5495,Z1115,Z1115⟩,⟨Z2042,Z6832,Z2042,Z2042⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7567,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R (R Z4817 u76 76) u107 107),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨Z1362,Z5604,Z1362,Z1362⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6972,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3609,(R Z7746 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R Z572 u10 10),Z4985,(R Z572 u10 10),(R Z572 u10 10)⟩,⟨(R Z1627 u30 30),Z5703,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R Z2663 u116 116),Z7244,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3835⟩,⟨⟨(R Z913 u84 84),Z5271,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1828,Z5864,Z1828,Z1828⟩,⟨(R Z2874 u103 103),Z7384,(R Z2874 u103 103),(R Z2874 u103 103)⟩,Z4320⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4612 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5523 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z6859,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3375,Z7605,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z366 71),(R Z4843 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1393,(R Z5626 u109 109),Z1393,Z1393⟩,⟨(R (R u112 Z2506 112) u128 128),Z7021,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3689,(R Z7792 u116 116),Z3689,Z3689⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z5019,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z5743,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2680,Z7273,Z2680,Z2680⟩,Z3966⟩,⟨⟨(R u20 Z977 20),Z5418,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1849,Z6754,Z1849,Z1849⟩,⟨(R Z2928 u128 128),(R Z7442 u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4376⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4694,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1212,Z5548,Z1212,Z1212⟩,⟨(R u74 Z2175 74),Z6903,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨Z3439,(R Z7650 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5655 u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7186 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3732,(R Z7844 u116 116),Z3732,Z3732⟩⟩,⟨⟨Z779,(R Z5214 u109 109),Z779,Z779⟩,⟨Z1752,Z5779,Z1752,Z1752⟩,⟨Z2749,(R Z7305 u116 116),Z2749,Z2749⟩,(R Z4038 u76 76)⟩,⟨⟨Z1023,Z5440,Z1023,Z1023⟩,⟨(R (R Z1921 u103 103) u109 109),Z6780,(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨Z3018,Z7475,Z3018,Z3018⟩,(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4500,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,Z5469,Z1082,Z1082⟩,⟨Z1972,Z6813,Z1972,Z1972⟩,⟨Z3107,Z7513,Z3107,Z3107⟩⟩,⟨⟨Z296,(R Z4781 u76 76),Z296,Z296⟩,⟨(R u121 Z1279 121),Z5588,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2264 u48 48),(R Z6944 u116 116),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3534,(R Z7716 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z551,Z4931,Z551,Z551⟩,⟨Z1580,(R Z5682 u109 109),Z1580,Z1580⟩,⟨Z2635,Z7223,Z2635,Z2635⟩,Z3801⟩,⟨⟨(R u65 Z854 65),(R Z5250 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z5824 u109 109),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2821,Z7346,Z2821,Z2821⟩,Z4208⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4566,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1124 u94 94),Z5500,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2056 u48 48),Z6839,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3319,(R Z7576 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z337 7),(R Z4827 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1366,(R Z5609 u109 109),Z1366,Z1366⟩,⟨(R u126 Z2393 126),Z6982,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3620,(R Z7752 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z609,Z4991,Z609,Z609⟩,⟨Z1649,Z5711,Z1649,Z1649⟩,⟨Z2668,Z7249,Z2668,Z2668⟩,Z3841⟩,⟨⟨Z958,Z5275,Z958,Z958⟩,⟨Z1832,Z6715,Z1832,Z1832⟩,⟨Z2885,(R Z7393 u116 116),Z2885,Z2885⟩,(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4630 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),Z5528,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z6865,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3384,Z7614,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z370 71),(R Z4847 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1401,Z5638,Z1401,Z1401⟩,⟨(R u57 Z2518 57),(R Z7032 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3696,Z7802,Z3696,Z3696⟩⟩,⟨⟨(R u74 Z689 74),(R Z5034 u109 109),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1712,Z5750,Z1712,Z1712⟩,⟨(R u20 Z2684 20),(R Z7281 u116 116),(R u20 Z2684 20),(R u20 Z2684 20)⟩,(R Z3998 u76 76)⟩,⟨⟨(R u20 Z981 20),(R Z5422 u107 107),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1862,Z6759,Z1862,Z1862⟩,⟨(R u57 Z2940 57),Z7446,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4392 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4704,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1224,(R Z5555 u107 107),Z1224,Z1224⟩,⟨Z2198,Z6907,Z2198,Z2198⟩,⟨Z3452,(R Z7665 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R Z4873 u76 76) u107 107),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1464,Z5660,Z1464,Z1464⟩,⟨Z2592,Z7193,Z2592,Z2592⟩,Z3738⟩,⟨⟨(R Z783 u48 48),Z5220,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1757,Z5784,Z1757,Z1757⟩,⟨Z2761,Z7309,Z2761,Z2761⟩,Z4054⟩,⟨⟨Z1044,(R Z5445 u107 107),Z1044,Z1044⟩,⟨Z1925,Z6789,Z1925,Z1925⟩,⟨(R u57 Z3032 57),Z7482,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4508,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5476 u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1976,Z6818,Z1976,Z1976⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7529 u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4801 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5593,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2282,Z6953,Z2282,Z2282⟩,⟨Z3575,Z7722,Z3575,Z3575⟩⟩,⟨⟨Z555,Z4954,Z555,Z555⟩,⟨(R u127 Z1588 127),Z5693,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2655,Z7228,Z2655,Z2655⟩,Z3808⟩,⟨⟨(R u20 Z877 20),Z5255,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1820,(R Z5832 u109 109),Z1820,Z1820⟩,⟨Z2852,Z7354,Z2852,Z2852⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4580,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,Z5506,Z1129,Z1129⟩,⟨(R u112 Z2071 112),Z6844,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3333,(R Z7586 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z342 7),(R Z4833 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1381,Z5614,Z1381,Z1381⟩,⟨(R u112 (R u111 Z2484 111) 112),(R Z6990 u116 116),(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,⟨Z3647,Z7758,Z3647,Z3647⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4996,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5717 u107 107) u109 109),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2672,Z7253,Z2672,Z2672⟩,Z3860⟩,⟨⟨(R Z968 u84 84),(R Z5286 u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1836,Z6725,Z1836,Z1836⟩,⟨(R u64 Z2896 64),(R Z7409 u116 116),(R u64 Z2896 64),(R u64 Z2896 64)⟩,Z4354⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4642 u109 109),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u71 Z1174 71),Z5536,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z6870,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨Z3390,Z7633,Z3390,Z3390⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4857 u76 76),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u20 Z1411 20),Z5643,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u121 Z2542 121),Z7175,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3712,Z7808,Z3712,Z3712⟩⟩,⟨⟨(R u7 Z707 7),Z5049,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z5757 u107 107),Z1729,Z1729⟩,⟨Z2719,Z7286,Z2719,Z2719⟩,(R Z4010 u76 76)⟩,⟨⟨(R u20 Z985 20),Z5429,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z1869 u116 116),Z6765,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7451 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4412⟩⟩,⟨⟨⟨Z247,Z4722,Z247,Z247⟩,⟨(R Z1231 u84 84),(R Z5564 u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2215 u47 47),Z6913,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3469,(R Z7683 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z493,(R (R Z4881 u76 76) u109 109),Z493,Z493⟩,⟨Z1487,Z5666,Z1487,Z1487⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7200 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3763⟩,⟨⟨(R u112 Z800 112),Z5235,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1761,(R (R Z5792 u107 107) u109 109),Z1761,Z1761⟩,⟨(R Z2770 u125 125),(R Z7318 u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4072⟩,⟨⟨Z1056,Z5450,Z1056,Z1056⟩,⟨(R (R Z1945 u46 46) u54 54),Z6795,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z3046 121),Z7490,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4478 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1072,Z5460,Z1072,Z1072⟩,⟨Z1961,Z6805,Z1961,Z1961⟩,⟨Z3071,(R Z7499 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z271,(R Z4745 u76 76),Z271,Z271⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5577,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2250,Z6921,Z2250,Z2250⟩,⟨Z3509,Z7693,Z3509,Z3509⟩⟩,⟨⟨Z515,(R Z4896 u76 76),Z515,Z515⟩,⟨(R Z1499 u125 125),(R (R Z5672 u107 107) u109 109),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2613,Z7211,Z2613,Z2613⟩,Z3782⟩,⟨⟨(R u65 Z840 65),Z5241,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,(R Z5807 u107 107),Z1773,Z1773⟩,⟨(R u126 Z2807 126),Z7325,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4536,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1109,(R Z5484 u109 109),Z1109,Z1109⟩,⟨(R u7 Z1993 7),(R Z6827 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z3255 127),Z7547,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4811 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1347,(R Z5599 u107 107),Z1347,Z1347⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6962,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3594,Z7741,Z3594,Z3594⟩⟩,⟨⟨Z566,Z4977,Z566,Z566⟩,⟨Z1606,Z5699,Z1606,Z1606⟩,⟨(R Z2660 u116 116),Z7240,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3825⟩,⟨⟨(R u90 Z908 90),Z5266,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1825,Z5857,Z1825,Z1825⟩,⟨(R u127 Z2862 127),(R Z7381 u116 116),(R u127 Z2862 127),(R u127 Z2862 127)⟩,Z4248⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4602 u107 107),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u7 Z1143 7),Z5519,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u112 Z2076 112),Z6856,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3359,Z7598,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z363 71),(R Z4839 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1390,(R Z5621 u107 107),Z1390,Z1390⟩,⟨(R u112 Z2493 112),(R Z6999 u116 116),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3670,Z7765,Z3670,Z3670⟩⟩,⟨⟨Z654,Z5006,Z654,Z654⟩,⟨(R u65 Z1694 65),(R Z5730 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2677,Z7266,Z2677,Z2677⟩,Z3868⟩,⟨⟨(R u20 Z974 20),Z5305,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1845,Z6751,Z1845,Z1845⟩,⟨Z2920,Z7438,Z2920,Z2920⟩,Z4362⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4684,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u20 Z1200 20),(R Z5542 u107 107),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2167,Z6880,Z2167,Z2167⟩,⟨Z3430,(R Z7641 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z427 65),(R Z4864 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1424 90),Z5650,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u121 Z2551 121),Z7182,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3719,Z7823,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z722 7),Z5210,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R Z5766 u109 109),Z1746,Z1746⟩,⟨(R (R Z2744 u54 54) u61 61),Z7296,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u20 Z990 20),Z5437,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1879,Z6775,Z1879,Z1879⟩,⟨(R u121 Z2962 121),Z7470,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4492,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,(R Z5465 u109 109),Z1076,Z1076⟩,⟨Z1966,Z6809,Z1966,Z1966⟩,⟨(R u64 Z3090 64),Z7508,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z292,(R Z4772 u76 76),Z292,Z292⟩,⟨(R u121 Z1274 121),Z5582,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2257,Z6935,Z2257,Z2257⟩,⟨Z3527,Z7707,Z3527,Z3527⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4925,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1556,(R Z5677 u107 107),Z1556,Z1556⟩,⟨Z2623,Z7218,Z2623,Z2623⟩,Z3789⟩,⟨⟨(R u65 Z849 65),Z5247,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1794,(R Z5812 u107 107),Z1794,Z1794⟩,⟨(R u126 Z2815 126),Z7333,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4200⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4548,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1118,Z5496,Z1118,Z1118⟩,⟨(R Z2052 u48 48),Z6833,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7568,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z334,(R Z4823 u76 76),Z334,Z334⟩,⟨Z1363,Z5605,Z1363,Z1363⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6976,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3610,Z7747,Z3610,Z3610⟩⟩,⟨⟨Z599,Z4987,Z599,Z599⟩,⟨Z1637,Z5705,Z1637,Z1637⟩,⟨(R Z2664 u116 116),(R Z7246 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3837⟩,⟨⟨Z917,Z5272,Z917,Z917⟩,⟨Z1829,Z5866,Z1829,Z1829⟩,⟨Z2878,(R Z7386 u116 116),Z2878,Z2878⟩,Z4322⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5524 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),(R Z6861 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3376,Z7607,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z367 71),(R Z4844 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1394,(R Z5628 u109 109),Z1394,Z1394⟩,⟨Z2507,Z7026,Z2507,Z2507⟩,⟨Z3690,Z7798,Z3690,Z3690⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R Z5026 u107 107),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z5744,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u20 Z2681 20),Z7274,(R u20 Z2681 20),(R u20 Z2681 20)⟩,(R Z3984 u76 76)⟩,⟨⟨(R u20 Z978 20),Z5419,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1853,Z6755,Z1853,Z1853⟩,⟨(R (R Z2929 u116 116) u128 128),Z7443,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,Z4380⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4696,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1217,Z5549,Z1217,Z1217⟩,⟨(R u74 Z2177 74),Z6904,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3443,Z7654,Z3443,Z3443⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z4870 u76 76) u107 107),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1447,Z5657,Z1447,Z1447⟩,⟨(R (R Z2582 u54 54) u58 58),Z7187,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3733,Z7845,Z3733,Z3733⟩⟩,⟨⟨(R Z780 u48 48),Z5216,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1753,Z5780,Z1753,Z1753⟩,⟨Z2755,Z7306,Z2755,Z2755⟩,(R Z4040 u76 76)⟩,⟨⟨Z1032,Z5441,Z1032,Z1032⟩,⟨(R Z1922 u109 109),Z6782,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u57 Z3020 57),Z7478,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4440 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4502,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,Z5470,Z1088,Z1088⟩,⟨Z1973,Z6814,Z1973,Z1973⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7516,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z297,(R Z4782 u76 76),Z297,Z297⟩,⟨(R u121 Z1280 121),(R Z5589 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2268 u48 48),Z6946,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3550,Z7717,Z3550,Z3550⟩⟩,⟨⟨Z552,Z4934,Z552,Z552⟩,⟨Z1581,(R Z5683 u109 109),Z1581,Z1581⟩,⟨Z2637,(R Z7225 u116 116),Z2637,Z2637⟩,Z3803⟩,⟨⟨(R u65 Z856 65),Z5252,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5825 u109 109),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2825,Z7347,Z2825,Z2825⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4570,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1126 u94 94),Z5501,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u112 Z2067 112),Z6840,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3321,Z7578,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z338 7),(R Z4828 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,Z5611,Z1372,Z1372⟩,⟨(R u126 Z2394 126),Z6983,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3642,Z7753,Z3642,Z3642⟩⟩,⟨⟨Z620,Z4992,Z620,Z620⟩,⟨(R (R Z1654 u94 94) u128 128),Z5713,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2669,Z7250,Z2669,Z2669⟩,Z3854⟩,⟨⟨(R Z964 u84 84),(R (R Z5277 u107 107) u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1833,Z6718,Z1833,Z1833⟩,⟨(R u64 Z2886 64),Z7398,(R u64 Z2886 64),(R u64 Z2886 64)⟩,Z4348⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4632 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),Z5529,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6867 u116 116),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3385,(R Z7621 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z386,(R Z4849 u76 76),Z386,Z386⟩,⟨(R u20 Z1402 20),Z5639,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u121 Z2535 121),Z7033,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3707,Z7803,Z3707,Z3707⟩⟩,⟨⟨(R u74 Z691 74),Z5044,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1723,(R (R Z5753 u107 107) u109 109),Z1723,Z1723⟩,⟨(R u20 Z2685 20),Z7282,(R u20 Z2685 20),(R u20 Z2685 20)⟩,(R Z4000 u76 76)⟩,⟨⟨(R u20 Z982 20),Z5426,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1865 u116 116),Z6760,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2941 57),Z7447,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4400⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4712,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1228,(R Z5556 u107 107),Z1228,Z1228⟩,⟨(R Z2210 u47 47),Z6909,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3454,Z7673,Z3454,Z3454⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z4874 u76 76) u107 107),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5661,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2593,Z7196,Z2593,Z2593⟩,Z3739⟩,⟨⟨(R Z784 u48 48),Z5225,(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1758,Z5786,Z1758,Z1758⟩,⟨(R Z2766 u125 125),Z7311,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4056⟩,⟨⟨Z1050,(R Z5446 u109 109),Z1050,Z1050⟩,⟨Z1928,(R Z6791 u116 116),Z1928,Z1928⟩,⟨(R u57 Z3033 57),(R Z7484 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4514,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1103,(R Z5477 u107 107),Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z6819,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7539,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4803 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5594,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u112 Z2285 112),Z6955,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3579,Z7726,Z3579,Z3579⟩⟩,⟨⟨Z556,Z4962,Z556,Z556⟩,⟨(R u127 Z1592 127),Z5694,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2656,Z7232,Z2656,Z2656⟩,Z3809⟩,⟨⟨(R u90 Z895 90),Z5256,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1821,(R Z5833 u109 109),Z1821,Z1821⟩,⟨(R u127 Z2853 127),Z7356,(R u127 Z2853 127),(R u127 Z2853 127)⟩,Z4232⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4582,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u7 Z1132 7),Z5509,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2072,(R Z6846 u116 116),Z2072,Z2072⟩,⟨Z3337,Z7590,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z343 7),(R Z4834 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1385,Z5615,Z1385,Z1385⟩,⟨(R u112 (R u111 Z2485 111) 112),Z6993,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3649,Z7759,Z3649,Z3649⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z4997,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u1 Z1663 1),(R Z5722 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u20 Z2673 20),(R Z7255 u116 116),(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3861⟩,⟨⟨Z969,(R Z5288 u109 109),Z969,Z969⟩,⟨Z1837,Z6726,Z1837,Z1837⟩,⟨Z2897,Z7412,Z2897,Z2897⟩,Z4355⟩⟩,⟨⟨⟨Z163,(R Z4644 u109 109),Z163,Z163⟩,⟨(R u71 Z1175 71),Z5537,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2160 u10 10) u58 58),(R Z6872 u116 116),(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,⟨Z3422,Z7634,Z3422,Z3422⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4859 u76 76) u107 107),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u20 Z1412 20),Z5644,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u121 Z2544 121),Z7176,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3713,(R Z7810 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z710 7),Z5051,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1740,(R Z5758 u107 107),Z1740,Z1740⟩,⟨Z2735,(R Z7288 u116 116),Z2735,Z2735⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u20 Z986 20),Z5431,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1870 u116 116),Z6766,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z2955 121),(R Z7459 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4414⟩⟩,⟨⟨⟨Z265,Z4724,Z265,Z265⟩,⟨(R Z1233 u84 84),Z5572,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2242,(R Z6915 u116 116),Z2242,Z2242⟩,⟨Z3470,Z7688,Z3470,Z3470⟩⟩,⟨⟨Z494,(R Z4891 u76 76),Z494,Z494⟩,⟨(R (R Z1495 u94 94) u125 125),Z5667,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7201,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3775⟩,⟨⟨(R u112 Z804 112),Z5236,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1762,(R (R Z5793 u107 107) u109 109),Z1762,Z1762⟩,⟨(R Z2771 u125 125),Z7320,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4076⟩,⟨⟨Z1058,Z5451,Z1058,Z1058⟩,⟨(R (R Z1949 u46 46) u54 54),Z6796,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3048 121),Z7491,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4480 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1073,Z5461,Z1073,Z1073⟩,⟨Z1962,Z6806,Z1962,Z1962⟩,⟨(R u64 Z3076 64),Z7501,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨Z287,(R Z4748 u76 76),Z287,Z287⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5578,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2251,Z6922,Z2251,Z2251⟩,⟨Z3512,(R Z7695 u116 116),Z3512,Z3512⟩⟩,⟨⟨Z517,(R Z4898 u76 76),Z517,Z517⟩,⟨Z1553,(R Z5674 u107 107),Z1553,Z1553⟩,⟨Z2618,(R Z7213 u116 116),Z2618,Z2618⟩,Z3783⟩,⟨⟨(R u65 Z843 65),Z5243,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R Z5808 u107 107),Z1787,Z1787⟩,⟨(R u126 Z2809 126),Z7326,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4540,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1112,(R Z5485 u109 109),Z1112,Z1112⟩,⟨(R u7 Z1996 7),Z6829,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u111 Z3256 111) 127),(R Z7559 u116 116),(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4814 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1349,(R Z5600 u109 109),Z1349,Z1349⟩,⟨(R (R Z2320 u46 46) u61 61),Z6965,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3595,Z7742,Z3595,Z3595⟩⟩,⟨⟨(R Z569 u10 10),Z4979,(R Z569 u10 10),(R Z569 u10 10)⟩,⟨Z1614,Z5700,Z1614,Z1614⟩,⟨(R Z2661 u116 116),Z7241,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3830⟩,⟨⟨Z909,(R Z5268 u107 107),Z909,Z909⟩,⟨Z1826,Z5858,Z1826,Z1826⟩,⟨(R u127 Z2866 127),Z7382,(R u127 Z2866 127),(R u127 Z2866 127)⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4604 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),Z5521,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2079 u103 103),Z6857,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z3372,Z7599,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4840 u76 76) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1391,(R Z5622 u107 107),Z1391,Z1391⟩,⟨(R u112 Z2495 112),Z7000,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3675,(R Z7768 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z5009,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R u65 Z1695 65),Z5740,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2678,Z7267,Z2678,Z2678⟩,Z3875⟩,⟨⟨(R u20 Z975 20),Z5308,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1846,Z6752,Z1846,Z1846⟩,⟨(R (R Z2925 u116 116) u128 128),Z7439,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,Z4364⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4686,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1206,Z5546,Z1206,Z1206⟩,⟨(R u74 Z2169 74),(R Z6883 u116 116),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3433,Z7644,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z428 65),(R Z4865 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1427,Z5653,Z1427,Z1427⟩,⟨Z2556,Z7183,Z2556,Z2556⟩,⟨Z3721,(R Z7825 u116 116),Z3721,Z3721⟩⟩,⟨⟨Z758,Z5211,Z758,Z758⟩,⟨Z1749,Z5776,Z1749,Z1749⟩,⟨Z2746,Z7297,Z2746,Z2746⟩,(R Z4032 u76 76)⟩,⟨⟨(R u20 Z995 20),Z5438,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1893,(R Z6777 u116 116),Z1893,Z1893⟩,⟨(R u121 Z2963 121),(R Z7472 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4494,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,Z5467,Z1077,Z1077⟩,⟨Z1969,Z6811,Z1969,Z1969⟩,⟨Z3091,(R Z7510 u116 116),Z3091,Z3091⟩⟩,⟨⟨Z294,(R Z4774 u76 76),Z294,Z294⟩,⟨(R u121 Z1276 121),Z5584,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2258,Z6936,Z2258,Z2258⟩,⟨Z3528,Z7713,Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4926,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R Z1577 u63 63),(R Z5678 u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2630,Z7219,Z2630,Z2630⟩,Z3792⟩,⟨⟨(R u65 Z851 65),Z5248,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5814 u107 107),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u126 Z2816 126),Z7337,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4204⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4554 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1121,Z5497,Z1121,Z1121⟩,⟨Z2053,Z6835,Z2053,Z2053⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7569,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4824 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1364,Z5606,Z1364,Z1364⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6978,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3613,Z7749,Z3613,Z3613⟩⟩,⟨⟨Z602,Z4988,Z602,Z602⟩,⟨Z1638,(R Z5708 u107 107),Z1638,Z1638⟩,⟨Z2665,Z7247,Z2665,Z2665⟩,Z3839⟩,⟨⟨(R u20 Z926 20),Z5273,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1830,Z5869,Z1830,Z1830⟩,⟨(R u64 Z2883 64),Z7387,(R u64 Z2883 64),(R u64 Z2883 64)⟩,Z4328⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4616 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),Z5526,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z6863,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3380,(R Z7610 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z368 71),(R Z4845 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u20 Z1399 20),(R Z5629 u109 109),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u57 Z2509 57),Z7027,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3691,Z7799,Z3691,Z3691⟩⟩,⟨⟨(R u74 Z679 74),(R Z5027 u107 107),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u65 Z1703 65),Z5745,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u20 Z2682 20),(R Z7276 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,(R Z3990 u76 76)⟩,⟨⟨(R u20 Z979 20),Z5420,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1857,Z6757,Z1857,Z1857⟩,⟨(R (R Z2930 u116 116) u128 128),Z7444,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,Z4384⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4700,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,(R (R Z5551 u107 107) u109 109),Z1222,Z1222⟩,⟨(R u74 Z2180 74),Z6905,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3446,Z7661,Z3446,Z3446⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z4871 u76 76) u107 107),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1459,Z5658,Z1459,Z1459⟩,⟨(R (R Z2585 u54 54) u58 58),Z7191,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3735,(R Z7851 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R Z781 u48 48),Z5218,(R Z781 u48 48),(R Z781 u48 48)⟩,⟨Z1754,Z5781,Z1754,Z1754⟩,⟨Z2757,Z7307,Z2757,Z2757⟩,(R Z4042 u76 76)⟩,⟨⟨Z1038,Z5443,Z1038,Z1038⟩,⟨(R (R Z1923 u103 103) u109 109),Z6783,(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨(R u57 Z3021 57),Z7479,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4504,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5471,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1974,(R Z6816 u116 116),Z1974,Z1974⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7518,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z298,(R Z4799 u76 76),Z298,Z298⟩,⟨(R u90 Z1316 90),(R Z5590 u109 109),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u112 Z2279 112),Z6948,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3572,Z7718,Z3572,Z3572⟩⟩,⟨⟨Z553,Z4935,Z553,Z553⟩,⟨(R u127 Z1583 127),(R Z5684 u109 109),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2651,Z7226,Z2651,Z2651⟩,Z3805⟩,⟨⟨Z859,Z5253,Z859,Z859⟩,⟨Z1818,(R Z5826 u109 109),Z1818,Z1818⟩,⟨Z2826,Z7348,Z2826,Z2826⟩,Z4216⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4574,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1127 u94 94),Z5503,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2068,Z6841,Z2068,Z2068⟩,⟨Z3326,Z7582,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4829 u76 76) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1373,Z5612,Z1373,Z1373⟩,⟨(R u112 (R u111 Z2481 111) 112),Z6987,(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨Z3644,Z7754,Z3644,Z3644⟩⟩,⟨⟨Z621,(R Z4993 u107 107),Z621,Z621⟩,⟨(R (R Z1655 u94 94) u128 128),Z5714,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u20 Z2670 20),Z7251,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3858⟩,⟨⟨(R Z966 u84 84),(R Z5282 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1834,Z6722,Z1834,Z1834⟩,⟨Z2888,Z7400,Z2888,Z2888⟩,Z4352⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4636 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),Z5530,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z6868,Z2136,Z2136⟩,⟨Z3386,(R Z7628 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z387,(R Z4853 u76 76),Z387,Z387⟩,⟨(R u20 Z1403 20),Z5640,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u121 Z2538 121),Z7173,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3708,(R Z7806 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u74 Z696 74),Z5045,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1724,(R Z5755 u107 107),Z1724,Z1724⟩,⟨(R u20 Z2686 20),Z7283,(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R Z4002 u76 76)⟩,⟨⟨(R u20 Z983 20),Z5427,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1867 u116 116),(R Z6762 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2945 57),Z7448,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4404⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4714,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5557 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2212 u47 47),Z6911,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3456,Z7674,Z3456,Z3456⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z4878 u76 76) u109 109),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5663 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2596,Z7197,Z2596,Z2596⟩,Z3741⟩,⟨⟨Z798,(R Z5227 u109 109),Z798,Z798⟩,⟨Z1759,(R (R Z5790 u107 107) u109 109),Z1759,Z1759⟩,⟨(R Z2767 u125 125),Z7313,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z4064⟩,⟨⟨Z1051,Z5448,Z1051,Z1051⟩,⟨Z1931,Z6793,Z1931,Z1931⟩,⟨(R u57 Z3034 57),(R Z7488 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4524 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,(R Z5478 u107 107),Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z6820,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3207 126),Z7540,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4804 u76 76) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5595,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6957 u116 116),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3589,(R Z7728 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z563,Z4963,Z563,Z563⟩,⟨(R u127 Z1594 127),Z5695,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2657,Z7234,Z2657,Z2657⟩,Z3821⟩,⟨⟨Z897,Z5258,Z897,Z897⟩,⟨Z1822,(R Z5835 u109 109),Z1822,Z1822⟩,⟨Z2855,Z7357,Z2855,Z2855⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4584,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),Z5515,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u112 Z2073 112),Z6849,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3339,Z7591,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z344 7),(R Z4835 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1387,(R (R Z5617 u107 107) u109 109),Z1387,Z1387⟩,⟨(R u112 (R u111 Z2487 111) 112),Z6995,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3651,(R Z7761 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R Z650 u109 109),Z4998,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u1 Z1672 1),(R Z5723 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2674,Z7256,Z2674,Z2674⟩,Z3862⟩,⟨⟨(R u20 Z971 20),(R Z5290 u109 109),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1838,Z6748,Z1838,Z1838⟩,⟨Z2907,(R Z7421 u116 116),Z2907,Z2907⟩,Z4356⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4674,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1182,Z5538,Z1182,Z1182⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z6874,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨Z3424,Z7636,Z3424,Z3424⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4860 u76 76) u109 109),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1413,Z5645,Z1413,Z1413⟩,⟨(R u121 Z2547 121),Z7177,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3715,(R Z7813 u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z713 7),Z5052,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1741,(R Z5759 u107 107),Z1741,Z1741⟩,⟨(R (R Z2740 u54 54) u61 61),Z7289,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4018 u76 76) u109 109)⟩,⟨⟨(R u20 Z987 20),Z5432,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1871,Z6767,Z1871,Z1871⟩,⟨(R u121 Z2956 121),Z7463,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4416⟩⟩,⟨⟨⟨Z267,(R Z4738 u76 76),Z267,Z267⟩,⟨(R Z1234 u84 84),Z5573,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2244,Z6918,Z2244,Z2244⟩,⟨Z3471,Z7689,Z3471,Z3471⟩⟩,⟨⟨Z500,(R Z4892 u76 76),Z500,Z500⟩,⟨(R (R Z1496 u94 94) u125 125),Z5668,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7203,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3776⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z5237,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1763,(R (R Z5794 u107 107) u109 109),Z1763,Z1763⟩,⟨(R u126 Z2800 126),Z7322,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4080⟩,⟨⟨Z1062,Z5452,Z1062,Z1062⟩,⟨Z1951,Z6800,Z1951,Z1951⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7494,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,Z4472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4482 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1074,Z5462,Z1074,Z1074⟩,⟨Z1963,Z6807,Z1963,Z1963⟩,⟨(R u64 Z3088 64),Z7502,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z288,(R Z4749 u76 76),Z288,Z288⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5579,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2252,Z6923,Z2252,Z2252⟩,⟨Z3517,Z7696,Z3517,Z3517⟩⟩,⟨⟨Z518,(R Z4899 u76 76),Z518,Z518⟩,⟨Z1554,(R Z5675 u107 107),Z1554,Z1554⟩,⟨Z2619,Z7216,Z2619,Z2619⟩,Z3784⟩,⟨⟨(R u65 Z845 65),Z5244,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R Z5809 u107 107),Z1788,Z1788⟩,⟨(R u126 Z2812 126),(R Z7330 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4544,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,(R Z5486 u109 109),Z1114,Z1114⟩,⟨Z2030,Z6830,Z2030,Z2030⟩,⟨(R u127 (R u111 Z3257 111) 127),(R Z7562 u116 116),(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4816 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,Z5602,Z1358,Z1358⟩,⟨(R (R Z2321 u47 47) u61 61),Z6971,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3596,Z7743,Z3596,Z3596⟩⟩,⟨⟨(R Z570 u10 10),(R Z4982 u107 107),(R Z570 u10 10),(R Z570 u10 10)⟩,⟨Z1623,Z5702,Z1623,Z1623⟩,⟨(R Z2662 u116 116),Z7243,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3833⟩,⟨⟨(R u90 Z910 90),(R Z5269 u109 109),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1827,Z5860,Z1827,Z1827⟩,⟨(R u127 Z2869 127),Z7383,(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z4318⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4610 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),Z5522,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z6858,Z2083,Z2083⟩,⟨Z3373,Z7601,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4841 u76 76) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1392,(R Z5623 u107 107),Z1392,Z1392⟩,⟨(R u112 Z2498 112),(R Z7020 u116 116),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3677,(R Z7774 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5010,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z5741,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u20 Z2679 20),(R Z7270 u116 116),(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z3881⟩,⟨⟨(R u20 Z976 20),Z5310,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1848,Z6753,Z1848,Z1848⟩,⟨(R (R Z2926 u116 116) u128 128),Z7440,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4372⟩⟩,⟨⟨⟨Z194,Z4688,Z194,Z194⟩,⟨Z1210,Z5547,Z1210,Z1210⟩,⟨(R u74 Z2171 74),Z6901,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3437,Z7646,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z430 65),(R Z4866 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1433 90),(R Z5654 u107 107),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2560,Z7184,Z2560,Z2560⟩,⟨Z3727,(R Z7828 u116 116),Z3727,Z3727⟩⟩,⟨⟨Z770,Z5212,Z770,Z770⟩,⟨Z1750,Z5777,Z1750,Z1750⟩,⟨Z2748,Z7298,Z2748,Z2748⟩,(R Z4037 u76 76)⟩,⟨⟨(R u20 Z996 20),Z5439,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R Z1919 u103 103) u109 109),Z6779,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7473,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4496,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,Z5468,Z1079,Z1079⟩,⟨Z1971,Z6812,Z1971,Z1971⟩,⟨(R Z3095 u58 58),Z7512,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z295,(R (R Z4775 u76 76) u107 107),Z295,Z295⟩,⟨(R u121 Z1277 121),Z5587,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2262,Z6942,Z2262,Z2262⟩,⟨Z3531,Z7714,Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z4927,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R Z1578 u63 63),(R Z5681 u109 109),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2632,Z7222,Z2632,Z2632⟩,Z3793⟩,⟨⟨(R u65 Z853 65),(R Z5249 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1815 u107 107),(R Z5823 u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2818 126),(R Z7341 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4558 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1123 u94 94),Z5499,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2055 u48 48),(R Z6837 u116 116),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7572,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4826 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1365,(R Z5608 u107 107),Z1365,Z1365⟩,⟨(R u126 Z2391 126),(R Z6980 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3616,Z7750,Z3616,Z3616⟩⟩,⟨⟨Z605,Z4989,Z605,Z605⟩,⟨Z1640,(R Z5709 u109 109),Z1640,Z1640⟩,⟨Z2667,Z7248,Z2667,Z2667⟩,Z3840⟩,⟨⟨Z943,Z5274,Z943,Z943⟩,⟨Z1831,Z6714,Z1831,Z1831⟩,⟨Z2884,(R Z7390 u116 116),Z2884,Z2884⟩,(R Z4338 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4628 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),Z5527,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),Z6864,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3382,Z7613,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z369 71),(R Z4846 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1400,(R Z5630 u109 109),Z1400,Z1400⟩,⟨(R u57 Z2512 57),(R Z7029 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3694,(R Z7801 u116 116),Z3694,Z3694⟩⟩,⟨⟨(R u74 Z683 74),(R Z5033 u109 109),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u65 Z1704 65),Z5748,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2683,Z7278,Z2683,Z2683⟩,(R Z3996 u76 76)⟩,⟨⟨(R u20 Z980 20),Z5421,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1859,Z6758,Z1859,Z1859⟩,⟨(R u57 Z2939 57),Z7445,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4702,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1223,(R Z5553 u107 107),Z1223,Z1223⟩,⟨(R Z2183 u122 122),Z6906,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3451,Z7663,Z3451,Z3451⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z4872 u76 76) u107 107),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1461,Z5659,Z1461,Z1461⟩,⟨(R (R Z2586 u54 54) u58 58),Z7192,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3737⟩,⟨⟨(R Z782 u48 48),Z5219,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1755,Z5783,Z1755,Z1755⟩,⟨Z2758,Z7308,Z2758,Z2758⟩,(R Z4044 u76 76)⟩,⟨⟨Z1041,Z5444,Z1041,Z1041⟩,⟨Z1924,Z6786,Z1924,Z1924⟩,⟨(R u57 Z3022 57),(R Z7481 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4506,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5473 u107 107) u109 109),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1975,Z6817,Z1975,Z1975⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7520 u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4800 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z5592,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u112 Z2280 112),Z6950,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3574,(R Z7721 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z554,Z4953,Z554,Z554⟩,⟨(R u127 Z1586 127),(R Z5685 u109 109),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2652,Z7227,Z2652,Z2652⟩,Z3806⟩,⟨⟨Z864,Z5254,Z864,Z864⟩,⟨Z1819,(R Z5830 u109 109),Z1819,Z1819⟩,⟨(R Z2851 u63 63),Z7353,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4578,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1128 u94 94),Z5504,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u112 Z2070 112),Z6843,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3328,Z7584,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4830 u76 76) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1378,Z5613,Z1378,Z1378⟩,⟨(R u112 (R u111 Z2482 111) 112),Z6988,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨Z3645,(R Z7757 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z631,(R Z4994 u109 109),Z631,Z631⟩,⟨(R (R Z1656 u94 94) u128 128),Z5715,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2671,Z7252,Z2671,Z2671⟩,Z3859⟩,⟨⟨(R Z967 u84 84),(R Z5283 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1835,Z6723,Z1835,Z1835⟩,⟨(R u64 Z2895 64),Z7407,(R u64 Z2895 64),(R u64 Z2895 64)⟩,Z4353⟩⟩,⟨⟨⟨Z141,(R Z4640 u109 109),Z141,Z141⟩,⟨(R u71 Z1172 71),Z5532,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6869,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3388,(R Z7632 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z398 1),(R Z4856 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1404,Z5641,Z1404,Z1404⟩,⟨(R u121 Z2541 121),Z7174,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3710,Z7807,Z3710,Z3710⟩⟩,⟨⟨(R Z702 u94 94),Z5048,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1726,(R Z5756 u107 107),Z1726,Z1726⟩,⟨Z2687,(R Z7285 u116 116),Z2687,Z2687⟩,(R Z4004 u76 76)⟩,⟨⟨(R u20 Z984 20),Z5428,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1868 u116 116),Z6763,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2946 57),Z7449,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4408⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4716,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1230 u84 84),(R Z5560 u109 109),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2213,Z6912,Z2213,Z2213⟩,⟨Z3458,(R Z7676 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z4880 u76 76) u109 109),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5664 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2605,Z7198,Z2605,Z2605⟩,Z3756⟩,⟨⟨(R u112 Z799 112),Z5233,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1760,(R (R Z5791 u107 107) u109 109),Z1760,Z1760⟩,⟨(R Z2769 u125 125),Z7314,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4068⟩,⟨⟨Z1054,Z5449,Z1054,Z1054⟩,⟨Z1937,Z6794,Z1937,Z1937⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7489,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4532,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1106,(R Z5479 u107 107),Z1106,Z1106⟩,⟨(R u7 Z1987 7),Z6822,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7541,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4809 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,Z5596,Z1341,Z1341⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6960,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3591,Z7729,Z3591,Z3591⟩⟩,⟨⟨Z564,Z4964,Z564,Z564⟩,⟨(R u127 Z1597 127),Z5696,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2658,(R Z7236 u116 116),Z2658,Z2658⟩,Z3823⟩,⟨⟨(R u90 Z899 90),(R Z5260 u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1823,Z5854,Z1823,Z1823⟩,⟨(R u127 Z2856 127),Z7364,(R u127 Z2856 127),(R u127 Z2856 127)⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4590 u107 107) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),Z5517,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u112 Z2074 112),Z6850,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3341,Z7593,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z361 71),(R Z4836 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1388,(R Z5619 u107 107),Z1388,Z1388⟩,⟨(R u112 (R u111 Z2489 111) 112),Z6996,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3653,Z7762,Z3653,Z3653⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4999,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u65 Z1689 65),(R Z5726 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u20 Z2675 20),Z7261,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3863⟩,⟨⟨(R u20 Z972 20),Z5301,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1843,Z6749,Z1843,Z1843⟩,⟨Z2908,Z7436,Z2908,Z2908⟩,Z4358⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4676,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u20 Z1193 20),Z5539,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R Z6876 u116 116),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨Z3425,Z7637,Z3425,Z3425⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4862 u76 76),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u20 Z1414 20),Z5647,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u121 Z2548 121),Z7178,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3716,(R Z7817 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z716 7),Z5054,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R Z5762 u109 109),Z1743,Z1743⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7292 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4025 u76 76)⟩,⟨⟨(R u20 Z988 20),Z5433,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1873,Z6770,Z1873,Z1873⟩,⟨(R u121 Z2957 121),Z7464,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4422⟩⟩,⟨⟨⟨Z268,(R Z4740 u76 76),Z268,Z268⟩,⟨Z1235,Z5574,Z1235,Z1235⟩,⟨Z2245,Z6919,Z2245,Z2245⟩,⟨Z3472,Z7691,Z3472,Z3472⟩⟩,⟨⟨Z503,(R Z4894 u76 76),Z503,Z503⟩,⟨(R (R Z1497 u94 94) u125 125),Z5669,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2611 u122 122),Z7204,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3778⟩,⟨⟨(R u1 Z817 1),(R Z5238 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,(R Z5804 u107 107),Z1764,Z1764⟩,⟨(R u126 Z2803 126),Z7323,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4092 u109 109)⟩,⟨⟨Z1067,Z5454,Z1067,Z1067⟩,⟨Z1955,Z6802,Z1955,Z1955⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7495,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,Z4474⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26661 ok26661)
