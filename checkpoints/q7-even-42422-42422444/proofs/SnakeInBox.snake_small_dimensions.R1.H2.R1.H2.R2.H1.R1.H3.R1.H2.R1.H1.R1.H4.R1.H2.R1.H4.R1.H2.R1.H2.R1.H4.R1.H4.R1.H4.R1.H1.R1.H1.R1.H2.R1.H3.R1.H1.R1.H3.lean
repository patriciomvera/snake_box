import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s19341 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9150593983432754987092) (lf 286725) (lf 286725)) (lf 101717107859607) (lf 6913040483) (lf 3473755)) (node (node (lf 10134659219) (lf 6272631650169745866760) (lf 10134659219) (lf 10134659219)) (lf 1026937276495052932) (lf 136355549880550) (lf 131951596797976)) (node (node (lf 2214813717) (lf 7305703369191469744150) (lf 2214813717) (lf 2214813717)) (lf 62127843418129) (lf 132507124957392) (lf 131956697071716)) (node (node (lf 7181033515) (lf 7305766433879904206896) (lf 7181033515) (lf 7181033515)) (lf 1794139) (lf 140203706269886) (lf 136353804124246))) (node (node (node (lf 10000343173) (lf 8855491115348650704982) (lf 10000343173) (lf 10000343173)) (lf 4228210715) (lf 107598678076773038304034852) (lf 3441003)) (node (node (lf 117108257235077) (lf 7453178237092054122508) (lf 117108257235077) (lf 117108257235077)) (lf 113813212455107) (lf 7584194667) (lf 9372062965723380514840)) (node (node (lf 10805829783) (lf 828750302701420570) (lf 10805829783) (lf 10805829783)) (lf 5839167571) (lf 1859763) (lf 128655075131446)) (node (node (lf 3288719399) (lf 8560181070686570725444) (lf 3288719399) (lf 3288719399)) (lf 6241869901) (lf 3293455) (lf 128658162139236))) (node (node (node (lf 9664831620) (lf 9150666047623862812768) (lf 9664831620) (lf 9664831620)) (lf 139650795946142) (lf 61029808136231) (lf 3449251)) (node (node (lf 963857191877664914) (lf 8191210129628363997196) (lf 963857191877664914) (lf 963857191877664914)) (lf 44535388872717) (lf 110620845065368920025317422) (lf 2031736)) (node (node (lf 123705863905425) (lf 828755800662294560) (lf 123705863905425) (lf 123705863905425)) (lf 117112149942421) (lf 7986667575) (lf 9150611981338590085174)) (node (lf 16040583343) (lf 123710025195727) (lf 3408183) (lf 8412670172889455689804))) (node (node (node (lf 2214731785) (lf 936836691275677728) (lf 2214731785) (lf 2214731785)) (lf 15235375299) (lf 9076843046387410583718) (lf 3539327)) (node (node (lf 6789122479188201341064) (lf 8560145015501272629268) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 7449731147) (lf 140203773485231) (lf 139652204838996)) (node (node (lf 8338730055520019054755) (lf 8560054952304818077732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1108007568553951430) (lf 16712122600) (lf 139651667968076)) (node (lf 1515699) (lf 9371954918371161129118) (lf 3162439) (lf 9150611993433217990732)))) (node (node (node (node (lf 1161964990027153412) (lf 8855491114249139077204) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 105015642742935) (lf 15772459235) (lf 3342687)) (node (node (lf 10403111059) (lf 1071957875511640072) (lf 10403111059) (lf 10403111059)) (lf 1468229558850871362) (lf 13355938164705535475786) (lf 9371864807339775852568)) (node (node (lf 2214764557) (lf 7231979443291280621590) (lf 2214764557) (lf 2214764557)) (lf 123709085573325) (lf 958515) (lf 136354877866086)) (node (node (lf 128654538793122) (lf 891817192172601406) (lf 128654538793122) (lf 128654538793122)) (lf 12765570287955625000986) (lf 3227907) (lf 126458467762266))) (node (node (node (lf 11074117765) (lf 9150593986731289870426) (lf 11074117765) (lf 11074117765)) (lf 172627486654490) (lf 128108474179749) (lf 3375473)) (node (node (lf 1237015) (lf 7010483400919983849484) (lf 1237015) (lf 1237015)) (lf 129206375243971) (lf 7584194661) (lf 131953610063926)) (node (node (lf 12819095707) (lf 6494019610548032061466) (lf 12819095707) (lf 12819095707)) (lf 14430150867) (lf 958565) (lf 7822338321638029361206)) (node (node (lf 7449468971) (lf 8560289157077627813956) (lf 7449468971) (lf 7449468971)) (lf 794717) (lf 3326231) (lf 128658296356966))) (node (node (node (lf 385055) (lf 9150639028225121796196) (lf 385055) (lf 385055)) (lf 175926021586976) (lf 131407277777095) (lf 3219847)) (node (node (lf 1253401) (lf 8781541968785162420236) (lf 1253401) (lf 1253401)) (lf 114912724082885) (lf 140203907735787) (lf 123158993305676)) (node (node (lf 1008894837821472912) (lf 1044936279357980704) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 117112082825364) (lf 16712130743) (lf 8855491097756464660534)) (node (lf 7583703057) (lf 140202833862871) (lf 3440955) (lf 9371900864724097204300))) (node (node (node (lf 9731940489) (lf 5903588682303826657288) (lf 9731940489) (lf 9731940489)) (lf 55531042086981) (lf 62129454243941) (lf 136349643374616)) (node (node (lf 828750302635278472) (lf 8781541973183208931348) (lf 828750302635278472) (lf 828750302635278472)) (lf 14027448523) (lf 9372026984762366017710) (lf 128657222615126)) (node (node (lf 125355399856260) (lf 891813892429758502) (lf 125355399856260) (lf 125355399856260)) (lf 1108007568553853078) (lf 893021) (lf 125358553464916)) (node (lf 1515685) (lf 6510338129) (lf 3342663) (lf 9150639015030982262860)))) (node (node (node (node (lf 1335443) (lf 8412697199984778100822) (lf 1335443) (lf 1335443)) (lf 9076626847213796245654) (lf 15504007363) (lf 3391845)) (node (node (lf 14161240211) (lf 5903633720499123699724) (lf 14161240211) (lf 14161240211)) (lf 127008023109831) (lf 131407411962027) (lf 8412724187497681911832)) (node (node (lf 2214846491) (lf 7674728322658879438870) (lf 2214846491) (lf 2214846491)) (lf 123709085556881) (lf 811091) (lf 139654620758136)) (node (node (lf 3288686605) (lf 909834889216999492) (lf 3288686605) (lf 3288686605)) (lf 122610245066907) (lf 3449251) (lf 139652607492186))) (node (node (node (lf 13221798021) (lf 9150639022727563657306) (lf 13221798021) (lf 13221798021)) (lf 1040447) (lf 125909249589412) (lf 3359091)) (node (node (lf 10256777044239291973655) (lf 8560027917512914272268) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 129207314768067) (lf 893029) (lf 1736788)) (node (node (lf 14966841503) (lf 7305703371390492999706) (lf 14966841503) (lf 14966841503)) (lf 14698602707) (lf 8121147495) (lf 9150539923744552026166)) (node (node (lf 11879702695) (lf 8781650092559614853200) (lf 11879702695) (lf 11879702695)) (lf 1826911) (lf 3162407) (lf 131957099724906))) (node (node (node (lf 1433745) (lf 9150666050922397696102) (lf 1433745) (lf 1433745)) (lf 13356277955) (lf 131407143526567) (lf 3441021)) (node (node (lf 1677910025) (lf 828747003763834900) (lf 1677910025) (lf 1677910025)) (lf 936861435992506508) (lf 132507192058063) (lf 139651667968076)) (node (node (lf 11476967587) (lf 7305793446681575456800) (lf 11476967587) (lf 11476967587)) (lf 6376054807) (lf 16577781975) (lf 117661435084876)) (node (lf 450611) (lf 140202699612375) (lf 3350935) (lf 8634058123372137234508))) (node (node (node (lf 10805715081) (lf 5682263782215928414216) (lf 10805715081) (lf 10805715081)) (lf 125908377182403) (lf 132506789404901) (lf 9371765728147973521432)) (node (node (lf 6107160603) (lf 7231844335302459260950) (lf 6107160603) (lf 6107160603)) (lf 13893198023) (lf 62129856913489) (lf 131956025983066)) (node (node (lf 127005875298467) (lf 7305703380186586021930) (lf 127005875298467) (lf 127005875298467)) (lf 5839167513) (lf 1720444884563640382) (lf 136353669906516)) (node (lf 101167016476820) (lf 12986944728738600452128) (lf 3244369) (lf 9150548947436481200212)))) (node (node (node (node (lf 2483101701) (lf 9150593984532266614870) (lf 2483101701) (lf 2483101701)) (lf 16711622839) (lf 8634112179769926238370) (lf 3539301)) (node (node (lf 10268876947) (lf 7305586270103599759372) (lf 10268876947) (lf 10268876947)) (lf 126458200178887) (lf 130857656139946) (lf 9150611964845915668504)) (node (node (lf 2080595991) (lf 7674737329858134196246) (lf 2080595991) (lf 2080595991)) (lf 1008921229322190992) (lf 2023651) (lf 119858981978166)) (node (node (lf 1351139265060618276) (lf 7305793463174249873470) (lf 1351139265060618276) (lf 1351139265060618276)) (lf 120410617757850) (lf 3162383) (lf 131956428636256))) (node (node (node (lf 10201669764) (lf 9150612004428334268512) (lf 10201669764) (lf 10201669764)) (lf 140200551833759) (lf 61029942616135) (lf 3252619)) (node (node (lf 100615985488019) (lf 8560081960708442816524) (lf 100615985488019) (lf 100615985488019)) (lf 1053962173263995074) (lf 69826572574827) (lf 1867876)) (node (node (lf 270353) (lf 8560172040397571784730) (lf 270353) (lf 270353)) (lf 14698569875) (lf 8523800663) (lf 9371909859828724056118)) (node (lf 12819226795) (lf 69825364451415) (lf 3375405) (lf 139654083887216))) (node (node (node (lf 1695919) (lf 9372063014101892137072) (lf 1695919) (lf 1695919)) (lf 13624729795) (lf 131407143297191) (lf 3359103)) (node (node (lf 84122774184073) (lf 7010555462912068419604) (lf 84122774184073) (lf 84122774184073)) (lf 5436465223) (lf 140203773485287) (lf 125358553464916)) (node (node (lf 12013854883) (lf 7674737335355692335136) (lf 12013854883) (lf 12013854883)) (lf 122609976631447) (lf 2039929) (lf 126457528238156)) (node (lf 1466531) (lf 140202699579551) (lf 3473729) (lf 8634085144969901506636))) (node (node (node (lf 14027071633) (lf 5903633718300100444168) (lf 14027071633) (lf 14027071633)) (lf 125908377182341) (lf 1117024664621465828) (lf 123155503644696)) (node (node (lf 119857371898002) (lf 6493992586751244533782) (lf 119857371898002) (lf 119857371898002)) (lf 16040714439) (lf 13577312605488510795824) (lf 131956428636256)) (node (node (lf 126456052375714) (lf 8560172049193664806954) (lf 126456052375714) (lf 126456052375714)) (lf 8120967253) (lf 140203773386943) (lf 125358687682646)) (node (lf 11437512784544503578646) (lf 123709957996704) (lf 3490133) (lf 8412724220483030745172))))) (node (node (node (node (node (lf 548869) (lf 8855464092651374805076) (lf 548869) (lf 548869)) (lf 105015642841255) (lf 7181475939) (lf 3490139)) (node (node (lf 10403094675) (lf 6493992579054663139336) (lf 10403094675) (lf 10403094675)) (lf 8412670172895966150788) (lf 136355549880548) (lf 136349643374616)) (node (node (lf 2214813709) (lf 8781442895090918227990) (lf 2214813709) (lf 2214813709)) (lf 12396644407632502292496) (lf 132507124957360) (lf 136354743648356)) (node (node (lf 7181000739) (lf 7674737344151785357360) (lf 7181000739) (lf 7181000739)) (lf 52233044189211) (lf 1148553160883421374) (lf 139652339056726))) (node (node (node (lf 11074084997) (lf 9150666042126304673878) (lf 11074084997) (lf 11074084997)) (lf 3422904347) (lf 128108474425541) (lf 3457387)) (node (node (lf 14295441557) (lf 8559982881516640485388) (lf 14295441557) (lf 14295441557)) (lf 120410416455883) (lf 7315742821) (lf 1490998)) (node (node (lf 12819112095) (lf 7010483408616565243930) (lf 12819112095) (lf 12819112095)) (lf 6107603027) (lf 1728691) (lf 131953610063926)) (node (node (lf 4228259887) (lf 8560199085085080240196) (lf 4228259887) (lf 4228259887)) (lf 761947) (lf 3326223) (lf 131956697071716))) (node (node (node (lf 112159850864772) (lf 9372063005305799114848) (lf 112159850864772) (lf 112159850864772)) (lf 4228259873) (lf 108203214782563847118798918) (lf 3473785)) (node (node (lf 963870386017198226) (lf 8560145011103226118156) (lf 963870386017198226) (lf 963870386017198226)) (lf 100344827939109294114947140) (lf 110621361578709332299202606) (lf 2080894)) (node (node (lf 88521290481808) (lf 7231916398394055458848) (lf 88521290481808) (lf 88521290481808)) (lf 14295908548) (lf 17114800375) (lf 9371972910223507357750)) (node (lf 8781505959783715651750) (lf 140202833862875) (lf 3424567) (lf 8486457149184428113996))) (node (node (node (lf 3288473609) (lf 855780694075883568) (lf 3288473609) (lf 3288473609)) (lf 1613893) (lf 9076870068535266164902) (lf 1245208)) (node (node (lf 720660063086346376) (lf 8781505944386189901844) (lf 720660063086346376) (lf 720660063086346376)) (lf 6375989319) (lf 140203773452495) (lf 119861129461846)) (node (node (lf 1351717) (lf 8560081973902582349860) (lf 1351717) (lf 1351717)) (lf 999917328870719638) (lf 136905708339384) (lf 117661971955796)) (node (lf 12416606357) (lf 9371954918370892693662) (lf 3227975) (lf 8855473095452583051340)))) (node (node (node (node (lf 1204357) (lf 9150639019429028773972) (lf 1204357) (lf 1204357)) (lf 7010591510958326464662) (lf 15369789635) (lf 3408225)) (node (node (lf 12013723795) (lf 8781505937789120135176) (lf 12013723795) (lf 12013723795)) (lf 1468229559387742274) (lf 13355938164705535475754) (lf 8412670144302153367576)) (node (node (lf 1279072873855795220) (lf 7674701301061115166742) (lf 1279072873855795220) (lf 1279072873855795220)) (lf 132505178595533) (lf 974947) (lf 136355146301546)) (node (node (lf 15704899755) (lf 909831590682116158) (lf 15704899755) (lf 15704899755)) (lf 12765570287955624935450) (lf 3318163) (lf 128657491050586))) (node (node (node (lf 13221601413) (lf 8855473103149164445786) (lf 13221601413) (lf 13221601413)) (lf 172626681348122) (lf 127558718603460) (lf 3408241)) (node (node (lf 47832447000599) (lf 7305631306099873546252) (lf 47832447000599) (lf 47832447000599)) (lf 129207314784459) (lf 7584194637) (lf 136351656640566)) (node (node (lf 14966579355) (lf 7305676349792728727578) (lf 14966579355) (lf 14966579355)) (lf 14698586323) (lf 958549) (lf 8043699250522946633782)) (node (node (lf 7449468967) (lf 8781695121958818873412) (lf 7449468967) (lf 7449468967)) (lf 6241820749) (lf 3375389) (lf 131956831289446))) (node (node (node (lf 647215) (lf 9150666049822886068324) (lf 647215) (lf 647215)) (lf 21475229728) (lf 131407277777063) (lf 3375485)) (node (node (lf 18143619768341) (lf 5903633724897170210836) (lf 18143619768341) (lf 18143619768341)) (lf 112713566560397) (lf 132507192090831) (lf 125358016593996)) (node (node (lf 123156108083344) (lf 7305766425083811184672) (lf 123156108083344) (lf 123156108083344)) (lf 14295793812) (lf 17114783975) (lf 9150666024534118629430)) (node (lf 11879694480) (lf 123710025162911) (lf 3473723) (lf 8412679180088710447180))) (node (node (node (lf 10805715085) (lf 6051162634893771505672) (lf 10805715085) (lf 10805715085)) (lf 55530505150469) (lf 66527500755045) (lf 139648178307096)) (node (node (lf 828750302635262088) (lf 828747003898052630) (lf 828750302635262088) (lf 828750302635262088)) (lf 14027448519) (lf 8855513644349823500462) (lf 131955757547606)) (node (node (lf 1368103) (lf 909828290939273254) (lf 1368103) (lf 1368103)) (lf 9076798001593970114710) (lf 208914994790492) (lf 126458065109076)) (node (lf 1515669) (lf 6510338081) (lf 3457357) (lf 9150666036628746534988)))) (node (node (node (node (lf 1597587) (lf 8855419057754612645974) (lf 1597587) (lf 1597587)) (lf 9076653869361651826838) (lf 15504007331) (lf 3424613)) (node (node (lf 7748434236364146507923) (lf 6051207673089068548108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 117661570228418) (lf 131407411765419) (lf 8486511163792654336024)) (node (node (lf 2214846487) (lf 8191237156723686408214) (lf 2214846487) (lf 2214846487)) (lf 132505178579089) (lf 811059) (lf 112162400469046)) (node (node (lf 7315267627) (lf 1071964475802632260) (lf 7315267627) (lf 7315267627)) (lf 122060489244874) (lf 3482023) (lf 125359358771296))) (node (node (node (lf 145136608681988) (lf 9150666044325327929434) (lf 145136608681988) (lf 145136608681988)) (lf 8523341879) (lf 127558718357668) (lf 3424627)) (node (node (lf 100615582834835) (lf 8560054939110678544396) (lf 100615582834835) (lf 100615582834835)) (lf 981897982156300482) (lf 893005) (lf 1753174)) (node (node (lf 1318945) (lf 1044936278955327514) (lf 1318945) (lf 1318945)) (lf 14430134467) (lf 8121147479) (lf 9371900852629469298742)) (node (lf 12819243183) (lf 53332690034775) (lf 3227943) (lf 136355146301546))) (node (node (node (lf 1695889) (lf 9372063008604333998182) (lf 1695889) (lf 1695889)) (lf 13624713411) (lf 127008828350631) (lf 3473789)) (node (node (lf 1677893641) (lf 7010456383720266088468) (lf 1677893641) (lf 1677893641)) (lf 114362968260748) (lf 132507192058031) (lf 117661971955796)) (node (node (lf 12013838499) (lf 7674728328156437577760) (lf 12013838499) (lf 12013838499)) (lf 5839052823) (lf 16577781943) (lf 119860458373196)) (node (lf 417827) (lf 140202699612367) (lf 3375425) (lf 8855419052257054507084))) (node (node (node (lf 11879456905) (lf 5903624711100845686792) (lf 11879456905) (lf 11879456905)) (lf 125908377247941) (lf 136904835916005) (lf 116558433779736)) (node (node (lf 6107127827) (lf 7305631311597431685142) (lf 6107127827) (lf 6107127827)) (lf 14966972619) (lf 62129856716849) (lf 136354072559706)) (node (node (lf 127005875364007) (lf 8560081977201117233194) (lf 127005875364007) (lf 127005875364007)) (lf 8120967255) (lf 1720444884563509310) (lf 139652204838996)) (node (lf 1499191) (lf 123710025113761) (lf 3293521) (lf 8265123246295321624660)))) (node (node (node (node (lf 4630618117) (lf 9371972927815693402198) (lf 4630618117) (lf 4630618117)) (lf 136901614297241) (lf 1876069) (lf 3359079)) (node (node (lf 117108257235091) (lf 8781325796003048243212) (lf 117108257235091) (lf 117108257235091)) (lf 1663051) (lf 130857655943338) (lf 9150620972045170425880)) (node (node (lf 4228112407) (lf 8781541974282720559126) (lf 4228112407) (lf 4228112407)) (lf 1080978823360118928) (lf 2023635) (lf 123157516910646)) (node (node (lf 1351139265060618252) (lf 8560172060188781084734) (lf 1351139265060618252) (lf 1351139265060618252)) (lf 999919527894007962) (lf 3211535) (lf 136354475212896))) (node (node (node (lf 10201727113) (lf 9371972933313251541088) (lf 10201727113) (lf 10201727113)) (lf 105015575691422) (lf 61029942616103) (lf 3375481)) (node (node (lf 118209782145171) (lf 855785093665898508) (lf 118209782145171) (lf 118209782145171)) (lf 1053962173398212802) (lf 62129856929871) (lf 1884262)) (node (node (lf 794657) (lf 7674737332057157451802) (lf 794657) (lf 794657)) (lf 8043744303020015894674) (lf 8523800631) (lf 8855419040162426601526)) (node (lf 16040452267) (lf 105784551419033653416149022) (lf 3391789) (lf 139654620758136))) (node (node (node (lf 113261375897744) (lf 1071933684980760588) (lf 113261375897744) (lf 113261375897744)) (lf 14161600707) (lf 9076870068535266394310) (lf 3383707)) (node (node (lf 101715631349911) (lf 7305703368091958116372) (lf 101715631349911) (lf 101715631349911)) (lf 6376005711) (lf 131407411994831) (lf 128657088397396)) (node (node (lf 15235080355) (lf 8781541979780278698016) (lf 15235080355) (lf 15235080355)) (lf 135804653068487) (lf 8121147497) (lf 128656551526476)) (node (lf 1466515) (lf 9371954918371161194702) (lf 3522881) (lf 9150593979034708475980))) (node (node (node (lf 14027202705) (lf 828744803935240200) (lf 14027202705) (lf 14027202705)) (lf 1026937276964839618) (lf 1117024664621465828) (lf 125354526933016)) (node (node (lf 14631026843) (lf 6494019608349008805910) (lf 14631026843) (lf 14631026843)) (lf 16040845519) (lf 13577312604388730732592) (lf 136354475212896)) (node (node (lf 126456052433063) (lf 8781541985277836836906) (lf 126456052433063) (lf 126456052433063)) (lf 6510256153) (lf 140204243271902) (lf 126458199326806)) (node (lf 101717107957927) (lf 123709957996704) (lf 3359067) (lf 8486511196778003169364))))) (node (node (node (node (node (lf 548883) (lf 9150611997831264501844) (lf 548883) (lf 548883)) (lf 105015642841239) (lf 7181492323) (lf 3244383)) (node (node (lf 12013707411) (lf 6494019600652427411464) (lf 12013707411) (lf 12013707411)) (lf 1026937276964839556) (lf 1925227) (lf 139648178307096)) (node (node (lf 6241394715) (lf 855785094336987158) (lf 6241394715) (lf 6241394715)) (lf 12396716465226540220432) (lf 132507124760752) (lf 139653278580836)) (node (node (lf 129204361715875) (lf 8781541988576371720240) (lf 129204361715875) (lf 129204361715875)) (lf 52232909840411) (lf 3187075) (lf 123159932829786))) (node (node (node (lf 13221568645) (lf 9372062999808240975958) (lf 13221568645) (lf 13221568645)) (lf 172627486720042) (lf 128108474425509) (lf 3285391)) (node (node (lf 14295408773) (lf 6493974566855176880140) (lf 14295408773) (lf 14295408773)) (lf 129206509478091) (lf 7315742797) (lf 119858981978166)) (node (node (lf 14966595743) (lf 7305631313796454940698) (lf 14966595743) (lf 14966595743)) (lf 6107619411) (lf 135255098540210) (lf 136351656640566)) (node (node (lf 7449485359) (lf 8560226106682844512324) (lf 7449485359) (lf 7449485359)) (lf 6510321749) (lf 3227927) (lf 136354743648356))) (node (node (node (lf 13691388045) (lf 9150621013826612281444) (lf 13691388045) (lf 13691388045)) (lf 21475344432) (lf 128108608643239) (lf 3539321)) (node (node (lf 963870386419859607) (lf 7453367388276404027404) (lf 963870386419859607) (lf 963870386419859607)) (lf 100344827939107644646129676) (lf 110621361574202983892762670) (lf 116561923440716)) (node (node (lf 123156108132504) (lf 7305703374689027883040) (lf 123156108132504) (lf 123156108132504)) (lf 14295908500) (lf 16712130791) (lf 8855473083357955145782)) (node (lf 1450033) (lf 123710025195679) (lf 3359035) (lf 8634031101774372962380))) (node (node (node (lf 5436088337) (lf 5460866824533992112136) (lf 5436088337) (lf 5436088337)) (lf 55530505150531) (lf 9076870067985174806694) (lf 112160387203096)) (node (node (lf 828750302635278484) (lf 8560172037099036901396) (lf 828750302635278484) (lf 828750302635278484)) (lf 7449731143) (lf 140203773452463) (lf 123159664394326)) (node (node (lf 15369281699) (lf 1071957877390688292) (lf 15369281699) (lf 15369281699)) (lf 1108007568553951382) (lf 16712122552) (lf 119860995244116)) (node (lf 1466533) (lf 9371950412022486253726) (lf 3260743) (lf 9371981929517390020684)))) (node (node (node (node (lf 1335429) (lf 9150666041026793046100) (lf 1335429) (lf 1335429)) (lf 9076653869361651925158) (lf 15369789603) (lf 3514795)) (node (node (lf 14161207443) (lf 828743704692031500) (lf 14161207443) (lf 14161207443)) (lf 1468229559387799623) (lf 13355929156955920744490) (lf 8486457120597125791768)) (node (node (lf 1279072873855795212) (lf 8191210135125922136086) (lf 1279072873855795212) (lf 1279072873855795212)) (lf 132506252353743) (lf 974931) (lf 136355548954736)) (node (node (lf 15704875170) (lf 999903583229689918) (lf 15704875170) (lf 15704875170)) (lf 12765561280206010400794) (lf 3326211) (lf 131956025983066))) (node (node (node (lf 11074183301) (lf 9150621008329054142554) (lf 11074183301) (lf 11074183301)) (lf 1564735) (lf 127558718603428) (lf 3457393)) (node (node (lf 10256632915856673923090) (lf 8191075021639542636556) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 129206509461699) (lf 925805) (lf 139650191573046)) (node (node (lf 12819095703) (lf 7453250302382673575962) (lf 12819095703) (lf 12819095703)) (lf 14295916739) (lf 2023543) (lf 8043735279319965663286)) (node (node (lf 7449600047) (lf 7674755370644922777670) (lf 7449600047) (lf 7449600047)) (lf 761941) (lf 3473693) (lf 136354877866086))) (node (node (node (lf 1216014783430770704) (lf 9372063007504822370404) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 4765294659) (lf 128108608413863) (lf 3391869)) (node (node (lf 1677910037) (lf 828744804740546580) (lf 1677910037) (lf 1677910037)) (lf 114912724033677) (lf 132507192090799) (lf 131955086458956)) (node (node (lf 2886000675) (lf 7674701306558673305632) (lf 2886000675) (lf 2886000675)) (lf 1761367) (lf 17114783959) (lf 9372062982216054931510)) (node (lf 16107577518) (lf 140202833862863) (lf 3506491) (lf 9371909871923351961676))) (node (node (node (lf 11879456909) (lf 6272523563778688778248) (lf 11879456909) (lf 11879456909)) (lf 11953940561512599404548) (lf 66528037642343) (lf 100065759117336)) (node (node (lf 1269787) (lf 7674539171474529533974) (lf 1269787) (lf 1269787)) (lf 14966989007) (lf 9372026984762097385646) (lf 136353804124246)) (node (node (lf 1324114368627269666) (lf 1071957877524906022) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 6510272597) (lf 2089087) (lf 128657088397396)) (node (lf 12416491669) (lf 53332689952801) (lf 3490125) (lf 8412679184486756958292)))) (node (node (node (node (lf 1597603) (lf 9150566962934502342742) (lf 1597603) (lf 1597603)) (lf 9076653868811560468630) (lf 15772442819) (lf 3457381)) (node (node (lf 1220629) (lf 6272568601973985820684) (lf 1220629) (lf 1220629)) (lf 126457663250626) (lf 129207851638955) (lf 8855446045267516456984)) (node (node (lf 4228128799) (lf 8560172038198548529174) (lf 4228128799) (lf 4228128799)) (lf 132506252353681) (lf 679987) (lf 116560447045686)) (node (node (lf 2885984269) (lf 1071965575314260038) (lf 2885984269) (lf 2885984269)) (lf 122060489244826) (lf 3383707) (lf 126458870415456))) (node (node (node (lf 83572548509828) (lf 9372063002007264231514) (lf 83572548509828) (lf 83572548509828)) (lf 8523341879) (lf 1892455) (lf 3473779)) (node (node (lf 100615985504407) (lf 7010555458514021908492) (lf 100615985504407) (lf 100615985504407)) (lf 1053955576194228418) (lf 1957999) (lf 1785946)) (node (node (lf 270367) (lf 8191210137324945391642) (lf 270367) (lf 270367)) (lf 14430134419) (lf 8121147447) (lf 8412679167994082541622)) (node (lf 16040468655) (lf 69825498701915) (lf 3260711) (lf 139653681234026))) (node (node (node (lf 1433759) (lf 9150666053121420951658) (lf 1433759) (lf 1433759)) (lf 14161584323) (lf 135805726941383) (lf 3506557)) (node (node (lf 2214797321) (lf 828750302298767380) (lf 2214797321) (lf 2214797321)) (lf 112713499443340) (lf 140203907735759) (lf 119860995244116)) (node (node (lf 15235063971) (lf 8191237162221244547104) (lf 15235063971) (lf 15235063971)) (lf 52232641372183) (lf 16577650871) (lf 123158993305676)) (node (lf 417811) (lf 140202699612319) (lf 3408193) (lf 9150566957436944203852))) (node (node (node (lf 14026940553) (lf 828743704423596040) (lf 14026940553) (lf 14026940553)) (lf 117111747289221) (lf 136905372803303) (lf 117657945423896)) (node (node (lf 120407194820755) (lf 7674566193072293806102) (lf 120407194820755) (lf 120407194820755)) (lf 16040714443) (lf 13577312605488510992464) (lf 126458870415456)) (node (node (lf 100067236438178) (lf 882806693443436586) (lf 100067236438178) (lf 100067236438178)) (lf 6510272537) (lf 140204310388959) (lf 119861129461846)) (node (lf 34638307581975) (lf 15101313232) (lf 3342673) (lf 8855419056655101018196)))) (node (node (node (node (lf 4630814725) (lf 8855473100950141190230) (lf 4630814725) (lf 4630814725)) (lf 16711622809) (lf 107598678076773038304280644) (lf 3359083)) (node (node (lf 14295408787) (lf 828747003226963980) (lf 14295408787) (lf 14295408787)) (lf 50033081294923) (lf 129207784521898) (lf 9150638986443679940632)) (node (node (lf 6375596055) (lf 8191291199919214952470) (lf 6375596055) (lf 6375596055)) (lf 1080987069898653840) (lf 2023603) (lf 125356540198966)) (node (node (lf 1351139264657915916) (lf 8781532989073698357310) (lf 1351139264657915916) (lf 1351139264657915916)) (lf 6510321755) (lf 3244303) (lf 139653010145376))) (node (node (node (lf 1155085) (lf 9150621011627589025888) (lf 1155085) (lf 1155085)) (lf 139650796011694) (lf 57731273252903) (lf 3408249)) (node (node (lf 118209782210711) (lf 1044936278015803404) (lf 118209782210711) (lf 118209782210711)) (lf 44535388921925) (lf 69826572574823) (lf 1917034)) (node (node (lf 6509830169) (lf 8560199061995336056858) (lf 6509830169) (lf 6509830169)) (lf 5704818709) (lf 7986798679) (lf 9150566945342316298294)) (node (lf 12819226791) (lf 105785658228184424395685918) (lf 3457325) (lf 8043735291414593568844))) (node (node (node (lf 1187857) (lf 792721503199559712) (lf 1187857) (lf 1187857)) (lf 15235342531) (lf 9076870068535266394278) (lf 3408255)) (node (node (lf 101715094462601) (lf 1044936278552674324) (lf 101715094462601) (lf 101715094462601)) (lf 7449747535) (lf 131407411994799) (lf 131955623329876)) (node (node (lf 12013887651) (lf 8191291205416773091360) (lf 12013887651) (lf 12013887651)) (lf 122609976533143) (lf 1693419988264583272) (lf 131955086458956)) (node (lf 12282388643) (lf 8265145767599913156766) (lf 3547567) (lf 8634103159368411021388))) (node (node (node (lf 1543675923) (lf 7010438362724686807048) (lf 1543675923) (lf 1543675923)) (lf 954875284410613892) (lf 131957033582820) (lf 126454038577176)) (node (node (lf 14631002258) (lf 8781415873493153955862) (lf 14631002258) (lf 14631002258)) (lf 1712209) (lf 132507192074449) (lf 126459138850916)) (node (node (lf 1400875) (lf 855785096081817648) (lf 1400875) (lf 1400875)) (lf 8120868889) (lf 140204243271870) (lf 128657222615126)) (node (lf 105015777091751) (lf 15101198496) (lf 3391835) (lf 8634085149367948017748))))) (node (node (node (node (node (lf 548899) (lf 9150621005030519259220) (lf 548899) (lf 548899)) (lf 100617327796375) (lf 15504023779) (lf 3318163)) (node (node (lf 14161191059) (lf 855785093397463048) (lf 14161191059) (lf 14161191059)) (lf 1468220762757849154) (lf 61030076604459) (lf 9150503878454858579992)) (node (node (lf 1812111373) (lf 909828289865531414) (lf 1812111373) (lf 1812111373)) (lf 12396716473473078771728) (lf 132506722107568) (lf 131956831289446)) (node (node (lf 11678343330) (lf 882809992917844030) (lf 11678343330) (lf 11678343330)) (lf 12765570287955625001034) (lf 3195139) (lf 125358956118106))) (node (node (node (lf 10000375941) (lf 8412724223781565628506) (lf 10000375941) (lf 10000375941)) (lf 172627486720026) (lf 125909316706469) (lf 3309935)) (node (node (lf 954846693886673028) (lf 828750301761896460) (lf 954846693886673028) (lf 954846693886673028)) (lf 120410282221763) (lf 893035) (lf 128655075131446)) (node (node (lf 10671579287) (lf 7674566195271317061658) (lf 10671579287) (lf 10671579287)) (lf 6107586627) (lf 991349) (lf 139650191573046)) (node (node (lf 3154468903) (lf 8781587035567761784900) (lf 3154468903) (lf 3154468903)) (lf 6510321741) (lf 3277079) (lf 139653278580836))) (node (node (node (lf 13691363460) (lf 8855491123045232099428) (lf 13691363460) (lf 13691363460)) (lf 21475344416) (lf 135805726957799) (lf 3187075)) (node (node (lf 963870386419851410) (lf 7674737324360576057356) (lf 963870386419851410) (lf 963870386419851410)) (lf 100344827939109294114897932) (lf 132507192090855) (lf 117661435084876)) (node (node (lf 123156108132496) (lf 8560081971703559094304) (lf 123156108132496) (lf 123156108132496)) (lf 117112082825364) (lf 16712130775) (lf 9150620988537844842550)) (node (lf 925745) (lf 123710025162959) (lf 3391803) (lf 9150539935839179931724))) (node (node (node (lf 5436219409) (lf 5682227753418909384712) (lf 5436219409) (lf 5436219409)) (lf 55531042021443) (lf 1908841) (lf 123155503644696)) (node (node (lf 828746454143238280) (lf 7674737328758622568468) (lf 828746454143238280) (lf 828746454143238280)) (lf 7449862223) (lf 9372026984762366017742) (lf 126458199326806)) (node (node (lf 15369281669) (lf 855785095410728998) (lf 15369281669) (lf 15369281669)) (lf 1108003719927611542) (lf 16712007864) (lf 123159530176596)) (node (lf 12013838485) (lf 1843297) (lf 3293511) (lf 8855491109851092566092)))) (node (node (node (node (lf 1597573) (lf 9372026969911710318676) (lf 1597573) (lf 1597573)) (lf 9076653869361651925142) (lf 15772475619) (lf 3375461)) (node (node (lf 12013756563) (lf 7010429357724455305228) (lf 12013756563) (lf 12013756563)) (lf 127008023044291) (lf 131407411962059) (lf 8855392002071987912728)) (node (node (lf 1279072873453092876) (lf 7305793441184017317910) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 132506252353741) (lf 974899) (lf 139654083887216)) (node (node (lf 3288686629) (lf 1044939579503476798) (lf 3288686629) (lf 3288686629)) (lf 122610245066955) (lf 3350935) (lf 136354072559706))) (node (node (node (lf 13221666949) (lf 8855491117547673960538) (lf 13221666949) (lf 13221666949)) (lf 516151) (lf 1044961022799544484) (lf 3482023)) (node (node (lf 10256777031044749778962) (lf 8781370831999322030092) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 129207314800843) (lf 7315693645) (lf 1671244)) (node (node (lf 14966579351) (lf 7010555466210603302938) (lf 14966579351) (lf 14966579351)) (lf 14295916691) (lf 8523817079) (lf 8855392018564662329398)) (node (node (lf 11879702699) (lf 8781587036667273412678) (lf 11879702699) (lf 11879702699)) (lf 761933) (lf 3490077) (lf 139653412798566))) (node (node (node (lf 1302673) (lf 8855491124144743727206) (lf 1302673) (lf 1302673)) (lf 5033746499) (lf 131407143526599) (lf 3416479)) (node (node (lf 2214797335) (lf 7010438369321756573716) (lf 2214797335) (lf 2214797335)) (lf 114362968260804) (lf 140203907735783) (lf 136353133035596)) (node (node (lf 11208532131) (lf 8191210140623480274976) (lf 11208532131) (lf 11208532131)) (lf 6376054855) (lf 17114783927) (lf 116561923440716)) (node (lf 16107577488) (lf 140202833862815) (lf 3522875) (lf 8412697194487219961932))) (node (node (node (lf 14026940557) (lf 6493884492663606050824) (lf 14026940557) (lf 14026940557)) (lf 125907840311491) (lf 66528037642341) (lf 9150404799263056248856)) (node (node (lf 745499) (lf 828750302432985110) (lf 745499) (lf 745499)) (lf 16040730831) (lf 9372022478413690945710) (lf 123159932829786)) (node (node (lf 100617059360931) (lf 7010555475006696325162) (lf 100617059360931) (lf 100617059360931)) (lf 8120885333) (lf 1720444884563640414) (lf 131955623329876)) (node (lf 1351829) (lf 6510223393) (lf 3178833) (lf 8855401042256591503444)))) (node (node (node (node (lf 106663500726404) (lf 8412724221582542372950) (lf 106663500726404) (lf 106663500726404)) (lf 12416639129) (lf 15772442787) (lf 3506533)) (node (node (lf 5704458261) (lf 6493929530858903093260) (lf 5704458261) (lf 5704458261)) (lf 126458200121538) (lf 130857656139978) (lf 8855464059666025971736)) (node (node (lf 6375612447) (lf 8781532967083465801750) (lf 6375612447) (lf 6375612447)) (lf 1080987069898670284) (lf 13651122103079349665842) (lf 117659958689846)) (node (node (lf 3288637453) (lf 1071967774337515594) (lf 3288637453) (lf 3288637453)) (lf 122060489179290) (lf 3178761) (lf 128657893703776))) (node (node (node (lf 9664798852) (lf 8855464099248444571744) (lf 9664798852) (lf 9664798852)) (lf 140200551833775) (lf 65428391796839) (lf 3539315)) (node (node (lf 118209782161559) (lf 7305703363693911605260) (lf 118209782161559) (lf 118209782161559)) (lf 1053962173398221003) (lf 62129856929895) (lf 1835104)) (node (node (lf 270361) (lf 8560145018799807512602) (lf 270361) (lf 270361)) (lf 14698569923) (lf 8523800679) (lf 8486466144289054965814)) (node (lf 11745452199) (lf 69825498701911) (lf 3309863) (lf 136355548954736))) (node (node (node (lf 1695903) (lf 9372026982006338224234) (lf 1695903) (lf 1695903)) (lf 15235326147) (lf 135805726941351) (lf 3539325)) (node (node (lf 88520954929301) (lf 7010483405318030360596) (lf 88520954929301) (lf 88520954929301)) (lf 114362968211596) (lf 140203907735727) (lf 123159530176596)) (node (node (lf 11476983971) (lf 8781532972581023940640) (lf 11476983971) (lf 11476983971)) (lf 122609976631495) (lf 9372063017957162926262) (lf 125358016593996)) (node (lf 1499315) (lf 140202699579599) (lf 3440961) (lf 8412724216084984234060))) (node (node (node (lf 11879587985) (lf 7010429355525432049672) (lf 11879587985) (lf 11879587985)) (lf 125907840311429) (lf 136905372803301) (lf 119856968712216)) (node (node (lf 10604470418) (lf 6272631657866327261206) (lf 10604470418) (lf 10604470418)) (lf 14966972615) (lf 13577312605488510992432) (lf 128657893703776)) (node (node (lf 126455515504802) (lf 1044936280029069354) (lf 126455515504802) (lf 126455515504802)) (lf 8120885273) (lf 140204310388927) (lf 123159664394326)) (node (lf 11437512784544503578662) (lf 15101313184) (lf 3424597) (lf 9150566961834990714964)))) (node (node (node (node (lf 9463472261) (lf 9371981935014948159574) (lf 9463472261) (lf 9463472261)) (lf 136351858475160) (lf 107598678076773038304280612) (lf 3391851)) (node (node (lf 10268876933) (lf 7010456379322219577356) (lf 10268876933) (lf 10268876933)) (lf 58829979623499) (lf 1071985919098699946) (lf 9150666008041444212760)) (node (node (lf 10805829787) (lf 8781587010278994346006) (lf 10805829787) (lf 10805829787)) (lf 1728595) (lf 1859795) (lf 126456051843126)) (node (node (lf 3288719403) (lf 7674737351848366751806) (lf 3288719403) (lf 3288719403)) (lf 6241869909) (lf 3260687) (lf 126459138850916))) (node (node (node (lf 630797) (lf 9150639026026098540640) (lf 630797) (lf 630797)) (lf 139650796011678) (lf 65428391780423) (lf 3424633)) (node (node (lf 819742003801809042) (lf 1071957875780075532) (lf 819742003801809042) (lf 819742003801809042)) (lf 59928551710733) (lf 69826438324327) (lf 1966192)) (node (node (lf 123705863954585) (lf 8560226083593100328986) (lf 123705863954585) (lf 123705863954585)) (lf 102762974726246480931749908) (lf 7986798647) (lf 8412724203990356328502)) (node (lf 16040452263) (lf 123710025195735) (lf 3359031) (lf 8265096220299510841420))) (node (node (node (lf 1140957193) (lf 101165808132128) (lf 1140957193) (lf 1140957193)) (lf 14161633475) (lf 8781695141208057757862) (lf 3441023)) (node (node (lf 101715094446217) (lf 8191210134026410508308) (lf 101715094446217) (lf 101715094446217)) (lf 5302214727) (lf 140203773485263) (lf 136353669906516)) (node (node (lf 15235113123) (lf 8781587015776552484896) (lf 15235113123) (lf 15235113123)) (lf 135804116066455) (lf 136905775456441) (lf 136353133035596)) (node (lf 12282388627) (lf 9371954918371161194654) (lf 3178821) (lf 8855464088253328293964))) (node (node (node (lf 1812127763) (lf 5903651732698609958920) (lf 1812127763) (lf 1812127763)) (lf 1026932878448541828) (lf 136355080093924) (lf 128653061865496)) (node (node (lf 119857371898002) (lf 7231916392896497319958) (lf 119857371898002) (lf 119857371898002)) (lf 62128917192781) (lf 132506789224625) (lf 128658162139236)) (node (node (lf 876587) (lf 1071957878195994672) (lf 876587) (lf 876587)) (lf 8120967193) (lf 140204243140798) (lf 131955757547606)) (node (lf 105015777091735) (lf 1859683) (lf 3440987) (lf 8855446078252865290324))))))
set_option maxRecDepth 524288 in
private def p19341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2aaa2d5ca450b552b0e204842c95830bb418a805a957f0c8c1c645ad8bd616b255ec54d0b052aee035805a95730adc15d825305ad165e14480338b2e00ca55bc40f092d0e46093808901ed03e61c880f8956b023c07b407380e62ace012803695630cc41df8392955f020c556c11f01ed2aae07b80fb01220e4a537c41714dd115622784550a492aa603b8142954f01540a14aa58a9e15ea4c5c077028601540e5425b84ba096c29241f583ea262a551c64d04f92a8619483428bff184c2ff8386953f13542bd462580aa189251ac06d14692a76096805a82930fcc0a44a9b8a9a0f242bf4a99825e02fa54bc4df0af52a56204842a8937132424d4a93836a072a548c1cb00b20c62547c13104752a360d9813114c92a2e265805a951306cc0e54a87806209f2538c12d14e12a1632682809507102424e4a81948a192a53fc01504fd29f60a98168860b166418245178b9e145a52bca57047529ee11189d694f30be41ef4035804600d253bc23d0476153452bc1c10af526de12682888cb715342bd46578bb615aa32aca0f070d0b3603782cd0085194e2b5864f8bb6091a326c25704aa1492323c54d0c830f242bd4639858618ce2f6865084271554106420b84161474109462f80d6050a313c11914ad0d8e1b183648c470bfc4db433f8a560cfa2aec5270ab910862948420883b14a420e441f8a52107a309c6410c65170e32085c28c1b190430945dd8c9e19322ddc64f0b75162631c85888b33191c2cc45db8bba176a2e7c5dd0b9d180e30686028bf318342fc45ed8c1a17b22d7c60d0b5d187631786228bd718bc2f546158c5e18522c6c65b0b19186e32d861c8c13196c30d45d18ba21822303c6070c4d15ae32b856a8ca319542b5464d8c9a15aa325c64b0ad518de329856a8c6b19442b545178c6e145a318c6350a2d163631885168013163400445898b12002253ac5470ac9282e2a28a0a93ff09644ff49f3804627ca539c075140129c60e08a4a8b6b048406b85b494df105400b45bd8c5e16f2536c5470ac129ae0148a6980d601024b5c12507c9241e264858083eb25ac0fa890694cf053c0b44a6580f60bb402d45978bc2165a2cfc1af00b50136026859f015d298e0d8805a94c30bb41f243058bde0c124f8c1ed041d0fb61f689f08b331664026459b842e083a2c3c009009a166c2c34a5f836a13ba2f4c5d10bd127c6026830713e2166252ec1b50a0128f60a78a3c94b706cc1204a298a4e28a252cc2310489295e08e811b144a089c32e85c78c9e171a52ac06d0395163e036858e8beb18fc2eb45858b0a17d2529c55d14a315ac31e864f0c9928ce0d88a32945314bc2ae45fd8c9e17f22e2c5c50cb628a231fc6410c7d16862d0804c8b2b09142ca85c493a311ac4e84a4f83a208d41134a4d80d628d232cc65b0cb22892525c2ef00b501a617d83e0803f01a400f4a49825a07fc05f4a47804600e22d9c6390b65291632d85c493af145c2b589d70c6128ee2d885728b6f149c51285b18ad6275c32c45a38a2e28ec307458f8052010200fc01f0081162e2f48585809a163c2d140038b6216dc2c2858b0b2e179c001459d8b3a0132001c0030065290e02682890b3a178e31c85e294830bcc1f2414d829a05b251fc07f0159280601180368b4b167c02640ad815a01322cfc5a50c721672056c59f140202b2001c003051128f60de81fd02e919260de82108bc3191c2f0459b8c92166a312c04f039516d604080be8b4f169c31285b49477196c318461f8cba193c30f4a398372062a51bc08901fd28d601380409467053c0ba4a31837a28be0a781768c5b13dc2c9c5930c5928b601289e8938f0bdc1f2423f8a5e271a11ec23f00aa08f2515c4cf0af905660ac815b0a4928a62e98246944f02dc108410b81de042a512c52f0ae5283650685c48b2318fc2c885d70489288e03c8146943315ac1f88a190c9928862a482190ac9287e0a980168b2b16542e94a1d8a7615ca50dc24703f216fe2e9865b0b7d2866327860a942f028c1a24a15815607e2319c6330a2d17de32085f68bf717ec32d85aa9427150c2be4a118c0618342e64a0f8cb617ea506c65b0c75282e23a8560941301dc0e54a078b22170c0fc44198a4a00440098418863b06e40c34317862e014c18e4a058016004c13e4a0382a2061a4f7c25913dd17962f28a018c4a169a0aac56b0c261904328415382a6055429243638aa20d8c178829493ff0bc414949fd85e60aea4fdc5010a0e06d417d805a93f3021c19d49f78a32147c1b241e784aa095c0f385248297035c04080a6828b052c027814493eb150c2b249f380e600da4f8c6470bdd27be17882b286d30da428d836293db0d941b1855113d5279612989e493d70bac1efc25105290f6e1ef805707b527a603a803693cf0bac14a49e58592278e17482b293c30bac14949df8ad60914326864f0ba927760b38165002d276e1d0829f094a27661c3856b0bf6275e32d864a93ab06ec0c549d382ae061a4e8c5270aba107c4e7c63d0c23193c30849cd8ad616f431786529397148c28d81270252083a4e4c3a1053e0e324e3c55d0ae218ec4e2c65b0cb1270e10d856481f3024407c49c1865a0cbc00b49bf895a071c27d49bd83a208bc11249bb873a0ecc4dcc325070d26de25583a7058526d638b83730e3526ce0e384ad0331) (ReplayFast.packedGroup 6 0x112000c00100052e6617d81310af20f82423c54d06620f441b047e787a22c4a3efc7df0fce12ac25487dc8fcf1f7c42384af0fcd1f7e25084a509461f7a429c53d0a6614e44294b97972a1ebc25b87b4972b12f425c87a89727154c203845a97231b0423686ba971f15541ae8210971b09a435749c786ae271a5c5c32b07292e260958ae682170e8c0854b878a4a19345c2c413002d2e0e12889e08e77112439d4aa584822a9411d44e9882a0aa424b44e789ce01642744b81805601025bfc4af0839184629884010c2215725bec1e908612de619d852496ef071c1254b698aaa08525adc51b06892d462158b4f8a3e0d225a0c273080e10aa568c3bb0ba216a20d3c17f137905360d3814c8cb319645144acb8a86158254ec407085921fe28f851906cd21c62418481080e10c2231c4010839117e231851908bd21a6214816890cf14bc2b748658556125a427c2311449165e08c8b40800f001c4398865020621c2003c00710d2041c43f4007821204044334001800e00042cb482f8a86158a415c32906cd20861198a1d048a1fd62ed86608fdf101c23044958926125422d416d807604fc02d4003800605b23f1c5bf048d009601280388e93003c00a874593820d1a39dc2f90529190626d840f08b5173612982b28b97153c2be45a182b205d2260c333057f098429242058b421302086c7ef1536191c0e085310e8a14d439d86410472213c26f805b040a20ac2e5822d0792143c286852701de089c2e685cf0b5e180c2b5838d0536043415f87e28e8b1fbc54d85350a62191c39d8641047208142e5822d0a1e143429384e309b220bc07782270b9a173c2d786030ad60e3414d8a9b0c8e070402d83c9021a1f9c15fc31107f22aec169410d857e2b44086473b8b961fbc54d822d16ed08163f78a9b045a0f242878b1301da089c2e385d5040919063a284d90e9108163f78a9b07922c4c094822d0a5a081432045cb8fde2a6c11683c90a6214d4287852d0a1615a422787f507022c4c07682270b96171c30e85d50e7608161028acb048d08163f7852d06620f24589864715620bd454d8129038208141b58b6904b2136402d8311056908163f7864705ea2a6c0e0852d040a2a741888525103b0bd424782610569204e1c88364889f0f243238a9b15e22d345ad83f50b6a08141948361068627ac22785248feb0e8c1d687f48fdf14c4299852d103a2d4440983c30afe15ec11684b509b220845bb8569169e0cac1d687ee969f143c2858395072603b414d8227169e12225bbc50f0a4e2d125a8c5310a662074287852d0a1a142c5bb8b7916a215ea5bdc6370c3a12225bcc22d076203bc11385cd0c060e8c1c44b778a66142c296850f0a6220742be8b51896a13645a846018c3a18025a8c82101de2d4239dc647096a1d1439d84d915621d2414d84888c2318f4308841c8bf70e242fd810c96eb133c5b9c54b0af52dc61948b6f8aaa14925b6c54908fa15825b5c40308392da619883930b5a0daa586c40915062c3424b4b07885a10ac0188b0696cf12cc01f82c78c6e17ac16346338aaa0d82311c3a70c66188a5b2c4b7080a12225b1c233048d2d86015804687e30ec41f84b5f845a28ae2a58a2a96af12945ab4b5d880214a44eb4b5b86520f245acc54d06c923564e2857091a3131c281488d91aa2344081888c8b43181c2d0492d81de24b250ac54114292d5e201817f053e1232496c17f053e24b25aac5c3015207e25a9c4770ac113d631b859309e92d46253817f0456122c5a7c61d0b9518b6316863691af18dc30a841c9153187424545b18b6215c244fc6370b2613e2447c89f111e235c08388a8940f171c2e04923940e197a44fc89f12452a060778a81044d2d361e483f6943714d40e8822f1435234e2648504913f234c084889e911f0404081888e969706dc0ab8176969306c45174b47894e12fc2ee865d16792d16253817f0c9629141124b4382ba057c2924b4180fe013259fc3e9077925561f483ef12a92cf629b85709677048c02d4b3980ee2cde092805a9647048c5914b3580262c6c4e080a6966712a458a4b3188da11ac3d146598cb218ea210c46f0842273e4e7855c965f071c4ef4b2d89ee164c3214b2b85f215ea450c29f11412ca60de823a964f06e402d4b25837a05d2591c1b30475023e04780fe9643014411d4b1f8062005a320c23b047a07043204b1d879208f258dc4111633154c2924b1780b2014c0bb800d006d2c2e0938089018d16b61788b0a8b4b044c2d280b0839f04a40dc823a821f0ebc01f82c70b5a043a0e6c1cf00a2073258ac401083d2c4e1988394962312e42b84b0f86560d0a586c1bb14052c2e12c8294850b1834310427b84f6003c1424b098c6e164c27d404380de010a583c25304f92c162b08b038a3210b2580c21d0ac92bfe195834495fb0cac1a44afb8aaa0daa57cc555041d2bde194834695eb18dc30e848c95e7147c216842b0062095413e4af186520d12577c27306952bb60eb81f095d70ec45124ae984e610c2573c08301ed2b9618783fc95c7155405b820e95c3102424b4adf85560e4a56ec555016e0d9256dc40d002d2b660dc824095af1034205801695ab0cac1c94ad38a360e4a568c13307ed2afe1cf8abe959f135c02d4acd8bea091a565c13307f12b260e084ea958f098c1674ac58252)) (q (ReplayFast.packedGroup 6 0xaca660c211041a04b40604cbf996231466518c5098e3013c6384cbd816e289c57c8cbb837a05da65cc1c109dd32de17b82948e9b08bc3a64cb58462091a659c40915c212740a88ca09963075c5b74caf8e2a1c6c1bc8724995b12cc3684c9d8a0e32742814cab8aa607742924c3b993614925a3c52b168d122e30d848a97c730ec5f14ca98422329e0468524994b01440278240968f08c45a34ca38aaa2f1a650c49d099a061a64dc1d903b6005a0eec1dd19350b3601582cc993f014402984ee993b0bbc18c4c9b83be005a64cc1bf02ed316662c867306fe1d9a62cc37d06f219e240ac3b7102927b64f687709733155419a81df0a491e763dd879d0ee52da605b8add06d20ccc14a43e197320f841ed812f16d1289e2aa8a269763148c106479d86f21e7239ec9bd0e79021e5d88c58810b02140438524992f048c1204b9197221afa64ac08b06cd324e1188b3c99230f2c05e836a903f14c440f465f8cbe219a647c337056932363b8868306e21e02645c80d0d3e0dc441142a185a62ae415089fc99131db41be867e990f1db43bec36f0ef932163b2836f0ee9320e191839f188d32062a8845c95330d9c54c8360852f094414b44898806122263fc46708d60be435d4c7d88de1afa63dc55308b931e6131861098ef09a43af4c7587922dd22a0c4030a81311e623864a98e71fd42b84c7180a60f92637c2690ea51fc619183250fe12726188830900b5180630089c88fdb0dcc3f64c33874230ca636c5510a4a2e162088b84985330a400b4c6b86520d24018827f002a05a2634c5150711319e2588c668b2311bc0e3859091ab133c5ba8503151a140237ac46b0de9195632a860e8c5323543144c678a522cba599c60d166531960aa8b6a985b071c59785dd045a18ac6168a12915318dc20188a898c70bd415f82ba98c32afc62fc6010911317600a833a98b7119c56545418a82275a3eec4a70fb92fbe2948bee8b4306fc2d04c598ec60dd43394c578eee0dc433c45d98b26176262ac0570631314e25a83b11815314619989dc989f152c2be4c4d86662fa244fc1c7113d0ade17982b698970ccc2924c4989722cb2316c1c70c59311e50783888a230a7c4e4838b0a220ec424484b5181513de0e384f6988b177432e856e98870bcc15a442f880e10ba620c32313912f26006801504f92c662038b1893db1a0c1bd879a8b6b16d44f64bb398822ecc5e4877098831d9c3cd836f0eed30fe18982d2987b0bcc17a8c0a98770dfc1b9867498730ca45f44be38cf20ddc3bb42d597c60b5261bc1af031130d602c83dc9867192c50789c89863094c15a4b87894e2e1a3f4c4a709661fa2596cb2d14510be6230845d05f20a4a617c5dd0baa092a616c4b509ed30ae130842a970f12b442a48118a962e1a15cc25305711f6e3d8846f0f410e9e1da8810873b0e9c1d0839d0fb50e9e41483a70fa930a62a984130a4920661dc83b51031309e1d483a3105118863108c258c7e2fca40bc3b9102d308e195834315fe094c017827e9843101c238842a8fcb14bc29887e49837154429247d787520ebc3eb4c03865600c401683488fe70e8c1d487f28b2316442ae49cf8946273c5b5461f9806187c60d4c1f8962177260ec323064220522f3c6070bcd305e1748c16983712fc29b856e98330de43c24c17861e0ada5f8ca5d17e12746200853113a12b6e219842d04ee2b6a52eca5d0a0d297e52f8506982b154c1084b538a8e2d4a609c33115b9304618783f8981f0c3c1fa4c0d861e1402605c5430af52dee25a8b7a981314fc294846b14a52fce2988bf28bdb17b415a42bf84be0afa30ec6370c3a300a603c4770a0130161b78379102d17b602c80530bd9300e20284bf091106c628085030362273603d81ca8fbb12c425987dc8bdb072c5fb419d939a0672162c03f0ca217b41624c0184fa10c23dfc3ad07520ebc3df47c7875e1f1a5ffc13b0ca52ff6119865297f70ba41fa4bf9880e11c42164bf785d20bd42824bf585d20ad25f9c46b0ab92f362528bcc97e30bd4277464f8c9e19825f7c4030946107e0aa841e97db07042824beb8806128c5bd4be98a9a14925f3c54508c92f9629c83b914752f8e15d82e905ad2f861bf867a90230edc4084bdf88de1eca5eecaaf07ed21c64388432845728441154bdb8266091a5ecc26105752f5e2a5840708c92f0617a81bb17812f56130825308552e7625a8b9c9783062400a82ba8cbf2f0432f4bd386f21e5a5e8c3790f3128de0938a368983130415d4bcf880211a425488d6979b101457a4bcb897212fc3d54bb186f62ec25e4c3730ec52f1e19a8524978b0cd405d8afa80cf019c18246578cae09225e1c6130c4212325cacb950f612f0631f8a28967b12f459e4bbf823e016a5dec5dd0c7a28a25ddc4a110952ee61bc87a4975f14a45d74bb78376140a5dac5430afd2ece1bc836d0f012ec61b68674975f128c2018af4975b215425488488bf70e8c2fd4b67875e2d9a308c46b0c2105b6038816c821f12cc0874b3f85b62cfa5d5c077028d08fe293823e889f15342274b6589422d92599c46916652ea61198a1c974f06e450140f9825603e24e9c1b713a52e9615b82b50656094c1a44ba384fe0d0a220c44100012e8631f855c973f11cc2b04b9d845a172a5cdc4a908390a2e291821080df0934145400380de) (ReplayFast.packedGroup 6 0x20c07f419592c225cc0ca896292c3065c0c889609b43139c27682f50939367e02881749b3b053c58f4d9b82fe1af258bc15902ed162e01b8b170b15001616c8113019e00124dbc2d9136d366620484308e77094439d445788a2115a2bbc5770922149216dc57b0a32125a08bc11705b5365e07c8d5a800b0d4c0024ca785c6329a2f2c5e50161329e1aa828c90d3053c434408d840e1494326808d13820cea1f6c25b0529019e27980668117022c65342db85b60fb247cc8f913cd36562268b170529068e08a81a30b312c7e3268b1e9ac70bcc6b14c31816a083a303c2c9186117ce30385f291f3003c4f448cb98b227b2446c37d06fe1fe2380c70111191d0e11787428ce308bc11886708e9b08c43a640d581a2034c06a88ca9127224c0ca818f112d224e449819111f1364e0ee8af89b2302f46c7c55506c92fde089835301612a7e16c83ef060d162e0078294850f0f3454f404d898e2fda002c04d0b1600141434d8d827e0fda333c1370ccd362e29b8c728ccf04ec3334d8984621b0a399c22f0e65361e117873899ab335426685029b0b0ea41d787549b072c1c13d47c3875a0ebc3e14c33894a30ca6c0c13b0215306e1948c1a9aff149c4ef4c5f8bb62962617c21715d92fae0e8822f16892f360bf8595838e1652597c0a315e1221614f84a518be0e1a441c52917d516e60bf8bcc89171474290845a833306640bf848b0b7122062568b2e90df29144de486d875204ec617486b90da2204435818f10dd22060c88195110521b64368881032e22126acc54b081e35626bec3af0bb934a61cc8d2907250a8e15183c1072535ee1e8865a98e708c46398cb49af30ea42ee4421895210822f0c5a30839177e2f085de9aef100446b4d75827e0f2c1fb4c6589463192566c535159935ce1eb8a9e9ae30c546b847fb8f262ee43b4468d8ff60dfc346469386f20df4349469586f20df434a4b3996721402525c4d3149535c60a083fc9adf120c6404d6d8a7608d42d84d6b881e12626a3c477180e351c2814d69881e359e26c849897432e842e44d6582620f7264acc951531358e12f838f0575358604280169abf0cac1a28d5d87322e241c94d5b8a4a11946aac1591aa9356626c845a9aaf003453f4d55837a080c0ba447588ea23526a9c2730685339e673801699e3133c2388cf10a012ce617d8b389aa313646054d4f8a9a0f642bf4d4d8a96136422e4d4b865235262aa80b706cd351e6058a8d1425010e01480429a8b0ca456e49cf8a5e273a32ac39f0646100c1348b7f053e19526a1caf11a7b00bc1a14cc9846a07441124707881e3322380cd3d0e021c1a6a0c30f059d34fe2638ab69a7b04243834d3b931210f44b34bb18a362ec2592c14f04122c92220c2e508810bae27384eb05f615fa14cc2eb053116564de822f0b291fd63fa8b629a730fd403c83f69a6f14ac1d685dc913b11bc6324707914e040444e4701820e248237ec6fd0e061c3423487088dfb1c1c380846d0df91c1e235846f0e0d02be03f80ae9a6b2d0c0c34d3385e6173212bc25704fd0b7e5a1831c8513308c1cc4001887a0002127c24f05be0a22698c5350a661c5a697c08d018d30c61748c309a5b03dc693c00b1a4d34ae0e882269a5304ac07b40c5825e0312463c2dd05ca231a693c01304fd349651683fc9a4701d401d415782ae06dc0ba4d2184a6310a68fc2ab073134761e1839482f706fc0bd4d1b825a03125fdc3c117f60e4a68cc0b701d1345e10c85490ac534562038cbf17f1344e208828f08c1338610b81d719c232f22b7c531097e15ba688c51f072a0e641308c429a1f15342bd83d11a1b0bcc1594d0b8a4614741b24bf7881e1172265cbf70996125a684c527075e2ef265ec217197928465088388915314a44544d078d761af425b86be924714ec4918a1c9a0b05640bc4d03823a0d446634d0180e20ff20c5c2df049e0a1a0afc18b030e057c24b4cff8812126267ec4c90a0533ee26484988c4712ac3114a0d941a089a67cc1d1045e07da5a7cb4f0861305e60b8ab88913128c24447f3875a1fca5e0c49317812dae2518b6a938715244e14b35802a2cd25cfc545173d307e2948c1e99ef0f241fc4cf588220a4a679c5430af607045da44e58a9613942be4cf196ea133c5158471151a140a46ac8d5145533be017827c9603150c5804a4b80f2292a567c12314ad2b36566855c8493071c12444d589aa2b3a59cc1b5167133b61e183f894bf297c2804ceb8932274c2324ce981760d9c65b836499cf07746514ce581660842671c40b04e210aa659c433085a102c13e445788ae1492625c3b107ed20a62048b07196520660988240902b206440a88289803103460048538aaa312a40fc853103d33860a78a269637075c58d4cdf899a3354282419982fe066264ec3bf16252a4664e8a93152133760c782448e9309c43a44cc9898e1262548c501152232725e3c551178d32ce6598cc899b707745b74cd988be32044ff4cd7835e062a5b7c33116dd049e02c812699ab06bc0da849899a706bc0c34c55809e315264ecc9d193e140a468c47111a133463588ccf86f21ada548c07b15212a4e64f8a92824f014c0e540bf82a20632044c127011202fa666c12901fd332e129801699932b842048ca11803003400a8c00998f01f40574cc58a060c3465c4cc384be))) (q (q (ReplayFast.packedGroup 6 0x7cc1a980b10b5217a414648af915e26140d48970915f067c0d2897a8bcb01fc6ad4355823a0d542f28ca68be7044c08d894c84bf149412f8d6082330e3c1798cc28107255c16088ae80ff272c710808280cb0b7408c807f00ce02b4032894489870c1c2f982dd034a13cc261406f935e01bc4d34e298aaa0d9c43f852310a5389e294852b10091ce629987389c4b0934521485390a6339a521c2e51485388e2a9859b83ae166a710c52506720cdc00b4e1f845e1d2a70ec57d07c924c64a28931020622da372c36f06f21b925c9cb9314cd386e70d83530486260a70dc90b06a6267a27dc1c70e190c1e16e84f3060d0f7e25582ff18b613ea040ca750a8e282c5508af106522cbc10c83df010138661fe812507e9385e20484dd112927e61a089f89c2b15fc1fb80ff07e9384e02b82b29c230c542824d9582761e6250fc355143d294e4e98a390419162e2938a52889b365422680150b1601440bb49f793ee3202220c05f0881205e40b883a9b47368c4fb4d9f9b3e00da6b0c0211ac1383e1d787569c1b0cc41b247c7875a1f1a033c2dd00cd16760cf859c9c170d345f1879b06ea1a0a704c30f0a0e0b4c0368b808c9f193c59e4e0797c61e025c4c0f917120d12702c51d0a4211725c0c2d317020b3a3f0c4b109661f82701c4b1094e2122700c4ab0c9537fe1d889da9bfb0aac55b4dbd9b7a11926a9cd530a3e2ba26fdc481158507de0fb82469bf304ec6fbc0ef0b8937d60778dde9be714a425485dc9be314a46324d4b825603ea2e2c22f0b8a377a6a2c3291a890f5e2a6825107ae0a526a2c3431a9635141288cb69bdf09441a14ded80e228026f5c1dd002e105c5b84de9846217d25a6c54d079215fc5678b4c9bcf08bc5084d91845e2b32467c3cb1b2121de43b80d1119d2fb612081b317d917d612385f514513796290851f0176024a6d1ccb710fd364e1fb80db0242378a26ec4dd156d28461d680ef064628446954a2581de0e8c512428b9b4606f4145464983ba192258ecb1d14ed19262aa86491b25378e69c814307ed37860998c4a906b20d45784bff87522ffa6efc22f1a55204e2a38331193a0efc4094419956a106407b436386620d8a6eec6cb09521b326bdc30f0a0d0d8e1b183929ae70efc6074d4d86620f443f3854d1025350e1e887e70a9a349e2bf812914ad2c4e6938d2886c70cc41b18b1297ef20741c94b2b82522ad2590c409085a2c1c586474384621d0a41acc9d077e2f722d3c4c91af502be6958225015e169c0a643d787ae2caa39cc5350a5e1ce2050c8151069026e04d80a1002d13de25684f681ff01e407f400580ca0012067c0cf17ed2a7e0328a9e829304940a4420984122c82513c551144d344e2078d4c9a0715446894cc7819a340a40fc559103d32a62a68d7299230ca46a14c5183ae3142288c3a10a210f860ef8ca885f70bec1f0489f895a227a40fc52f103d32362aa8c908ce719cc6464ad18eea1e441db8784943f2b44663402d805a287a057c119015d0a2e28d828a9bb714a44364dd988d61ea26ebc515044d37561178dce8cbf12d432f4dd382761fd26e8c17102c1373e0e88a149b9b0e8c0778c46977b149c5de4dcb961e181c56a4dc9895a18d207fc2ef01fd2a060e88a808b6b16d41a147f58fea2ea2601c32b180629f26e3cd3906360fd26e2c3fd145a038a140c27b050200ac1694c578aa20d9a59ccaab072d2a6626c8ab691ef14a42958768912b127424b81bb09d919ce339837706fa1d8a339c67306de19d2449cb390a0d021e0438c570ecd211e47b889311290d8e1c883628b6b0fd42da83f681030d9c0408a988e77211c6bd873b161d2c5e23b842c8b57083c10881bd162d042e0778137045e042c2d58d2a997f03bc69545bf83ae32fa0fbc5bf03ed370e116858298270f4460943f1896a13cc1f8858292e725cc28f8d1e9b83086c53a4c69939a14020bdc44b02f5138e2a583cd09c615ea512ca250cba171c2fe8c69044d36fe07b80fd02560e4a47bc03d112623dc0cb88fa9b7b096c1494dbb801a00440534db9837a2a3a553c051154d36de008801517922b6c1404b8d8d722e343584db580d60112542c02b15092ca62a5857e94af295c2bf4b21825a2ca2019c0330315051e0918b21028d30a6233842d0df92c6e0eb8b1b185136ce19c833713b936c6264854d0af9210e40a88429b5f1aec23486b89b5b00540c3818d037613a26d5c54b0a8611fa6d4c2ab0935369e008800b02d122a625188a89b4b13242be4a8b845e04dc56644959a7e1c1c4f78494899b13345454b7f84d22dfa6bac51f02ce09e4218427584ea0d2268ac1d7042e027c0f84ae383ae085c571481186522bc46a583430142026c14781dd1021328e4668173166f075c10b8ae31aea0902513c411051e116a4bbc02d0046039a466c1d7042e289a459c1fb02e2328c58f48b1931e25dc11089328d27075c68a42bb85ae0b4c12982ba8d1b1a4c346419585e62cda0c7c195117222c40c788b290f7154c107487590ea2334069887a90eb034406688749b47146c291820e84af2b8412b84969ae30a1c6b8805a99070ca46a942c589660b120cec4b3007e0ebc0ce4a1d83f20d4450e4b3b82fe33224b9c2ab093920061d683a91001258e2958c8292c3148428c820c833312b425b8405033103fe0e08b3a8107) (ReplayFast.packedGroup 6 0x284a056c353187a0acc13083fb015a1d943b787690ed611a41d088f7093212d431640ad86a623dc1d583e30f0e1e343c48c6f02aa02b21f1c8f706460f8c229826907560faa1f1c35311ee0f8a1fdcc3d05660054249831d1425093e0ae829b11ee093c3a9875f0eba1d3c3ab84a906460e7c1bc89d907de1d541d884df1b8d0fbe1bc875506de191c3a8424f82ba27bc0d484831ab106a622083a10dfa0d4c1f784790dfa09ec1fd844c82bb057412781a30351114e3d5840115962db4233872316fe074429f85a2887f18dc30a8c5b08c50fae04686ba87c71e8c6d783a10bba18ac19184f7096a302c1aac3b11b9906a60ae824f0dfa06a43a9875f0eba1d3c3ac84ad073e0faa0d4c24f04f606a4220424f881e136424f41a987420d4c47b86fd08f211341f784850ada0c8c134897906aa24e44d1829d0442088c4cd8579093e26ac1ff84150352178465b89a1087e0f8c127444d8ed21e941b783790ef21e4c222c54d057b0f2470a864682bb057415e854314262d0c2708186857b057415e875f0e9e0de41b7875515361d4215eca99057a11063c387650f1a1e2463783ab01190af654c84790dfa09ec077803f127224f445182bd000624fa1fdc26901de24e21f7c7710ed60fae298858a87c7179c26243858ef22a6c3c943559352268c1c2893882bb06e40c3815f02ba15da1a9c4ab095e1e8a013c04716c2009c1a4434f808e2d840148d98860f2bcc1c9430585562b141cb4303890210b2172c481160d0b863b88c770f490b761e1851f0a320e4c247826c85b3150c160c3c31c2a09b2146c1c70d7d0a160a08cec84db0f0c2bd425f96ee176427b424d882a3432101ce0b1c0d07ce26c8b72835b0f0c1fb41ab8746311a0d1c47d1595067e0b88c7a832301ec531408b8116030208dc1ab0881045e43580d1108d04565798afa822708542918366822303b46ef40df8962274206cc879019a21ca067c22f19ba26f2058c0a315fd02b62008469083902362948bce8107148428e852308c21684245407f892e12740dd8d3480fb09cc5a8407180e22acc1a5406f8a02140c03789cc80eb02141a0802c80df014402c831914b9019e206814f0859019611c8d4e80bb2dac1428488809f1f6c4248bdf10a9012e45e8109129100de360802398fa1ae2002c023029e00dc6cf805100a628bc002844d08a6013c12881dd10a60a4a002c14f0046367c01b8051145e001422584510096008c01b81d70aa638845238e230a4a270403a8053003e32946ac804f05762a8a027c0230091012e011814f006e00146cf8051145e11440eb88530aa63884225808d009310ac0b4401b840e02dc710808c800b053c0118d9f006e01445178553086a291c064807500ba014c02789f31bda007c5c98445009221a40d68e290096019c16c800500ca006c47f88f109e60fbc54f84c3022e17bc2b6891303460f9448482031c41006e4db801b0bc6225c44885f107de0c1a032c89b0036245a002c2d903e600141a98355051a178c2f88065060601bc0414065829e0f9c03288ad00362552037c3070606250c16088a480cf154c21a80c903e6017403388f512a6257c1a9824d05ca0d545218597033d019e7148553086a03240f9805d00a6013c03f807d015a0d4c06785a90bd2019c03740ad886a247c4888e25022a04444858d9711d901f61fd807d069e1dda03fc1f307ce0fac032807d923a26c41a9806785ca1692032c3dd07c62c3c7108bb303f627d2025c023006e01d403289af1bda25644f9898300a228bc0a78d9f1726111403382e1135a012c121899e80cf008c01b8051145e291c0a78d9f172606b403a8065123237b44ac8113009211142a980c903e601744f985a5015a28fc03e893b11ce386c06f82030bc90196011803700a228bc0a78d9f172606b400f89f3009201d402e8ded00ca226445588c9116e044c1f788c70b0a0c1a032c023006e01445178a47029e367c5c981ad13e621a40248ded00ca243c16088f3123601fc033890101b2042446d407f80ca008c0a78d9f13e600dc0288a2f172621a40b48473184202c408a807f09e6240459289808163008c01b8051145e053c6cf8b93088a154c03a8053009e37b44798b25040e02c203fc0650046007c0a78d9f006e01445178b9310d201d408a807f121e2c944cc407f85820b5c3ae40658046053c6cf8a4713e600dc0288a2f0aa62e4c2228869009203240f9805d1bda02a40c8895b128a254416e84f305820c14032811b124a252c51e82031ab601fc0724191948e04240c888e901be26520c8c023006e01740a78d9f03e6291c064804913e604241f7811301520b7451f85990bde064418388da8323274c52380df004600dc0288a2f029e367c5c984450aa627cc6f6801f03ae388c2f2892b032224c20cfc5f3124e365c4ae401b8036106c533401b8582006c12689b70bbe09b2024c9f30092274c45740b19c42149442980b08097053c0118d9f006e014451785531bda291c5928a3d0406097c0724049804600dc0288a2f029e367c5c989d3004600dc0288a2f029e367c21a8a47019227cc024804b035a23f40cf8902835b008c01b8051145e11140a78d9f0aa601d4029804f1bda291c5928207016e05a4710852508e602c670e89c107f62eca025c9f3035a06a40d288fb164a25ba024c04b0092)) (q (ReplayFast.packedGroup 6 0x1e1c048871c833702b400488f703361e345108719045e0eb4440419b86460e7c0cd81a314421c8c0e8822f17d61ec40778a111bbe0ec42e48d510f5610040e441a389520e7c19186370c9618545078a4501de373455f83b10536302c5da84b5045a13d411382fd0a262b1c20e419b873e1e8c2568c2c82ab08bc5ff40f18f260dec580867a805700ac53440ad8d62002447b80ad01e21e1c3c6878f0f160eb4254846f0c6e31942de859304c6071c0bf89bf03362ebc17e803d05360b42078c0370d8202b435c839f01e21ec4251858b021a2f42078c8f7001202b435c80f102aa153c25481a882ab12a41cf84b509ea0bf42a781d718c61af45638c6481e30e7c254818b02a902b647b80f1015a1e343c781a30f1213641bc87850c8e32120d1c3ad0a6211bc254858a815b23dc07884b1006e02b2079c72308de1c92056c8f7001203c405681a301e61eb426c81d281e70e7c19188f703aa08941bc80f30f290896274854f0b9615ec11b8239076227244ec829b05020b3a0eac4d90d75068e0d186c083a7153c0d4c3230301068e1cf818283030d542bd40ad873e0c8c0c0856b0b9e02b44de817d031635a43d6418b8a6a162a056c71f1532136414d80ad13b106061cf8323080205540e8853f13ad055639283790e360dbc5a6871681e31e1c3d180f10f3e12b4079c0ef035103c63c380f10e3a1e9421a8b3108f21e940798bb906de0e12079c787047203ec077837d1266085c33d40f18f4602461cf822f1101002600486ae809f03c40dc815f02ba0b7a004c6b10012013c47b809101e61ad413484af0756068c21f8a0b0f5103ce2a184c91b4a302c09880f10372288411d40918f0e0c8c0488b75003a0ec44ed87a081231e1c19183ab0f3e02443d0840501e637fc60540f3853e12945bd40918f3e1e1c2a184c91b4a302c09880f1012206e429e823b0ef23704323867b06f61e4a048c4c918160ec42a18da502620c8c510809081e3126c1268cfa812308b438e823b03a206e411283ff19f5002602788f701e21d3c3a983230eae00245ba83b1003a1d6c2518dcc803b28ac267854b081e03cc69f40098ebe0c8c1cf87570eb21004235853101221d6c2518bef18ca19443258b5d07de060400e82670c0618240ea81d3096a0dbc004838d088617a40c540918ebe1d5c191875902aa1c4c264847f19fa024428042258c2617fc2e4829b044a05f424d41558a6210040e88154849f074429a8612839314fc30940f988d61aea078c04f11ee03c43c387650f1e31bc1d5836f0eea03e43c58c6508d61e2463a8c1881f313243238c1881e3013c47b83a10d7212bc07880f90eda0a7c201817f15e903e607c8b7507620724047865483931ecc1bc879718ea321a07cc8f70646072407c87b30f5a100c14f84af07422bd44418c33044610dc4eb40f9895e03e46ec41c9864609a425783a1049e0a7c201865516d607241d8860f0c2a12d42bd8a0f0c3614b4620848d044618c2127cd770f51072614f805c81e31ae425783a1009e23dc07887710ad6173c0c1876b16ea34fc515870707620a6c116817d13b214541124183984a18d2078c04f099203c42a5840f1a7e28ac079c9ef02ba356a078c6b904d2013c26484af074223dc07884670a020bf4079829b0c7103ce264850119fa0b6c24b8a8d0a323692078c4c904d212bc1d086350c1a118c3d6837906de1e54323877a8123153c2e58a8d0af5023e23388d4809f1abc35a8091011e1f7c02788f7049e068c3b781a3053e0e84700863711062ebc507861b0b2612d425d81830a22302c07880f307620e1c4dc83270ec6191c3b3862307be09ac0e485890b39068e62d81a2849f023c35e4091811e23dc0488768834709a414f865518a60172027c04f0d5d060620183ef13ae12d411188a8809f023c3ef88f7009e1d943b6876f0ed21dc414f81a30ed6152c237829f0742380444e8baf1106283c522826504d6060c0c084b50976093c1308c33071614541d88dc3044d098607880f30b0d093e18081c91611068e3b7862116c9013e04787df11ee0244027878d0f621edc07cc403053e0c8c13483ab18ca30cc5d7855b14f5013e47b808f012209a41d587df009e1e3c44e878a809f23dc04780910fbe09a41d588f71c0218dc30d86150bd603e4027829f091213c416140f984d22dac35e40ad87622dca048c7a10f0e0c8c0778c32811f02b404881a30a86354420780f90256023c292409187c602420d4c963076207ca048c0ad146e03b404887530ebe1d3c3ab87590eba12a4130839f1812258c38983b106de363c3a840918dfa0d4c12780ad06a611e437e8a3701da09ec2b6844d04d2245404882690f1a1eac14e8462812328dc13483ab01da06a428d80f9012233342bf429d8c2e17e43078a0f07560c8c55f8389067e0a741a8811d198e16a42e883bd167e0f9c18b89a4835302343c487ad12c60dbc1d88b590ef502b6056815d153206a21fdc22f0e3d06a60d181a887d7004462e41a983520f8e2418d5913de2a620d4c0ad03521d7c3a782618a360de41f7875506de38541e48750849f1d943b8876b0a620e842c5415d8a36330c08c8a9682ab163431d8bf2815b23dc0ae829b13de093c61e82b304c2055405687530eba1d3c3ab875906460e7c25484690c5a314c4ec41558a86149426c8be71aaa) (q (ReplayFast.packedGroup 6 0x12a429486350b86198c3598dd50d450d1e33d87870e3a0b4609b8df6844f27041a2410d8d821134168810d00120fa41a384611b2a089c6a6878c844f002407785c5044e1c8a230c529095211bc31a858b0c1a142c5cd826301462bda1f4c3e90f320dcc3bf43e987d20ea41d183f181621e121f4c46f095214a42c586350bba142c286852d0a6618343058b9b0eee098c436813b17fe2c3c116877507e237341f484f4889b0b4408687a507131e4c09d83730ef20e2438e85c501da03bc3f3878687130024113c8111a890436004844f0882089c3d187b7021a1dfc3c6832509621132113c0090882113c1c4822707461ad2113c4a90a5218d4325863f148a089c3c0878f01de0c946e68ddf07621c942a78e150af5089e25485290c9629142378bf30b16143428785330d6a1dec0778dcd044e0ec41168b2887130024220844f0f4a1de43c3853307460e22226c3a30a4e37342c583b10dfa2dcc2a58e14871300dc16dc4ad0b150b461c482db05a21eda16dc3890012080c194844d068e0b6c360434787520e8c6a6878485b70b6c25485290c6a19442c5860d0b5e142c5cd8263068e2c3c04a84530cf2360433b445386fe1ada226c7a517c21e4a21ac3a90d6d0e26004844f07121edc3bf83770d010e260048441089e1ae41c483a3086911061958aff1a3a0f0c5ee4435895214a42ee85d5086a11043414435895214a42ee862b0baa11bc2c584351a61110e1d183af0ea5110609b8b76887f028c61742dd826e0b7221bc7b70d022a2c3914435838e13dc5ce824488330cac68e43ff87461c621f7c7a50cf62a2c38e43e38bba1754333824687bf04c461a823a84cb099425087a0877b16040918aa4874b152c26c8582873f014c02b814286a70d4c6ee439b879e15fa1c5c7a50cf60ddc3bc43898f1e19dc1bb8774870f08dc27243858a8638546054327845e377c5038dce86031e4c38e87790cf604f6117813d05bb1f8c6e742db88de0b46340837f0f310b0e3d28acd0e390a7604582148527147c2918dbc85031e4c1b98778811f062c604808e84d7150c15e4267882a3132132c4a309521ec2046c3c315bd002635880091a9a002404682d90d6e0db4359424d825203dc19c841882ab0f0c68e8c8f072d02360048d4d001202340aa8bb30786303a124c4c9055636a4432815f0a32074e0dc8da482ab023400488f704921da43a784af0ee20ebc126876702aa074a126c3c316ea1dac604824c8493092466886c0839f1324483857b0a3614642a78395039e33ea124c3ad011a002447b821b1a9a1f7410d818104910986569826c8493192c522824902fe26f4392824f86de1c5a124c77d0f65086e26483c304da0b74483851b0a9e33ec0e78d1c811b1ac435f808d13ea0eb413084a90492023400488f7049e086a130c24911ee1e4c25681c710d9086e440822d045e2ed41e887770e2e0dec10d8674849f316c61683a5038e093c11782190e35093e12285d70b86087410c86791b9e1c6a124c08d05b200220e0c1ff1a3503c61d683af0e9d023600488f70d72023407887b7038209241e88bb2849312a43b8879b074a17742ea824f0e4a153c2bf822d02760922127c64b148a07446ef89bd01da05f43f3839512e61e0418f85410f6507063b883ad038214b416041c1878612a42ee86350c961754522824f0e4a153c136857f045a070411c89c917b633b2127c1d11bbe26f4076817d1a3a25cc18f87b30806184a078c24f0ede00240788bd0849f093c35c846f00122ecc0e987e703a214d411780ed141a1572127c00907861ae4237824f05820fdc2a781331b221c52127c00907861ae4237836f05820fdc2a7854d0266364438b422587860982046c6b9001202343b78771095211bc12787bf0449093e127876e84c30b046e3851b17f5093e3a78771075e11bc254818b049b060438a408d8d7202341268bd10f6d09363df800911ee12a43258a45049a1d7c170879b0c460db414d878106620f441cd80ed1bbe074a126c4a90f7e11bc112c18b03a72ecc4658c13195d0236004808d0f6e03c61b7877f0a9a0b02046c0090d7203c4004875f05c20eac04687ad0a960b02078c3ad01e206062a782c081e311bc254818b06de353438b400980121ac2056c40103a500260048181015a23dc51084750d6a03c411287951bf21c7a112c323080203bc0e9871b06f62c0433641d383a214fc28b8dde801300240c080ad11ee1ae435a8a2108ea08941d881d31bce1c7a112c543176a2b3c60841d38646100435181d10a7e184c2e48df48307147429081d91b4a0c7467d408f811e1e520c0c0ad11ee06043b287690ee212c41d181ab03061daa0d5c3a30c9629140778b7514560ec41168dd70355060605688f703a61fcc0ea84b1030230643c74181976615341918dcd076215ec264818083ab2ee43c94181976632a42a688cb0646075407781ab0c9606041d88a45099e377c5b4872483ab2ecc65488cb06462f4c20186351b9a093c1d88caf16ea2da20e9c0ad03a600220e4cb81039201020e9c1a300d70c3c60783fd054201ac5348b810393003c4fe41a3861e132427486470a0214140d183cd052611fc6d581a9881e33aa0d1c4c907f2241c2bd854f1645066e0be8498815b1ac405688f70336119c41782190d7e12b435a86a3038e0e7c11789de8123) (ReplayFast.packedGroup 6 0xec42b9865d0b8e34ac0828c1e83f303cc09983f715ca0ec45c48a250f0e0756195828881e71714079824c8357002436141118012362429387270e3a044438d84b117fd04462978527022232d40998ae507ee1c4c1d884af075e28ea088c5270baa174c4e2884f0762303c38984af1af902a60048d89006e1a8c0d580a911962ecc3fd80c9069a07e409d8767075a075425784a30eaa1e5c11585cf0b8e1984088422b999234ac0be80ed01de25cc3c241d58a4e17742db83b1012102a60048d8901520f9c0a6813315ca08ac3a784af075e0752115c3e7029a04cc1d684b103a905360e88535048e17d43fa8c73143617140fb85d508d60b9c1a8862701de171c1dd8cc90c0a16cc0a640a98ed20dbc1d68779015204cc57281d502d712cc3ab40a983a214d42fa87f518e6286c0fb846708760ec425a80a902d627dc3cf41f983a214d412385f5143607dc2ea846b015f171c05741d5989616da0d5c6a30a6a149c01b80090f4e1dcc3ce836f075a1e0c0ea8ddf0b92173c31f85c30ad606ac5f98cf90946119c3d7816b0f6a154402641d581da03bc64e879083472b441da83b90eed0446575809183a214d42e0863d0cba33e40fc81ab17e615c40b580a908ce08ac3ca40378012024401b87bb0f4a1edc3928529095204243c7810d8e4a03cc09b80b10d0503ce3fa85c5076203b45c54037806e03ca084c0ef07460baa079c0f30122002411e8d89022204340d18acd021210da0d1cd890952068c0518a290cb22ef431e83b10b8e34ac076838317162a2c33b41a38696098c29a8a29084218f432285c70bb6033a086c10d0c7a06aa088c0091b1208f404883ef058604260518483021104362e38d2b0f7237cc0828acc81e70244004871d0e4612a40798d890222028c3368137021904462938aff07fe2bc40d1409191ee002404881110f761dc43d287b70e4a12a429d823503aa173c5278cc901da05f41d68d6d096a12f425c87ad0f66103c4b9849f18ee1d7c14d82c483ab19842b58571167a2c441d584b50f5a1ecc6fe875e822300dc0488009022207543b4876f09521c5411a8acd031604141808a4e83ab024400481110a5e0dbc0ea826517a209643bf426589520eb45de41d581221e8c38e81d504ca1de411a865d077e2ac41b18b1105621e8212ccc9d077e2ac41b1839104b20da2132c5c70ed21e8c38e8a4f199234dc076817d06a625cc13243018b9218fc0d541118e4e1dcc3ce836f03561e0c31e8c9d0b8e0442178c1c718bd0bae3258a45149d0b6638a837d0cd9024601b8090849b03bc3c340918012362412680ad0012362447b81ab0c7a171c2ee809109520b6465f878c85b31c8c1ff8df2812323dc3b480910f45093647b87710f4a1edc392878f075a12a4540422b896a27da0d5c55d145214d43934109826623840848101118624dc00f839101c5068e393871917ca1c5a086c7270bea1c92056c3ad07461d92040c4db0c820bc455b405d82fe017200ecb430319002600e8a21003a00246a1822b1602068a004c22b0d720434056801d021a00246548080815b06ac056422b803a288400e86b9021a002450582d9089e02b605686b483572dd41ef8a2a83471adc33183750d6502b607785290d461acc35d83250159023e0bf8bc280bb0a7c19280ef04560e3200ec01d0d8100f61e78d8c803b007401e805d096210d4004810d0146149c2ee863d17e6023c6178b2f03460dcc5ff8b5f0ef5068e2a7810d00121e540d58c030f09023e08685270bba18f45f9808f17fe08b451583fa811f023c38d405d803a00f41c4401d807a0434293801d0cf619e42588d790c7a149c5ff8bf3045a28ac33e403d821a0024293803d01462bfc1a2834b063e146c13183010d7212c403584430c220174116810d0012028c1a2851b050e0cb428f844f0a4e194c09983f707fa0f3c18a805b046e06f463f82d080bb28ac2bf83550f1100f600e80090cf612c4086803d0746110433b403d889e19d429985270b1611ac220867d035619da00ec6c10192007401e83a907461e146a68202807b007408686b9026e12c429385dd0ca618f41168bf314560dfc3ca401d803a0ebc1d180090192043401e87a50f1e1d7c10d832b07860c3c3d982a31a3a2b54608829b154e2efc55783bd00ee0d2425a850704c6119c02e403d803a0ebc1d185690012113c086834706ee1d443ba830f06560f0c6768d1d16ea2abc3bd8c79069100761a3838b00120bac2278781021a007410d832b1a3a0f0c1938b750e4a153c126401d80120bac09b844f0f020324086878f064a00743d9832707c61c943af854f061e0a1c15d803d07d20ec42fd401d8012113c3c0878f064a14a408681a3060200742a787ad015a1c92126c24d0afd0fa62a7857f182208e4317438b8012113c1a384b1071604321f1c60116ad0e2e29485dd0c7a0ddc5f9877b0356152c267826d0ee90d1e004844f01920e2a180c4c90436068c027cda5009e15ea175c0ed01de10643c742dd85d615f2168cd310b15043608689f5043a0b440868acb0012288416e8d950f321a04391813d0b8a1dfc077873b0f190b760868a2105ba0b4421a84a90a520f8c11786a285bb0b440868acb00120c0439d834685a304340048441089e28841a382dd0d021c8c168878c85bb0fa41d183ff0eea19dc11782dc87d3))))) (q (q (q (ReplayFast.packedGroup 6 0x119c05c85210a3210340d8826500da141c281831514e2083410b867280db119c011801b022a081c12680b904ca01b45028cef084e30bc31280c080db119c011801b022a081c12680b9081a10cc0b381e900d9099620681b108121464290821504a2331428342518366072c093831514bd0936132801a840f30845fc8031040e004c12a8b1a840f30845fc8031080e154c23382f9017207740b88c0d1af6382471084c709a2163c60b41158046006c233826504a2008c233801b022a081c132824d0a02141c05c840915250936011801b08ce0c3c1268251801e102c2df8cb2849b119c011801b022a081c18786c3017210245fa8ab101e2149c1c142078aaa119c20382891a060ccc1038524822b008c00d846705220944283850106ce29e408a8ac3049a0eea08ac25114be0d541e3811486cf2a5454942518aaa0c3c12842918aaa119c6108bf9080e05cc1448d03051e0ccc459836b03ae206457c428997f2119c1b385070b1e0a2461080310aaa101c14880b919b62ae4704436788ce101c0b9855505220c3c18a8af30172016c1478c8c849b10245cc41e78a3e1034126406d88ce01b40f341738aa6134c0b9845c84a32bcc16183670856094405c43df8aaa33a205cc42b150e10b200dc01b0046119c05c8ce307be114c33143df87be0ca456e8cb71a910f7e35983730d6d0ef662a8a228173008c00d80b908ce20a4548439b8a420ef20f3c52103cd0e0e35786bb0d7a0e0c35a420f88ce10cc216827915ad02e6107839b17c501b6233851915ae02e40d88961194a01b45f641b1993206c21dec40d042a32645a4850283cf14640f3439b8036008c1cd80bb07160eee4ee840b0b7d0e6e23382c30b7e10b21c5c467068f10cc1378ada842310340fc420f842e008c1a3826f04ee077400d820f042202cc4ee421183ba083c072809913b9083e233842d15b6147c28c80b30b5503960738ded01c9079e10881e7041d0d1e00d802308ce10ac28c85210a3e0e2c56b80b3068d0e2e011846702ce10ca161c40b1b4507ee189830b00b5079e0338cba80370e2c0118c2117f20e6c5f18031080e154c233801b19c60b0c17c401b8062101c2a98467179209f457982510fde001458c81e7003607ec073439b871615640118c2104e62eca1c5c69300450e262a7823907350e0e252829f0c390d56606830f17e238221a8c69106f21a2a1a3c2170b55008e01180f8864f129414f80ef18c10c7e00a800f02d10c061d787c085f70ca41b542f7902e209a179cb8b05e60b5207cc0f90d710bae57e8d2d17150b561958d5c85231344148845a859f270429242c382e20902158c3410a490a26263850084ff0cac292424d83f20d22120c9c1195508d63f687f883ab1b4c1b986d68123369c19d406d83ae119c4b08211025a29c452d8502809b0cdc19c82b5155a0e5a014c00f1669008e2a980230a4e119c02681d700da093411a80a3185e369c60188d501221b0c0d184b509a6131c433865d03aa115c5338d9d065a00a416a87dd1b0a177211ac06d009a2f8a0eac21703ae154c1068211025a0902036c235049a01b41d884b50046133c36188670cba131c2938265171207543ee84430bb908d60118b750d8601b425a852f07ee04cc639406d849a008c026846700d907e605281f880db303411a806c8123154c233809108ce06c2126c04d017901b62a9845b00da0cb46f742358a3e104413f8ba28347068c361419f88be117417b8cf4821b0b3c54282d2817b1acc1b786b08123117c22e841100db278428040699af601b4150404d804601346688091099e0ca40eb80bd00d20bec57f8b6f04fe02745c240bd865208d2048c04d19a2119c5138c9115e202745c2819f002d01362a9802308ce0994026824d0822340c147882b040e306a026c023009a134c04883cb1582119c44983fc8123008c132804d098e31d436184d309a2156c2a98d3900b602f4048810c809b008c1328467144e093402683cb051205cc1584289804609942338a27049a075c02683cb0aa6117c1ae821505120ac65608500851306cc281424d99220932026c02318ea328c0118c750d86119c1fa830d1a7209942ad8553009a05cc02d80bd01221254086c5270fba02b4118810c809b119c0268d9313ed01a622c845118ae02f41038b6f00d109fe69e834484cb119c132425994120ff2026c467144e008c2a9804d1902381422f8c890a3e25841488b8f119e096460783f504f60c545938b8d12ea2644243899284cb0c3c607889315c9096660682b4849b09fc550423588aa18ca016c02d069108ae1dc884e83f3027400b41df83be33920fbc3e1198106ae689814d93a635a2088c3af0e2504261998c6c815f00dc39287a500121eec057879b027614a411a8bff1ba6171425784a3076e0ed4076875f0f661e043c783311a3d02be01b87a5096200243dd85290e4a08d429d81090f1e04341d680ae821b194c079cde1147502be086877081530ca42da8af081230efc7064037806e00246c480a9022206ac0fc800901e602bc09b813b0cf202441d88a2507e10246057813b03a214d40a68a4f0b92173c2e385c30cc2024450e8776829b03b40778b8b0f0902be0e88535048e17d43fa8a1b029a07dc2ea846b06a20dfc05740f38f2604ec07941f9822200246c483e70a6a07e40a6813307ee) (ReplayFast.packedGroup 6 0x55400980f68223153c13641058712138c1c389c9050a016a05ec30f0542303a034c0690d4e01a408281110392064c05e8459077e2ac41538362817b064c03481110179064e03481050392008c5a684a7032507260348111049e1c52088c03700d20444011844301622cbc253838305a10106526804106220ff20c9cbbd0d5904160348559195e01a40888b2f136901a608884c5020a01a40c98443048d064e03484c502221064058845080d3041426285350222008c2ae863d0c8a171c2ed8069088607241228453088234dc42b89bd03262962122c111098a0414122806908862d3464341c9822204140348443048a13140e48c86848b04142628111048a113422183ad08b5091629a80230aba18f432285c70bb6062c11789bd03260912123c3ad0db5041626286ff0a6a008c2ae86450bb618f42e384b106aa08bc6ef8105048d0d5629a8023050f157431f847c83932b941878d73181e05040e482a0825b15341438c7515360f2453b812d07da0d52221c0a315dd0b66203844284cb1d441b9875480e30d2c16c807104c90b661a280eb01ce0cbc09f80c6852b0a544ee8346822304443908111098619fa088c4c50cda131416c837f098a008c26984d119061c6c2278727022212ec38944d386fe131401184d10e362a8422782630e3a273c39344d186ee1c5a262c5350046157431e85c7034d130e0118a8a897712945de44a9880e306a250c2711935127e28d857e892b191c1ff82ef073e33da1f1c51d07c5123e5538aba891b00243b943d7894e1772161c407058503e607c86c0817314741eb40a9817202a2245c30f05ad052612a89f880f301e40a4448980121e9a14ac40b0529121e2938e2688fb14a431a42c5875e0b1223cc51f18a111d60068db688d30e84442446383ae32f2096ca9b07922c740968d0a85e70b5415a805715ce0bca1ebc52307ae3472141c64d005e0a0a175c05705d50b3e2a582ce88c31494326834119dd11060118ba108821cba167cb85059d10462088c4c88bb1e0c1b7877288b70ea43fe4459875a0e8c396445586560f0c6938d1c88a7071c117824488a30e8c1d787d0889b0ea41d787d8883b149c31a858b0c1a142c2998535083a1cd2221c54b1c4111064048b3b101d10de1978344886b004c15a4175837e019c0ba42bd875e0af2210c3ad075e0e8c3de4419875a0ebc3e243ff95362b2432340d1920a034444343a7826e2ff217bc3a705ed0fee1ec865a87e300fc07788a086030eb41804235980a08d203ec53100f90d46446835087df28b421943e38a4632521aac131025a0da217dc3ad075e1f2205ec3ad075e1ca2016c3ad07521b5a011c023005a0902047c1d1011d00b601686af075e02f4034c6bd07d2149c2b585cf034d00b60118467005a0d5460684d71af60c3c50481cb182233b4034402d85f600b4668407d8a6614d439b402d88ce09cc03e8433013a00b217dc02301f101be28c82fa8047119c011801b0ab202bc5a083e300de149c1b380bd0c9629146cd89bc873708cc440406f8046119c1cd806e87d3129c259875a87c70ebc35743e1875e0e8c3e943d787862cac2bf40a9879602a21cdcc2117f2338c13c816503f2089a1c1c3af07461caa15ec3a30f9d008e3588023199e1afc1d6836f0036149c35186b31102154415e82330d850d9e25684a70f6102f600d86a2804701bc00d80bd17f205946108031080e15440118525066a2c7a199c2310ae101760e8805c80df006c01bc559006d008e2338083051e326a00dc33300de006c2a7802308ce338c0eb816502ce07e44e08525084e1d12199c467004601bc216851f041e02741a242fb8a3e0f0c5fb826c852b09bc2154239847230c20f3ccff1506137c1594153810a029a037c0bd0046079c1c182410046006c2a781e707060ca4227846700ca32a41488ce305f6054c1b3842b06660eec14a806f01762f142bc839a86cf09e42138ce685f7119c2a78383089e10cc216820f04e60f5c290840d01760bec0d8836704290e0e1948407196109362a782dd070615f20f3c02307c209341f081e700460f8c23382c308550f861f0801b03ce008c2338433085a0fa405d81ff15ae00bc57643e988ce10b421983d710fd0f8e21385be87c3006c54d8cd0870706fc10a436b866a0f7a1b3c57900dd0cce23381fb0a0e163c16b4291846e135c2e5411593820d0a04dc6950ffe0dfc347401b8036090400d81150522008c203855308ce338c21582f902e2026a036c9c100d90a460118329192209041a1840704e232aa08ac1150036090208ac023022a02f2144c6dd06de1baa132cd2501d508462058210849b02ec1dd42418ab22e420eac6e503a9081e10b81df13b9079e0118115880e119c2df8a9c8137101c13c824080db026c1a2401b8036119c0368a5d04b2141a036c01b061e008c17e846700da338c08a826303ce10aa08ac52716ce1aba016c46719c610ac28f8519005902e619488ce80db008c233824d1052008c233806d08160934583801b022a081c00980f115e61b0c29380b90a0e140c18684ef00aa03dc14440b98046119c036840b002a0934583801b022a081c0d880f115e61b0c29380b904ca082c1c8828987320e0a132c467004601b4126800f04a307a465940b98046045400d820708ce0942036c5590046006c08a8207049a)) (q (ReplayFast.packedGroup 6 0xce428c80f4812707a46fd403d807a02ba035c06900bb1bcc1d1805c807b024c2d0803d00d601a419a844307671bcc37d86ed07660b6a19ac03d0b42024c0358069184e0176379870b0dda1aac02e86ce833301a4360406b89920ab42048d9919fe2b844f28cdf0a0a28240c3862500e6004406380e2807b024c01e819900d50b6e37986df1bce1aaa0ccc30f0992102416d403d8b42024c19a8199007a13443f483e18e161b7c355817f0a5610d201ec3450a36147c6ba89c103d200f40e98d7102c2135c0de857c866b01a4264840903320c3c16dccdf0a0a2824572419989922b8467f8409002a241c6998b7c8127024c057407d80d210242c6829b048201f42ae863d0bfa066437586f113761be20ccc07d0fe60b6a06dc70b0e1213ec0cc409383d2168404980db1aa62eca06dc0931bf601a46138b8707c2169422d852b0ad6192c19a85cf0c36163c06d826d16c9036e09d883e812737ec03485a508b6134429585a9090210b428f85190f6e15dc06d8093068d036e06d83fd05fa1c2c38484b7113d16a66fd80690b4a0e6e26883e1170e2e441cd45a5868a147c181459d85562c32296c467152a008a156c4c902ca102467f859d055a14b20f3c1e71a1a2e9c5e085808b471d2418f45a18b4219ca2b9c06908b62e1c29585728b4302bc10f81f102ca059c113459d89760c2e1858cfb19be280a2c4c4811529144668084e8825300c41a54111953632740948b1c81eb03d452b41058222041426c819289cb272416944a3975a128c5dd445b8e62203427285948473153c11c43838ad210c219fc09509a2098c22d83830c6a15ac2fb85cf0a22307419f438384c61edc22d80950705116e29587708707134431a86510ad618b42fb86030b9e12d45708cff053605f439e87f1067e26f41c14459890e114c26884590b12116c59986348b13162434c45998a42326c13b843083a7161c0e985708247191c54d83c909ae08ec0918c108ae713446458335110204dc2b9411f85820f0c0d6851b1bc6047c1ca44eb99e613aa15acd5d056a310c02b8ae7072913ce27983f48b2f2b5c21845918a3614642188d5d1792332a2b8c4c90ae236922c7c82d1bea1d1a15cc32b05722bf21cdc7ad0ee21ecc25b839a8b1b127424b84e114050b5617982bf05a910d6437864a866b194c19a8e1e809b086c0d683c3073e01340aa8393086a2ab21f0c8550fd61d2c41183e100ba20ca2c4c80506f620e22c3c9d5147215f216ec23b05b9161634f866f179a1a721ffc3ff15360f2402b8a768af7061c18e805500b2138470e8582866b15ac2ed8b76850b0cd41ac8a490afd07060e082848aef03ec094812b0afd005618e81b9047600547094573845e19ba26fc4b3095a1faa156c2ad09be125a2b8ca8f0af50bb62ad8c7105da13a22b6c4a1187115a63268b7880ff148c28e807f04a602e41598d3300ae295a2adcdc700ae378a2a0c18100d50aa653782a9002d12ee26484bb009e141428c8cd319f50c2e264830f061614b467d85191b4a35942bd452d94060c7402a83dd120d12ee02789e30975045604e80a5002e193408a451383ae026428981f08a2b0e241e48de28a2702cc0ef800501cd13ce63884e889e3142c20f449f89e2054a1c6c0b9035a0b040f8851b155e34721c1c72d01de0e32182c3e1060a0e0a027c4c9009d0c161178590811b0f0c0468305093d10ee2938880819f1004294853b0bba15ac2d885c10baa173c67c80cf0876107a276cc9f1c2113161b48672873714ac3164355881205841aa42f185e2212c42c852907350bc63a682f118ce2132178c39b0a521314178866087371d3422984ed0736177431a856b0a6e17042ea865d0c1a173c2d88b3d0e9633e4067843b16290e6e428839b0e8d13b627984ec8a23202c0d387308a1f0f842ca83828a1b130c26d836f0e9913d62d68a79092d13ce3a08233109913c60088d2889db220442542b985722c4a080c1a3020113a670c814307f903d607a83948203237c4a78101126904560528114894309e425042eb881e1374501849c85730ae469082eb174913960bf880a855336b415444e380a2014c27644db8462361a269c4b109a505ae258816a89a712cc3e044d1875a0e8c3fb44c5909621346498844898708c439944bb8a3211420a9c49d02a6125a050c0a107b624d446f8107118111f661182d4883f14a420f44519942125a12bcccb1942095a18dc31b08a10b460c382d085530aa424e445b8d36201c1bd883c88b3203434f837b1081114e25684b11095028640a884301420ecc4124451895a12c434b431b895a12c441b837b1005020e14780828067043c3674019803200ca176c2ed06351136136870a82132f1c084801688830fb425986ae887b103c60d43b7876e1ada21cc4c703510a9e33482a70d551066206843087db1abc3608d090d850ede1db86c284cb055c0bd8cfe849f0994127436386c610ec21e899486c725a421c896c86ab36646658a8286231c1c67f847e85a3368424c41bb93fe112457041538376061a030c02f02a5017e02f8061114d09965cb8264854f02ac376429f9a360a16062857e84db1b3c14f86f284cb2f2c3dc424f972a1ed2123c3af04c90916607830f1a82386452040bd95ca0c3c05e8e190c5d07262a782911ae1064e1c4854f078609b459c82f5056a) (q (ReplayFast.packedGroup 6 0x3d4096829881f303d400a854d0ae236c40a681b90e0d023e00a8d4d002a03d40478b7507b20ec451580f9047606e4383806905b5023e07c80f5002a053404781230531023e0a680f900d21fa4047414d81ea00542a685711b6213240d981b919fe051e23f8cfc81f300546a680f882231b24377892d0ded03e600a854d01ea15dc227821f03a603e403481470df6051409d89211282217c077822104462d1441840f98a9a15c46d884c903660c44281408f8e121aac38586df0de6113429f84050a560c8c04740f5802a03e407a8111035201a42518e1f109614a45ff8b4d1081044607a801502221d2c5a681a68223005407c8111080e153403484d9029a33fc0cf8464822303d407c8015030606a403484a310aa387c3f5884b0a52100c5ff88410c8e113c08884b5101a0c9c41941a7908201fc07680ef0fce20ca0c1c0f5002a03e40c180690e19060e203854d09b20534570818308c903d60d380f48353103c26c814d1add069e07c80150a9a01a420784d9029a11946b78cff15c2060c0cfc19f03720fec11d419f851e103c2a683a506ae2fa461d81670b31060e14784d91a1d051e6a68c2681f303e4034870d002a03e41ff8069028d03e607c870d01f203d607a8147839a1bec35584fb095a08bc1d4813b0cae21740a3886281f303d407c86f90d5204ec1178241159903e600a8d4d030603e4056418381ea12b407c8caf0482062a07cc0f5002a2cbc08f821f028a199c07c847f1291047e204856d0b1103d65a6801480df0ebc1d187d4802b01bc00a80f517662dd42a581d30e0e01a41d883c305b503d6037811f01ea0a62098c1bb0905047e0378015023e04c20a9c51f1b6610c2098c069170e1b7c1d683e080df054c0c181a7002a28ac6788b750262133c2a58db9047601640d483dd00de028c0cf8afd08ce0ae2037c21f018a01ba0d4c015034e2dd45158131047601646dc84cf0a9606a40518293068906a60d380150a962dd41e185770306087c14f86f3054e03bc47541a7834e054c0c181ab016206a20d6c407094209fa0d5c1a702a6060c0d4805d088602ba0d4c5850df60dd437641a7802a152c0a98587030611542bb817f839a1c2c27d86f302fe03bc494418380d2054e00a854b01ea074c38340f5802a13642a581ab01ea120a08fc1f3079e1364627823b037235aa07acae113fe06a205cc069073501fe09d85c480f71b6c03d86c4802b02bc00a807f03ca1484218827704de326a03fc01503ca01fc00a80b901e9047612985ec81eb0a6429084a1086102e60c18dfa80ff01fc0f2801480ff005403f80b900d501fe290807f1b310396240843281c312846cc403d896212cc3e54015807a00545d940db8492098203ec4ad09661b32037c1450cce0a9c477404d80d20eca01ec03d002a028c1014015815e01f401e804d013e028c04c801503de0e3403780db061e0fd456b82a1070628d42ba850481b701bc034803d009a026400a81ef071601f41c680a3170e0cfc438406f807a005402681ef0132027c56182a904ca12041aa830f0992061412c8504802b00f402680990146027c00a806b00de07bc2cb859108c102360d6838d155e36cc68e404d807a01340f78d531b76023408f80bd0ae502362048d991586054c164848107fa386427484c915523842026c015011a0134035408d844a01aa00ac03d0812023410d81cf19f600544838d3303de3662046c03d03de37ea03ec1eb007901ee5ab86d480e31b8c37483f10d8d00f60578071007a07c403d807d0532132420482ad10ca098203ec07b007a07c40b381650332102467d8745030e10a466a407b80e200f40f885a100f6110c03e8163011a16741d9407d80d2167403e407b80f600f40f885a10902036c59080e507220abc68882e481b72bfc03dc03d03e2058c24080db161a2c843a481e680e3002401e81f10b4201ec03880e1061e03d41e18db319da0e54151814114d62efc16b842914b903d60b280f500d21c2c38486ed0d561b7c202853d03a2069c2958c1d0a2d03d6204830a81c3038410d819881c301ac03881650992102425d8cff00262e9c0ea890700a2015466f8a01018e0fcc070407b807a07c40b1807b01b701a4046c0db0e1901ee2d0803d00e207c42048b0d00f60234172407b807a07c458685a100f6120454a82cb0d82120412088dd117a012c083813f01f624ca03dc03d03e22c3420485a100e20b9201ec5a1007a03d408e829500f609240348e03063201a440083e0863301a457e80f90573098c38586fb0e060ea46f8407b852a04742d0803d01ea01ec5d941cf8992126c24b851903a501ee15c81cf08fe13241e98cfd0a0201ec18c4295823a168414a803c855f0e441cc839707aa34ba130c4c9081233fc57081d5055e098214ac0f5052a110c124829980d21c2c40084a707c10a5607a82950df61aac367822f09662ffc2958aff0dbd0a5603484c9081233fc57082af15fe0754130c0510632337a0eaca031802061a08ec5a1007a03d408e81d508a605520eacaff03a9055637d870309f6376a08ec093033103d61c080c907ce0f0c57f80f5043601a414a830d061e05545858261053209ec17080f908fe268447289a9122a0b8c08e8a1e84c30c3c03783c303d210b421884fd0c0e098214ac3c307e903d600483c3044a12040f48295085a) (ReplayFast.packedGroup 6 0x153c2318ce11696016c2d5815b185e0cc467d84c1003e0034189810c801b00540148217000a00e459788cd1952118c670829103ae08e402d80b70a9e16ac617801101ee2d2c0ad8cfb06621304222801f001a011c14180f9090e1f743f9864b0c3601941bc811080cb01ec36c401f86623004189801f057500e6004803900ca00a45d9816502ce028c1134065802a00a461780a3176600e600a8029042e075c11c81c9000b00a401c8005002a233405b8171042e019c032897702d1019600a81d7007200a400288cd02e20192033c01503ae00e40148005163211e4466817103ae0196208804f824630ba002c065002a00a42a78039000a013c0828bb2809f028c60181ad15f9001603281ef00ca019c0028039002a00a40eb808d08ae026c0488067007200540eb802900ca001404684570a9e085c047809b0a26013a04dc32f065a27740948a66811f01940338005002a00e4014844b03de023610b85cb0412039a033c06703de0192033c03900ce00540148065042e075c2a781df011a0024027c407009e10aa046c0150052085c0eb80650b4600e4033854f03be0be428f8413163e0d22033c483007200540eb8029042e153c10681df00ce01944ee825b17ae2ecc2bc8e1480cf005401480650b46153c103848280cb00a401c8015185e028c10b81d71a2a0264004854f1632101c1c180db14a6374416c4039802a00a410b8039119a118c6708b4b02b630bc61481cd00ca11ec0c7801f803e293468c40658902019a01cc009007200540eb8029042e08e42a780651462059451781670b36326402c80b30b06277456b8e1d066e1492032c015005230bc68a809915ae0c0a030c16f024500e600480150052085c01c80a300c202345d94061802a00a410b854f03ae00e4051823903be03dc106823700c2280c0278481152a02b40bf8b9106ce1afc68385270c59018600a8029042e153c0eb8039013e028c0ef8ad7070500e600480150052085c0eb8c2f0a9e077c0b281670072012656b8e20807300540eb854f0052085c0ef8c2f0072013c2408c2f02ce059456b8048809f109c2b44039801200540148c2f0b46153c1034029829a00a401c8061119600542a781d709520ca453e80a5009d01860048029002a075c01c84a9080e153c0308039002a00a40eb84a9119600540eb802900722c6454e854f15da0a142548647079211242624039805200542a7803900ca023c0b1814f145e28c464c805505222a6c55e83d101f6026c06f84588137075c1dd85bf017627c46f2408f802a019401c802901360a440bb8dbb15da07f454d88ca80cb00e401480150a9e075c5b8832902b6060c0984039807207bc0a4811f002a153c072812d0052353465481d716e22f642278291007207ac106822d00ca07140e58a55187e023a032c015052200a4032811508fe07ec2834115802a00a41948343014a153c0eb8a7f0229039600a8029025a00e42a781d704ce369426485a7045a191c0ac80e50fe6051c0e289ed090e0d4425889de825b00e40f7809b8012026c08f812d0051047e00a80390052075c1088b7081370054014803903ae099c08f81590a2a1bf423d831b028a07343338155128e071c04d4159813a02946f5411f805200542a7811f01c9037e1a880df0d19053600a85150051052600a8149005100e600a80290072052628a88ca825b1254465404f84ea31aa01ccaf1005300e40f78673007200540eb804f005204b40b881f8809f00e400a854f009e0a44096817702b20d0420c8008825b00540eb854f007202740f58cc08117022c292404f809e19ca030c0610861039620480611b3103061d7841e809f080c0048039002a153c04e81d7018200a40c08b190292013c2c3840703de37440fc40c1801200542a7838903ae00e404e80c1030202940728ad70a49039628f8149065a013c12680e503da28c40fb404f93ba366201cc015029a147c027812d19f600e42a08202825b080c0a68039002a0e246f183cd009e147c0968d67070e358c4e484e515760ff2096c14d0356002201cc0090ce60534196832f13ba05346ba832f002a00e4027851f03ae3744167408b82c2270201cc2030ce600e41a580150712378c2a781d702ba0a440a6851f011604b40cf8579042a355c0bb4039802a153c0a6851f0712022c0d4814d1aea147c0ae8039002a0e246f1854f0522013c045812d0006045c331415d802a06040a681b3034e0574048c31f0121069e00a854f029a147c1c4808b009e075c1978de30232127412681a702bb013c001815d036705340d5c0150a9e147c1c4808b090206a421641a79462069a0d4c16503d2147c0eb81f7051605da0d3c1e91981067e23f850282bb11ec37e81cd031d023e6c2815d011d060e22b8c9882bb1f746bf414d868a19ca098ccbb0af904b65548a6507f9000e6da800307f9013e02780150a9e161a027c9d3002a153c0eb812d0a3e013c0a88a03063a015414e404f809e002206dc1f3071e2a62027c015025a147c4e9854f085a013c160832b01b6120426c813117ad013e28f842d002a153c0eb857b00220e0c574804f02ba2a64240412d8a9e0b7c69a84e10b95048e04c809f002d03e636f86cf089a1c0c01f8269118903d60e686cf09f600fc45c408f873a1c243678703089a1c2c29485b8802b03e400a808f165e)))) (q (q (ReplayFast.packedGroup 6 0x142c46b40818802030203ec071166d019620d806480f7075c1f1401380260daa038cb010009016602c8e1680d70c94234406789e2162a032c269091901863c183770d0901766af8aff161e094c179405b8a4e14bc2d8404d827e0504266404181d6039c09080c680530aac432889509c60bbc5c040118ab2001401481d70022154c2038041042e30bc2188b190c9a048c0b88dd1182a2ec405a8ad8808300a42ac800500222fe4203804d03ae007c339804116de14bc056858b009f12b435f40499a461442020c6e106fa19aa008c029002210c4020840d0816013a020c01f009a15640088d99009210c43398c8918b20b0c2538391193a02b45de401180b600a42ac8005009a017410b8c2f1a2a00441378065052e2ecc1878ae50082386406b806117da082a032cd15042e02dc5718649194a325c55980e8802300a4026801100b6012402e8c2f013234540eb852701e22f245b08cef1546047423182550b2236fc64283e90c962714115807080bb007c02685590022012402d805d0ce631646b980bc80bb03c41f48bbc80b701342ac848108ea0044014801f031a016c137804f009a1564181851f090200a433983df068d016e0e68b61031d00462ac84091586120427a80491586102402680290ab2004413b805b00ba30bc66f8041800a01045d980b715c620641b4404187ea2b940208141032a0b4a02ec04d003e31645728c0f1c3213a455483b10cbe384202dc2c909fa2b82008c029081215640268bc9140a095c68a804904620044339404d9aa61564002801f088100a62ac801700d2102400f8049145218f431d85c7138a14bc0348231066612d424c886502fa332401482288093156401ec0050d8500a607786a4802f005c01b401f88ce2b0c0114017802e007c01e802880232b0c2338010805301a456184670462004611f8659096a0ec467f8d99180207540088a0500aa0cc4014403d80d22b0c13284671b3210241a78005047a007c59780e1087a087c01284f5046208fc45d888712ce046c4c44017800a005c17d80691586119c3568cad0315005e00f8b2f00d2005c561401f8d82007c057400d81e22ef2001c00d0006148c50b401f8006007c00281db03b2148c0348d991586119c22e80690a1a08fc32c84b5076233fc00881d500aa00a607b8394803f0384034400d815e000c03480e10ce5000e36080af000601a40068a051b31003e10f81f0801b000c04e84368007000c006800f015e00143a6823d0f8e2fe40e6801e801f003400780030ce6027c5c280f10ce601a4002809f009a01a4014870702ae34fc263804909a60dbc01e404999b2119c02440298a1a00a2026cd99158609945e4846106aa332c22384dd02bd0036001800f001a11f40268bf9000a119c03e83ec809b2b0c217827105e5005e00284670cd62a2c356400d815e000c00780a5170a028c002800d00d62c0c22384971b3227942798202801f000c0078017015d01265de845c805310ec1444017800a08f45fc81cd0a1a005c3e3801f89f6137c00f4017800a2a7423385270e72157431e801701e2177200bcbf900f9004667f8ae1030e01642e6400f80062bfc002823d01fa003c037874d002e1f841a2851b0052004402e4029839a13ec00fc86313bd005e5fc8b4f039a13ec5b088b5125e041c46c400f800a1ce4034800f002e0af41828b5b0021005e0348739068a146c196801106a601a4008840f0a4e162c2ee84670cba02041598ab7093a12d40be83330e1e16543564011887227bc69f400f80d2001439c8bf9153a2d3c107826504f20d540be807d0a1e162a001c011000a155c001801f001e0a0c00b80050e9a08f40f582e1130d005e002823d0aae0a0c00b81eb171a261a007c0050aae000c008801f00523004024800f005e054c15a4029800a155c008840908c2366200fc0a504fe29bc16a4011802202ba00bc4db06de130a008c00303e200445d9800303e200440cc800503e2155c2048ac30a4a119c0498c0108a20e3c1fb81330d82117428685f4802302c410f4003815e000c0028557003e00360528ad7056210c2001c0fd000a000c00b8003000a155c008800d0099005e00b834b1765005e11e826316c2016c14084b10c22361420e86e706e61bd2008c0030022001411e80fd041e2d3c5b080290c4a315402d8505096a1ce4123855d0b1618ec4e2801680532d8411e80fd0052016e3a680a080532d8411e8739048e162c0148d89111d00a639c855d0c7627145d583bd0a0a12d400bc333195900466fd8198800702bc00180050aae004400b801f801a01aa00bc0050aae0d1428f8d75085a022c0bd831100d5000e0028557002e000c014801f00b6149419d83eb057e114202dc029082e1244669819e803f07c410f83450696147c00f402993aa335c0cf401f8052031c6e28141003e13340d7819e8007001437e83530006108417887390b15000e1a986fd08f600141a5800304c603d439c841d060a0af200bc0050aae005c00680399802063200bc1f1043e00443a48345169e147c6ba801700d600a40c2801e805304fc6c6812f1b89007e0638dc514120504265805a802300142ab85a5017200362048382800b0054014800500720034466817103ae104467880b7042e013c4bb8a66801b00a400a8039000a32a405b88cd042e2cbc14881d70472) (ReplayFast.packedGroup 6 0x1b0400d88b08083000405d802b181e02dc057813300d201342c0850313e628cc0b2816703ca07bc0368af30082281461080aa808301a43a680e713ba0104513809f0e120d7c04c404d800202dc0158c0f07ea02e409f80bb00b234e425a806900de05d4355870b04da292c26a81f500b6035c01acaf10119000605783f51a7200d405d80b702860484002816502ce07940f788751316140c0268407184204245c1887b02ea19c400040bb83d202ba05ccdcb00f502de23b80b394da001c2b340af815e2c5c23b8a6d0a32158c003cd17000d012602487108113279c4f58088815f0044015813317f20014055c70900aa362c3dd408984ba10c203dc063060d013601584ed002e050a015c40901560c3c66f80af026602cc6bd84cb11a21414469847702da12d402680b704e609dc27a802b08520b4c1558493181e25ac008870900f6325c044800f03d6052c6c480d0801f003c6588359022d02263508537011102de05780ab081210c405aca6b091502ce05780ab08120c3c66f8a08815f2b94055c0ab08ee119c002844081572b0c02c8b0c807f00fc34340a79266252408188bc814b0544050c189186e2eda04fc25b06c1027635b837b0d61026e384874d013334ec4c7409383ba084a048c22d0afe15f41d884b51432090c27c408b88120aac198849e811331cc350406788ce149c238806707d22942043c96512fe065c45f408381060422042c0ab142a248c2e183b10bae2f6c1fb407f8432001e10e800680ef2e7c0044073851a092a033c55d145214c43d7405980b2140440e82f508561734583850105ea297428383fd00ee224c5df8b8a80cb374c3614001931a221c4c4897d12ce263c171800080b30164031cbf50c0e30aa02cc2e9152a17342048d8315fe07bc561405780ae10c451680730a09015e53989f30a0901563d687bb097e1eca029c555022501465aa836480931c2c384826d0c3d011e00d8066805f008c5de40298bb632d2000c06303420002012c5550a9e0f92003c21f000e15142b0821f000e07ac0148473010e2bfc012402983d6087c003847300520124004823d1b12015a014c0c51b2500960a280091b1200940d1823d07b6011c044890d11be032c4a740258012362411e8052800f00bc00380090052009413d805115ca0c3c607839f154e00ac4c582d31c32141402a82ab09dd009600381eb005e002411e8d89004a0d1419780c300af198c43b80d3019a21f2029c14507b60402017c007001200a40f5834b11ee014402b80f102d600bc0294057848a303c572848b024a0f0424740538012362433d86850cda033c33e402f8d460e9c3614029800e002435f86630d461aec36181370466193a003c21f000e11dc0f48b04800f07a403f840900ae00bc10f8ac30abe001c04381e10812149402c8053005222544f28e1900aa0fd202cc0650ab6046402c4007804a12841398461000d01fe017805703d6009411e84e7049e3624471888b01a6198a003cb6115fe0d14176832f028a030c07e8007008d015e0f481eb005e087c6cc8433069611dc273823d049e3624471899d067a1ac2017c1eb005d014604586628077341c047402f805e087c2a181c103d200ea023c67701de01fa01dcacb08ee366401d834b010d00ee02b8051154e00ec03c8662805f087c5658543084610a402381e3005e11840428d53014d011e10f85430382011a03cc0d5026e0362023cacb08ee01e4023846707fa04cc5538e190476024450940578a86015c16e4091896a023e12f86be808f2b2c2118543010e051401284a104f209cc13f80470aee024203cc08f059a150c1608577004a0e1403c80918cc6001e06a8006811f2b2c2148477062e354c043408b8d6e1a8c09e86b280ff19b403f867880af015c1e7808a80b71c24385840500b5023636f87110e122d1c385408b89d6302a036c06d138209c41a1406b8c4a049c1f2405b8dda1c4436786f300b61c2a032c40900ca366202acc7100a901965e482d080a7014c15283091701018631484f680ab29045c0401780aa015c277400d883600da001c0030022003436540038022003425980030fae01ac006801100061f5c2ac80050966005c293806100ca20ea030c559000a149c2ee8203046a1974051806117522bfc17b4003802200347078003003600440068559000a12cc00b8bbd103614cc2c540038ab2005c00680110116000c180408b802200342448011001a12cc047871c80fb0a6c0be849c80c31cd41b9873e802f005c259806100220034034806b057a20d43eb4061801a004418084b3002e01ac03440178966005c03e81d716e21054030407d801a0044180801700d7006c2ac8005177a1c1200bc559002d01963a18bfe80b70ee4035401595c601f40de88cc801b1564002805b0da2003400a843f00b6006c6f481370cc901860ac8af0801b00343df8559000a016c00a801b09622ef4368400d80b600542588559000a006c00687c905f6162c1b7837d0fca1f34651868880b70ebc02d8015087e156400284af0036022c1318aa1177a018202dc01501e212bc00d8bbd00ca022a00ac6af095e0234237846b00d20ebc2428559002a1a8c02d86c2811f14d42938bfd046603ca046c3af095e15645de801503161ab202dc52717fa08cc4ef81350272016c2db81a505ce0812045c527050e)) (q (ReplayFast.packedGroup 6 0x74405180110d621afc1d6832100021ae40078b5c801b0014361800d0d66002c3518d8903a20212006c00d0d62000c0648137000a1b0c0548de307621fd451086a2801b000c04b83710d66204c35a800b02161a8a005ca210005002625384b309621af4357808b0d710016006800b0192051400280130012001c6a9809c80271afc35b813b0752000c2a186af062e0bfc255886117fe17743158090801b000c4fa800304d601fc0014007800e0034007800308ee013a007c4b10d7100360f485670005001e00384670166000a003c1630006001c361800d001e004c35b83a914421a8c0328bfd076e14a43598b530d71004e001801314161aea009c0010d72003c58a80290c31003e001813302761adc00086b914162b9435d80810d5d003600386c300061afc00681370cc6270c10e86a30aca151400886ba801b001c0b186bf0d86023c03984b5097212f42ea86bd0d7616ec207819b1365001e0b18009000a1afc0068b77011e001c2ea84b50b7633fc0be89b2801b04dc005c0710cc5001e001807700750016004805500071b0400386af00061af425283af005e00f2001c0070d8200140b18002800b1b0400286b9000e1abc25789d10d76103c01b81d7008e154c1d583a10a4a1ac419586b4800b1b0400386af0a4e1024002852d04c6003a002c0050882001e36080150d6e0014361800b145218f400380010d72307c1d183ad0d6a1ac441a80b10d660ddc33140079452190c2c9863f0a4e1afc14684f7095a37240038c49096a0e8c35d86bd1bfa1ad2005c005002a1adc36085270036008c0068d89090a1ae4009852d003e1afc5c88273001602b4440401587ce00f400c86b70d82005c35c8015165e0dcc35940198d6e1b041bf8662802b003400a863d005a307a00bc6c10d6e0dfc331844306f21ac200ac01b1451004629f84bd04660182007c19d00fa0b12005c2ab05d5001e25e846d165900060008477001e1b02000c015000e0134008839307860004003801515620134008800b00a60c5401082fd07322c2c076800f0056007435983e9002e025403c80e30cc5005e008801704c610ac28c85610d81005e00b85390031008650083ee80330e4c1d8801701e200640e28503096a311429586b0803b0134003802b00b9006600b8821021e1c4a00bc10f0ec100565ea801480170134003801100162fe40f28b18801701340038011001e00ac00b82fd00c60e64076800b0a32152421582630066025457f8a051a51002e003804d0056005c02e800a802f001c000802b07f20f0452f400b809a00ac003801100c601ec1cc83c5156a34a41c885ab00160942008c32b15e5003e00083f7009a00ac003806903260044610800f0026008c29383b1077e207c2ae863d0c7627141eb82fb0ade1f0a00ac04d000200ac6218bf507f100460268011084e10a40078007140a2bcc5838d28801f00ac011804d0022001c19581ef004e2bf4214800e802700ac026801300ba001a009c0070002004c1df83f6802700ac643400f800207a40f7804b11b9001e003800107ed001e0098a0b002611dc007802b002a001c417401580d6005400b850280270014015804d0026003c020801908e2016a00cc00f18e201340358045000200ac28180150256005c5fc81e903de1c0200acc7114c227ea009c559000a00ac02680110026008c007800100d6141c5308043025607a40534013809a00ac01c400f80a601340158013004a0134020801309fa0c5427f8045010e00642188263005601345a980110fd201bc01880890082004c01084fd062a13fc02283cb15820bf40f081eb003a2bc40db8bc902f200540078687007e216c1634019809a00ac15b8031002202240208013004213f418a84ff008a0f2c1a680010a3e14641618019003a08046824019911226544cb896500be0062010c4fd062a013402280011a4623e44f4805710fe03740108a370e01004e0268b53079200ac01883c70762019c20681b10026140c65c840b006a07a40b38093033100d600887e90091004e0338b53079201340158031081a06c405083cb15820c540da80131512016403781eb0069019e18a8b5307920f2c560802b00620f1c216842b014a27ac033850300262a240c881e900b1019e21681bf197216fc0f48069013500c62a88c21080e2fe4238804d00622bc46718074806300c4203827d15e62f24658808280ab11dc56540418082014e00083fc808312d4020801300a613fc5468625061a0c542cf8a6300aa016402683c900de00ac0f481eb17f200d202cc3c91a9601644e3835b06ba0b0c21681e50a49016622f870906c622c202ac30d000a0f92029c47714da301c6a3862514c1004e008802b0ab2049c03486250026109400285bf07c9004e015806900a61894008850100b2298400983ba80a711c4203817318d1010625a850308e211dc026802b000a015401cc011004b11dc020401d8a0611dc026850500de2b04002830d07ca11c40158039004a00740ff882b011900760e1805306b2007201cc503009a11dc002802b047a087c0e18b2f03d200e202cc3cf05222b02026cae5000302bc0008429016a000405780b700560106214800503de0d2c36080f100cd000600083f3112500061fa800101fe000469c8a890a0500060578041000202ec09f802b181e016405b80bf1556) (q (ReplayFast.packedGroup 2 0x24358800d0d66151c194800700ca2d8c5ff83b10bae1424028400d80021adc00286c3076e374a003c0010d6e0014361800700c9002600086b702760ea400286c30a560db4359806517fa001e1da80090d69000600286c30006003433189c30d4614ec003821d0aca29d42b3851d0a8a1acc23381f10d76) (ReplayFast.packedGroup 0 0x400586a28003000435b813b000a1b0c001853b0466))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19341 : (runProg 6 (evenMask 217) (s19341,get4 s19341 0) p19341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h44 h64 h84 h90 h94 h100 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u3 := (R (R (R (R Z4141 u20 20) u36 36) u84 84) u100 100)
  have u67 := (R (R (R (R Z4142 u20 20) u36 36) u84 84) u100 100)
  have u5 := (R (R (R (R Z4143 u20 20) u36 36) u84 84) u100 100)
  have u69 := (R (R (R (R Z4144 u20 20) u36 36) u84 84) u100 100)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have u14 := (R (R (R (R (R Z4909 u20 20) u36 36) u78 78) u84 84) u100 100)
  have u22 := (R (R (R (R (R Z5061 u20 20) u36 36) u84 84) u86 86) u100 100)
  have u29 := (R (R (R (R (R Z5103 u20 20) u36 36) u84 84) u93 93) u100 100)
  have u32 := (R (R (R (R (R Z5115 u20 20) u36 36) u84 84) u96 96) u100 100)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s19341 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5772,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1375,(R u57 Z2509 57),Z3738⟩,⟨⟨(R u65 Z415 65),Z6794,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1762 u100 100),(R (R Z2717 u84 84) u100 100),(R (R Z4846 u36 36) u100 100)⟩,⟨⟨(R u14 Z653 14),Z7241,(R u14 Z653 14),(R u14 Z653 14)⟩,Z2046,(R (R Z2925 u118 118) u128 128),(R (R Z5180 u20 20) u84 84)⟩,⟨⟨(R u29 Z1038 29),Z7698,(R u29 Z1038 29),(R u29 Z1038 29)⟩,Z2295,(R (R Z3261 u125 125) u128 128),(R (R Z5678 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5811,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u29 Z1461 29),Z2586,Z3805⟩,⟨⟨Z481,Z6926,Z481,Z481⟩,Z1898,(R u62 Z2774 62),Z4903⟩,⟨⟨(R u71 Z736 71),(R Z7297 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u57 Z2086 57),(R u121 Z2962 121),(R (R Z5450 u36 36) u100 100)⟩,⟨⟨(R u7 Z1135 7),Z7801,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u62 Z2356 62),Z3388,(R (R Z5694 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),Z5850,(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,(R (R Z1603 u93 93) u96 96),Z2632,Z3861⟩,⟨⟨(R Z541 u67 67),Z7006,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1937,Z2848,(R (R (R (R Z5136 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨Z802,(R Z7424 u28 28),Z802,Z802⟩,Z2171,(R u57 Z3034 57),Z5497⟩,⟨(R u71 Z1175 71),Z2429,Z3574,Z5711⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6329,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u65 Z1704 65),Z2663,Z3886⟩,⟨⟨Z593,Z7143,Z593,Z593⟩,(R u7 Z1993 7),Z2866,(R (R Z5156 u20 20) u84 84)⟩,⟨⟨Z859,Z7510,Z859,Z859⟩,(R Z2236 u108 108),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R Z5662 u36 36) u100 100)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z2451,Z3642,Z5741⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5783,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1384,(R u121 Z2538 121),Z3757⟩,⟨⟨(R u65 Z424 65),(R Z6847 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1788 u3 3) u36 36),(R Z2740 u61 61),Z4858⟩,⟨⟨(R u14 Z663 14),Z7257,(R u14 Z663 14),(R u14 Z663 14)⟩,Z2058,(R u57 Z2937 57),(R (R Z5185 u20 20) u84 84)⟩,⟨⟨(R (R Z1072 u69 69) u86 86),(R Z7734 u28 28),(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,(R Z2318 u61 61),Z3321,(R (R Z5682 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5821,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R u29 Z1471 29) u30 30) u61 61),Z2602,Z3826⟩,⟨⟨Z493,Z6937,Z493,Z493⟩,Z1903,(R u62 Z2783 62),(R (R Z5099 u20 20) u84 84)⟩,⟨⟨(R u71 Z745 71),Z7332,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u121 Z2112 121),(R u62 (R u57 Z2970 57) 62),Z5454⟩,⟨⟨(R u7 Z1145 7),Z7815,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u62 (R u14 Z2364 14) 62),Z3430,(R (R Z5698 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5858,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2645,Z3868⟩,⟨⟨Z546,Z7021,Z546,Z546⟩,Z1951,Z2853,(R (R Z5141 u20 20) u84 84)⟩,⟨⟨(R Z809 u96 96),(R Z7451 u28 28),(R Z809 u96 96),(R Z809 u96 96)⟩,(R (R Z2187 u110 110) u122 122),(R u121 Z3048 121),Z5503⟩,⟨(R u32 Z1202 32),Z2433,Z3593,Z5716⟩⟩,⟨⟨⟨(R u71 Z361 71),Z6716,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1729,Z2667,(R (R Z4766 u20 20) u84 84)⟩,⟨⟨(R Z597 u108 108),Z7157,(R Z597 u108 108),(R Z597 u108 108)⟩,(R u71 Z2007 71),Z2873,(R (R Z5161 u20 20) u84 84)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z7590 u28 28),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,(R Z2240 u108 108),(R u62 Z3191 62),(R (R Z5666 u36 36) u100 100)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R u44 Z2459 44),Z3651,Z5748⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5790,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1391,(R u121 Z2547 121),Z3776⟩,⟨⟨(R u65 Z431 65),Z6902,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1808,Z2758,Z4883⟩,⟨⟨(R u7 Z707 7),Z7267,(R u7 Z707 7),(R u7 Z707 7)⟩,Z2071,(R u57 Z2945 57),(R (R Z5192 u20 20) u84 84)⟩,⟨⟨(R u22 Z1079 22),(R Z7742 u28 28),(R u22 Z1079 22),(R u22 Z1079 22)⟩,Z2334,Z3333,(R (R Z5686 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5833,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 (R u29 Z1557 29) 32),(R (R Z2611 u118 118) u122 122),Z3833⟩,⟨⟨(R Z518 u3 3),Z6957,(R Z518 u3 3),(R Z518 u3 3)⟩,Z1914,(R u62 (R u22 Z2790 22) 62),(R (R (R (R Z5128 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u71 Z751 71),Z7346,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u121 Z2121 121),(R u57 Z3020 57),Z5471⟩,⟨⟨(R u71 Z1161 71),Z7847,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2401,Z3498,(R (R Z5702 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5866,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u65 Z1689 65),Z2652,Z3876⟩,⟨⟨(R u44 Z555 44),(R Z7058 u28 28),(R u44 Z555 44),(R u44 Z555 44)⟩,(R Z1973 u118 118),Z2857,(R (R Z5147 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),Z7461,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u44 Z2196 44),(R u121 Z3058 121),(R (R Z5654 u36 36) u100 100)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2439,Z3613,Z5728⟩⟩,⟨⟨⟨(R u71 Z365 71),Z6732,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1746,Z2693,Z4812⟩,⟨⟨(R u29 Z615 29),Z7194,(R u29 Z615 29),(R u29 Z615 29)⟩,(R u71 Z2016 71),Z2884,(R (R Z5169 u20 20) u84 84)⟩,⟨⟨Z958,Z7636,Z958,Z958⟩,(R u44 Z2246 44),(R (R Z3233 u61 61) u64 64),(R (R Z5670 u36 36) u100 100)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z2478 u64 64),Z3691,Z5759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5800,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u90 Z1424 90),Z2556,Z3783⟩,⟨⟨(R u90 Z469 90),Z6910,(R u90 Z469 90),(R u90 Z469 90)⟩,(R (R Z1816 u67 67) u100 100),(R (R Z2767 u118 118) u125 125),Z4892⟩,⟨⟨(R u7 Z716 7),Z7273,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z2078 u100 100),(R u121 Z2955 121),(R (R Z5446 u36 36) u100 100)⟩,⟨⟨(R (R u22 Z1098 22) u30 30),Z7769,(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,(R (R Z2346 u110 110) u125 125),Z3382,(R (R Z5690 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),Z5841,(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,Z1598,Z2619,Z3854⟩,⟨⟨Z531,Z6990,Z531,Z531⟩,(R Z1922 u69 69),Z2827,(R (R (R (R Z5132 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u32 (R u14 Z772 14) 32),Z7375,(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,(R u121 Z2128 121),(R u57 Z3030 57),Z5480⟩,⟨(R u71 Z1169 71),Z2413,Z3527,(R (R Z5706 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5872,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u65 Z1698 65),Z2658,Z3880⟩,⟨⟨Z574,Z7119,Z574,Z574⟩,(R u7 Z1984 7),Z2862,(R (R Z5151 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),Z7469,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2228,Z3071,(R (R Z5658 u36 36) u100 100)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2446,Z3617,Z5734⟩⟩,⟨⟨⟨(R u71 Z369 71),Z6749,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1758,(R Z2713 u100 100),(R (R Z4842 u36 36) u100 100)⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z7204,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,(R u71 Z2022 71),(R Z2902 u64 64),(R (R Z5175 u20 20) u84 84)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z7665,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u44 Z2254 44),Z3257,(R (R Z5674 u36 36) u100 100)⟩,⟨(R Z1364 u28 28),(R (R Z2504 u110 110) u128 128),Z3713,Z5768⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5776,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1378,(R u57 Z2512 57),Z3739⟩,⟨⟨(R u65 Z418 65),Z6795,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1763,(R (R Z2718 u84 84) u100 100),(R (R Z4847 u36 36) u100 100)⟩,⟨⟨(R u14 Z654 14),Z7247,(R u14 Z654 14),(R u14 Z654 14)⟩,(R Z2052 u36 36),(R (R Z2926 u118 118) u128 128),(R (R Z5181 u20 20) u84 84)⟩,⟨⟨(R u29 Z1041 29),Z7713,(R u29 Z1041 29),(R u29 Z1041 29)⟩,Z2299,(R Z3263 u125 125),(R (R Z5679 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5814,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u29 Z1464 29),Z2589,Z3806⟩,⟨⟨(R u90 Z482 90),Z6930,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1899,(R u62 Z2777 62),(R (R (R (R Z5090 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u71 Z739 71),Z7298,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u57 Z2089 57),(R u121 Z2963 121),(R (R Z5451 u36 36) u100 100)⟩,⟨⟨(R u7 Z1137 7),Z7806,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u62 (R u14 Z2358 14) 62),Z3390,(R (R Z5695 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z5852,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u32 Z1614 32),Z2634,Z3862⟩,⟨⟨(R Z543 u67 67),Z7007,(R Z543 u67 67),(R Z543 u67 67)⟩,Z1945,Z2850,(R (R (R (R Z5137 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z7436,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),(R u121 Z3045 121),Z5498⟩,⟨Z1177,Z2430,Z3575,Z5712⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6497,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1712,Z2664,(R (R (R (R Z4756 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R Z594 u108 108),Z7144,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u7 Z1995 7),Z2868,(R (R Z5157 u20 20) u84 84)⟩,⟨⟨Z864,Z7520,Z864,Z864⟩,(R Z2237 u108 108),(R (R Z3119 u122 122) u128 128),(R (R Z5663 u36 36) u100 100)⟩,⟨(R u90 Z1317 90),Z2452,Z3645,Z5744⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5784,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1388,(R u121 Z2541 121),Z3759⟩,⟨⟨(R u65 Z427 65),Z6855,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1789 u3 3) u36 36),(R Z2741 u61 61),Z4862⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z7260,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,Z2059,(R u57 Z2939 57),(R (R Z5188 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1073 u69 69) u86 86) u93 93),(R Z7735 u28 28),(R (R (R Z1073 u69 69) u86 86) u93 93),(R (R (R Z1073 u69 69) u86 86) u93 93)⟩,(R Z2319 u61 61),Z3326,(R (R Z5683 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5829,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R Z2607 u118 118) u122 122),Z3827⟩,⟨⟨Z503,Z6939,Z503,Z503⟩,Z1905,(R u62 Z2786 62),(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R u71 Z746 71),Z7336,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u121 Z2115 121),(R u62 (R u57 Z2971 57) 62),Z5456⟩,⟨⟨(R u7 Z1148 7),Z7817,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u62 Z2365 62),Z3451,(R (R Z5699 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5860,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2646,Z3873⟩,⟨⟨Z547,Z7038,Z547,Z547⟩,Z1957,Z2854,(R (R Z5142 u20 20) u84 84)⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z7454,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),(R u121 Z3055 121),Z5506⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z2434,Z3594,Z5719⟩⟩,⟨⟨⟨(R u71 Z362 71),Z6717,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1731,Z2668,(R (R Z4767 u20 20) u84 84)⟩,⟨⟨(R Z598 u108 108),(R Z7178 u28 28),(R Z598 u108 108),(R Z598 u108 108)⟩,(R u71 Z2010 71),Z2874,(R (R Z5162 u20 20) u84 84)⟩,⟨⟨Z917,(R Z7591 u28 28),Z917,Z917⟩,Z2241,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z5667 u36 36) u100 100)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R u44 Z2461 44),Z3675,Z5750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5793,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1392,(R u121 Z2548 121),Z3778⟩,⟨⟨Z436,Z6903,Z436,Z436⟩,(R (R Z1813 u67 67) u100 100),Z2761,Z4884⟩,⟨⟨(R u7 Z710 7),Z7269,(R u7 Z710 7),(R u7 Z710 7)⟩,Z2072,(R u57 Z2946 57),(R (R Z5443 u36 36) u100 100)⟩,⟨⟨(R u22 Z1080 22),(R Z7747 u28 28),(R u22 Z1080 22),(R u22 Z1080 22)⟩,(R (R Z2342 u110 110) u125 125),Z3335,(R (R Z5687 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z5835,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,(R u32 Z1560 32),(R (R Z2612 u118 118) u122 122),Z3837⟩,⟨⟨Z522,Z6980,Z522,Z522⟩,(R Z1919 u69 69),(R u62 (R u22 Z2792 22) 62),(R (R (R (R Z5129 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨Z758,(R Z7360 u28 28),Z758,Z758⟩,(R u121 Z2123 121),(R u57 Z3021 57),Z5472⟩,⟨(R u71 Z1163 71),Z2402,Z3501,(R (R Z5703 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5868,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u65 Z1692 65),Z2655,Z3877⟩,⟨⟨(R u44 Z561 44),Z7059,(R u44 Z561 44),(R u44 Z561 44)⟩,(R (R Z1974 u110 110) u118 118),Z2858,(R (R Z5148 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),Z7463,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u44 Z2198 44),(R u121 Z3059 121),(R (R Z5655 u36 36) u100 100)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z2441,Z3614,Z5729⟩⟩,⟨⟨⟨(R u71 Z366 71),Z6733,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1755,Z2694,(R (R Z4839 u36 36) u100 100)⟩,⟨⟨(R u29 Z618 29),Z7195,(R u29 Z618 29),(R u29 Z618 29)⟩,(R u71 Z2018 71),Z2888,(R (R Z5170 u20 20) u84 84)⟩,⟨⟨Z961,Z7641,Z961,Z961⟩,(R u44 Z2248 44),(R (R Z3234 u61 61) u64 64),(R (R Z5671 u36 36) u100 100)⟩,⟨Z1341,Z2489,Z3694,Z5761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5806,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1430,Z2560,Z3784⟩,⟨⟨Z470,Z6916,Z470,Z470⟩,Z1871,(R (R Z2769 u118 118) u125 125),Z4896⟩,⟨⟨(R u7 Z722 7),Z7277,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z2079 u100 100),(R u121 Z2956 121),(R (R Z5447 u36 36) u100 100)⟩,⟨⟨(R (R u22 Z1100 22) u30 30),Z7774,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,(R Z2347 u125 125),Z3384,(R (R Z5691 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),Z5842,(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,(R (R Z1600 u93 93) u96 96),Z2620,Z3858⟩,⟨⟨Z535,(R Z6992 u28 28),Z535,Z535⟩,(R Z1923 u69 69),Z2828,(R (R (R (R Z5133 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u32 (R u14 Z774 14) 32),Z7378,(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,Z2131,(R u57 Z3031 57),Z5485⟩,⟨(R u71 Z1171 71),Z2423,Z3528,(R (R Z5707 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6097,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u65 Z1700 65),Z2660,Z3881⟩,⟨⟨Z578,Z7121,Z578,Z578⟩,(R u7 Z1986 7),Z2863,(R (R Z5153 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),Z7473,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2232,(R u44 Z3079 44),(R (R Z5659 u36 36) u100 100)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2448,Z3619,Z5736⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z6754 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1759 u100 100),(R Z2714 u84 84),(R (R Z4843 u36 36) u100 100)⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u93 93),Z7227,(R (R (R Z649 u69 69) u78 78) u93 93),(R (R (R Z649 u69 69) u78 78) u93 93)⟩,(R u71 Z2023 71),(R Z2904 u64 64),(R (R Z5176 u20 20) u84 84)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z7672,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u44 Z2255 44),(R (R Z3258 u125 125) u128 128),(R (R Z5675 u36 36) u100 100)⟩,⟨Z1369,(R (R Z2505 u108 108) u128 128),Z3733,Z5769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5777,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1379,(R u57 Z2518 57),Z3753⟩,⟨⟨(R u65 Z421 65),Z6818,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1764 u100 100),Z2719,(R (R Z4848 u36 36) u100 100)⟩,⟨⟨(R u14 Z656 14),(R Z7248 u28 28),(R u14 Z656 14),(R u14 Z656 14)⟩,(R Z2053 u36 36),(R (R Z2928 u118 118) u128 128),(R (R Z5182 u20 20) u84 84)⟩,⟨⟨Z1062,Z7717,Z1062,Z1062⟩,Z2310,Z3318,(R (R Z5680 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5816,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R u29 Z1469 29) u30 30) u61 61),Z2590,Z3823⟩,⟨⟨(R u90 Z486 90),Z6935,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1900,(R u62 Z2780 62),(R (R Z5094 u20 20) u84 84)⟩,⟨⟨(R u71 Z740 71),Z7300,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u57 Z2095 57),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5452 u36 36) u100 100)⟩,⟨⟨(R u7 Z1139 7),Z7810,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u62 Z2360 62),Z3425,(R (R Z5696 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),Z5855,(R (R (R Z297 u69 69) u78 78) u86 86),(R (R (R Z297 u69 69) u78 78) u86 86)⟩,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2643,Z3864⟩,⟨⟨(R Z544 u67 67),Z7010,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1949,Z2851,(R (R Z5138 u20 20) u84 84)⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z7437,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),(R u121 Z3046 121),Z5500⟩,⟨Z1182,Z2431,Z3589,Z5713⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6713,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1718,Z2665,(R (R Z4757 u20 20) u84 84)⟩,⟨⟨(R Z595 u108 108),Z7150,(R Z595 u108 108),(R Z595 u108 108)⟩,(R u7 Z1996 7),Z2869,(R (R Z5158 u20 20) u84 84)⟩,⟨⟨(R u90 Z899 90),(R Z7530 u28 28),(R u90 Z899 90),(R u90 Z899 90)⟩,(R Z2238 u108 108),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z5664 u36 36) u100 100)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z2453,Z3647,Z5746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5786,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1389,(R u121 Z2542 121),Z3763⟩,⟨⟨(R u65 Z428 65),(R Z6891 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1790 u3 3) u36 36),(R Z2744 u61 61),Z4863⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z7262,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,Z2064,(R u57 Z2940 57),(R (R Z5190 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1074 u69 69) u86 86) u93 93),(R Z7738 u28 28),(R (R (R Z1074 u69 69) u86 86) u93 93),(R (R (R Z1074 u69 69) u86 86) u93 93)⟩,(R Z2320 u61 61),Z3327,(R (R Z5684 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5830,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1553,(R (R Z2608 u118 118) u122 122),Z3829⟩,⟨⟨(R Z514 u3 3),Z6943,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1909,(R u62 (R u22 Z2787 22) 62),(R (R Z5101 u20 20) u84 84)⟩,⟨⟨(R u71 Z748 71),Z7337,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u121 Z2117 121),Z3018,Z5465⟩,⟨⟨(R u7 Z1149 7),Z7818,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u62 (R u14 Z2367 14) 62),Z3455,(R (R Z5700 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5862,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u1 Z1663 1),Z2649,Z3874⟩,⟨⟨(R u44 Z550 44),(R Z7043 u28 28),(R u44 Z550 44),(R u44 Z550 44)⟩,Z1963,Z2855,(R (R Z5145 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),Z7456,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2189,(R u121 Z3056 121),Z5508⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z2435,Z3595,Z5724⟩⟩,⟨⟨⟨(R u71 Z363 71),Z6719,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1735 u36 36),Z2671,(R (R Z4801 u36 36) u100 100)⟩,⟨⟨Z599,Z7183,Z599,Z599⟩,(R u71 Z2012 71),Z2876,(R (R Z5163 u20 20) u84 84)⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z7596 u28 28),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u44 Z2243 44),Z3211,(R (R Z5668 u36 36) u100 100)⟩,⟨(R u90 Z1328 90),Z2463,Z3677,Z5755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5794,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1393,(R u121 Z2550 121),Z3780⟩,⟨⟨Z440,Z6905,Z440,Z440⟩,(R (R Z1814 u67 67) u100 100),Z2764,Z4886⟩,⟨⟨(R u7 Z713 7),Z7270,(R u7 Z713 7),(R u7 Z713 7)⟩,Z2076,(R u57 Z2947 57),(R (R Z5444 u36 36) u100 100)⟩,⟨⟨(R u22 Z1082 22),(R Z7753 u28 28),(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R (R Z2344 u110 110) u125 125),Z3341,(R (R Z5688 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z5837,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,(R u29 Z1566 29),Z2613,Z3839⟩,⟨⟨Z525,Z6983,Z525,Z525⟩,(R Z1920 u69 69),Z2825,(R (R (R (R Z5130 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u32 (R u14 Z761 14) 32),Z7367,(R u32 (R u14 Z761 14) 32),(R u32 (R u14 Z761 14) 32)⟩,(R u121 Z2125 121),(R u57 Z3022 57),Z5475⟩,⟨(R u71 Z1165 71),Z2404,Z3503,(R (R Z5704 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5869,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u65 Z1694 65),Z2656,Z3878⟩,⟨⟨(R u44 Z564 44),(R Z7072 u28 28),(R u44 Z564 44),(R u44 Z564 44)⟩,(R (R Z1975 u110 110) u118 118),Z2859,(R (R Z5149 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),Z7465,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2207,(R u121 Z3060 121),(R (R Z5656 u36 36) u100 100)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z2443,Z3615,Z5730⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z6738 u28 28),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1756,Z2697,(R (R Z4840 u36 36) u100 100)⟩,⟨⟨Z638,Z7197,Z638,Z638⟩,(R u71 Z2019 71),(R Z2899 u64 64),(R (R Z5173 u20 20) u84 84)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7644 u28 28),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u44 Z2249 44),Z3254,(R (R Z5672 u36 36) u100 100)⟩,⟨Z1358,(R (R (R Z2501 u108 108) u110 110) u128 128),Z3696,Z5765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5808,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u90 Z1436 90),Z2581,Z3801⟩,⟨⟨(R u90 Z476 90),(R Z6922 u28 28),(R u90 Z476 90),(R u90 Z476 90)⟩,Z1873,(R (R Z2770 u118 118) u125 125),Z4899⟩,⟨⟨(R u7 Z723 7),Z7284,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z2082 u100 100),(R u121 Z2957 121),(R (R Z5448 u36 36) u100 100)⟩,⟨⟨(R (R u22 Z1101 22) u30 30),Z7775,(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,(R u62 Z2351 62),Z3385,(R (R Z5692 u36 36) u100 100)⟩⟩,⟨⟨⟨Z247,Z5845,Z247,Z247⟩,(R (R Z1601 u93 93) u96 96),Z2623,Z3859⟩,⟨⟨Z538,(R Z6999 u28 28),Z538,Z538⟩,Z1925,Z2830,(R (R (R (R Z5134 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u32 Z777 32),Z7386,(R u32 Z777 32),(R u32 Z777 32)⟩,(R u44 Z2151 44),(R u57 Z3032 57),Z5486⟩,⟨(R u71 Z1172 71),Z2426,Z3531,Z5709⟩⟩,⟨⟨⟨Z334,Z6305,Z334,Z334⟩,(R u65 Z1701 65),Z2661,Z3882⟩,⟨⟨Z580,(R Z7135 u28 28),Z580,Z580⟩,(R u7 Z1987 7),Z2864,(R (R Z5154 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),Z7480,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2233,(R (R Z3093 u28 28) u64 64),(R (R Z5660 u36 36) u100 100)⟩,⟨(R u121 Z1276 121),Z2449,Z3620,Z5739⟩⟩,⟨⟨⟨(R u1 Z389 1),Z6755,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1760 u100 100),(R (R Z2715 u84 84) u100 100),(R (R Z4844 u36 36) u100 100)⟩,⟨⟨(R (R (R Z650 u69 69) u78 78) u93 93),Z7237,(R (R (R Z650 u69 69) u78 78) u93 93),(R (R (R Z650 u69 69) u78 78) u93 93)⟩,Z2030,Z2910,(R (R Z5178 u20 20) u84 84)⟩,⟨⟨Z1023,(R Z7688 u28 28),Z1023,Z1023⟩,(R u44 Z2258 44),(R (R Z3259 u125 125) u128 128),(R (R Z5676 u36 36) u100 100)⟩,⟨Z1372,(R (R (R Z2506 u108 108) u110 110) u128 128),Z3735,Z5770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5781,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1381,(R u121 Z2535 121),Z3756⟩,⟨⟨(R u65 Z422 65),(R Z6839 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1787 u3 3) u36 36),Z2735,Z4857⟩,⟨⟨(R u14 Z657 14),(R Z7251 u28 28),(R u14 Z657 14),(R u14 Z657 14)⟩,(R Z2055 u36 36),(R (R Z2930 u118 118) u128 128),(R (R Z5184 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1070 u69 69) u86 86) u93 93),(R Z7733 u28 28),(R (R (R Z1070 u69 69) u86 86) u93 93),(R (R (R Z1070 u69 69) u86 86) u93 93)⟩,(R Z2316 u61 61),Z3319,(R (R Z5681 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5817,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R u29 Z1470 29) u30 30) u61 61),Z2596,Z3824⟩,⟨⟨(R Z488 u78 78),(R Z6936 u28 28),(R Z488 u78 78),(R Z488 u78 78)⟩,Z1902,(R u62 (R u22 Z2781 22) 62),(R (R Z5098 u20 20) u84 84)⟩,⟨⟨(R u71 Z742 71),Z7302,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u57 Z2100 57),(R u62 (R u57 Z2966 57) 62),(R (R Z5453 u36 36) u100 100)⟩,⟨⟨(R u7 Z1141 7),Z7811,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u62 Z2362 62),Z3427,(R (R Z5697 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z5857,(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2644,Z3866⟩,⟨⟨(R Z545 u67 67),Z7017,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1950,Z2852,(R (R Z5139 u20 20) u84 84)⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z7442,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,(R (R Z2186 u108 108) u122 122),(R u121 Z3047 121),Z5501⟩,⟨(R u32 (R u22 Z1197 22) 32),Z2432,Z3591,Z5715⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6715,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1720,Z2666,(R (R Z4761 u20 20) u84 84)⟩,⟨⟨(R Z596 u108 108),Z7153,(R Z596 u108 108),(R Z596 u108 108)⟩,(R u7 Z1997 7),Z2872,(R (R Z5160 u20 20) u84 84)⟩,⟨⟨(R u90 Z910 90),(R Z7588 u28 28),(R u90 Z910 90),(R u90 Z910 90)⟩,(R Z2239 u108 108),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R Z5665 u36 36) u100 100)⟩,⟨(R u90 Z1322 90),Z2454,Z3649,Z5747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5787,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1390,(R u121 Z2544 121),Z3775⟩,⟨⟨(R u65 Z430 65),Z6892,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1805,Z2757,Z4865⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z7265,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,Z2070,(R u57 Z2941 57),(R (R Z5191 u20 20) u84 84)⟩,⟨⟨(R u22 Z1077 22),(R Z7739 u28 28),(R u22 Z1077 22),(R u22 Z1077 22)⟩,Z2332,Z3328,(R (R Z5685 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5832,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 (R u29 Z1554 29) 32),(R Z2610 u122 122),Z3830⟩,⟨⟨(R Z515 u3 3),Z6945,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1911,(R u62 Z2789 62),(R (R (R (R Z5127 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u71 Z749 71),Z7344,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u121 Z2119 121),(R u57 Z3019 57),Z5470⟩,⟨⟨(R u71 Z1158 71),Z7826,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 (R u14 Z2368 14) 62),Z3456,(R (R Z5701 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5863,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u1 Z1672 1),Z2651,Z3875⟩,⟨⟨(R u44 Z553 44),Z7044,(R u44 Z553 44),(R u44 Z553 44)⟩,(R (R Z1971 u110 110) u118 118),Z2856,(R (R Z5146 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),Z7458,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u44 Z2194 44),(R u121 Z3057 121),(R (R Z5653 u36 36) u100 100)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z2437,Z3596,Z5726⟩⟩,⟨⟨⟨(R u71 Z364 71),Z6720,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1744,Z2677,Z4811⟩,⟨⟨(R u29 (R u14 Z609 14) 29),(R Z7192 u28 28),(R u29 (R u14 Z609 14) 29),(R u29 (R u14 Z609 14) 29)⟩,(R u71 Z2013 71),Z2877,(R (R Z5165 u20 20) u84 84)⟩,⟨⟨Z954,Z7634,Z954,Z954⟩,(R u44 Z2245 44),(R (R Z3232 u61 61) u64 64),(R (R Z5669 u36 36) u100 100)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R u44 Z2472 44),Z3689,Z5758⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5796,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u90 Z1423 90),(R u121 Z2551 121),Z3782⟩,⟨⟨(R u14 Z453 14),Z6906,(R u14 Z453 14),(R u14 Z453 14)⟩,(R (R Z1815 u67 67) u100 100),(R (R Z2766 u118 118) u125 125),Z4891⟩,⟨⟨(R u7 Z714 7),Z7271,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z2077 u100 100),(R (R u57 Z2948 57) u61 61),(R (R Z5445 u36 36) u100 100)⟩,⟨⟨(R u22 Z1088 22),(R Z7758 u28 28),(R u22 Z1088 22),(R u22 Z1088 22)⟩,(R (R Z2345 u110 110) u125 125),Z3351,(R (R Z5689 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z5840,(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,Z1597,Z2618,Z3841⟩,⟨⟨Z529,Z6985,Z529,Z529⟩,(R Z1921 u69 69),Z2826,(R (R (R (R Z5131 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u32 (R u14 Z770 14) 32),Z7368,(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,(R u121 Z2126 121),(R u57 Z3029 57),Z5476⟩,⟨(R u71 Z1167 71),Z2407,Z3505,(R (R Z5705 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5870,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u65 Z1695 65),Z2657,Z3879⟩,⟨⟨Z573,Z7073,Z573,Z573⟩,(R (R Z1976 u110 110) u118 118),Z2860,(R (R Z5150 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),Z7467,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2226,Z3069,(R (R Z5657 u36 36) u100 100)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2444,Z3616,Z5732⟩⟩,⟨⟨⟨(R u71 Z368 71),Z6739,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1757,Z2703,(R (R Z4841 u36 36) u100 100)⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u93 93),Z7203,(R (R (R Z646 u69 69) u78 78) u93 93),(R (R (R Z646 u69 69) u78 78) u93 93)⟩,(R u71 Z2021 71),(R Z2900 u64 64),(R (R Z5174 u20 20) u84 84)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7650 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u44 Z2252 44),Z3255,(R (R Z5673 u36 36) u100 100)⟩,⟨(R Z1363 u28 28),(R (R (R Z2503 u108 108) u110 110) u128 128),Z3710,Z5766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5810,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1445 u84 84) u96 96),Z2582,Z3803⟩,⟨⟨(R u90 Z480 90),Z6923,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1879,(R Z2771 u125 125),Z4901⟩,⟨⟨(R u71 Z733 71),Z7286,(R u71 Z733 71),(R u71 Z733 71)⟩,Z2083,(R u121 Z2961 121),(R (R Z5449 u36 36) u100 100)⟩,⟨⟨(R u7 Z1132 7),Z7777,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 Z2354 62),Z3386,(R (R Z5693 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),Z5848,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,(R (R Z1602 u93 93) u96 96),Z2630,Z3860⟩,⟨⟨(R Z540 u67 67),(R Z7000 u28 28),(R Z540 u67 67),(R Z540 u67 67)⟩,Z1934,Z2836,(R (R (R (R Z5135 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨Z791,Z7390,Z791,Z791⟩,Z2161,(R u57 Z3033 57),Z5488⟩,⟨(R u71 Z1174 71),Z2428,Z3572,Z5710⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6309 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u65 Z1703 65),Z2662,Z3883⟩,⟨⟨Z586,Z7142,Z586,Z586⟩,(R u7 Z1990 7),Z2865,(R (R Z5155 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),Z7482,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2235,Z3106,(R (R Z5661 u36 36) u100 100)⟩,⟨(R u121 Z1277 121),Z2450,Z3632,Z5740⟩⟩,⟨⟨⟨(R u1 Z398 1),Z6764,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1761 u100 100),(R (R Z2716 u84 84) u100 100),(R (R Z4845 u36 36) u100 100)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z7240,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,Z2044,Z2923,(R (R Z5179 u20 20) u84 84)⟩,⟨⟨(R u29 (R u22 Z1032 22) 29),(R Z7696 u28 28),(R u29 (R u22 Z1032 22) 29),(R u29 (R u22 Z1032 22) 29)⟩,(R u44 Z2261 44),(R (R Z3260 u125 125) u128 128),(R (R Z5677 u36 36) u100 100)⟩,⟨Z1373,Z2507,Z3737,Z5771⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19341 ok19341)
