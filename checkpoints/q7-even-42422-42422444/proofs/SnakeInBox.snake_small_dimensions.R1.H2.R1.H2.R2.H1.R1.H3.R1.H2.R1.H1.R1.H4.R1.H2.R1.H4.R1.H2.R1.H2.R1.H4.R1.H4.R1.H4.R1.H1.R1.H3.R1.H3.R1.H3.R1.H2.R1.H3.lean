import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s41656 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473693) (lf 8560117997202043240474) (lf 155653)) (node (lf 2886000675) (lf 837764097147093036) (lf 2886000675) (lf 2886000675)) (node (lf 35738356228145) (lf 131949449314376) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101304993) (lf 1130525565012131902) (lf 15101304993) (lf 15101304993))) (node (node (lf 95118293082253) (lf 3457357) (lf 8191237164420267802660) (lf 95118293082253)) (node (lf 58827831877675) (lf 954862085102796852) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166948361) (lf 126452293894246) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 7305604282303086018568) (lf 1908841) (lf 1908841))) (node (node (lf 14295408787) (lf 819740903416971292) (lf 8560145030894435418160) (lf 14295408787)) (node (lf 16040452263) (lf 1026922976333267002) (lf 16040452263) (lf 16040452263)) (node (lf 16175079569) (lf 1130500273425743892) (lf 16175079569) (lf 16175079569)) (node (lf 132507192090799) (lf 6051198665889813790732) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 8043618172539944263818) (lf 819740902141902876) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16577405111) (lf 1053958868151468096) (lf 16577405111) (lf 16577405111)) (node (lf 12691900403601495457864) (lf 1130534359360454692) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 13872496543862660726840) (lf 8781505939988143390732) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1597587) (lf 3309867) (lf 7305658338692754096160) (lf 1597587)) (node (lf 55528894341157) (lf 8265096202707324796972) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 8412679184486756958292) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 1103500669249847366) (lf 1876069) (lf 1876069))) (node (node (lf 647215) (lf 3440987) (lf 8560081975002093977638) (lf 647215)) (node (lf 8633913991695749628042) (lf 7896044233139708969014) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314784459) (lf 1130500272620437512) (lf 129207314784459) (lf 129207314784459)) (node (lf 131957033582820) (lf 8781388844198808289288) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1499283) (lf 1053944576715079738) (lf 7305766438277950718008) (lf 1499283)) (node (lf 131953275011216) (lf 8043699252721969889338) (lf 131953275011216) (lf 131953275011216)) (node (lf 14698602707) (lf 1130494776270176282) (lf 14698602707) (lf 14698602707)) (node (lf 16175177961) (lf 6789095450437302304780) (lf 16175177961) (lf 16175177961))) (node (node (lf 103914386186389) (lf 1026906483658850332) (lf 103914386186389) (lf 103914386186389)) (node (lf 66524816023605) (lf 125352379449408) (lf 66524816023605) (lf 66524816023605)) (node (lf 122610245066955) (lf 1130531060959739942) (lf 122610245066955) (lf 122610245066955)) (node (lf 8523735103) (lf 6125039689778361270292) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 7305793446681575456800) (lf 13221568645)) (node (lf 100617059360931) (lf 8043600170231632674868) (lf 100617059360931) (lf 100617059360931)) (node (lf 125908377182403) (lf 981902374564741206) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 1103509466550960216) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288473613) (lf 3424615) (lf 8191246172719034187814) (lf 3288473613)) (node (lf 103915728511141) (lf 100063611715638) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793849541) (lf 1103463281961631756) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224444023324234498250) (lf 7010555456314998652936) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1777801) (lf 112159515148364) (lf 8560262128882793775160) (lf 1777801)) (node (lf 1387139475112869924) (lf 1008908579568877626) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 121510330671253) (lf 1103483074513403936) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056439) (lf 7969732107153134878732) (lf 2056439) (lf 2056439))) (node (node (lf 6375612447) (lf 8486457122796149047324) (lf 6375612447) (lf 6375612447)) (node (lf 105015911276715) (lf 1026937269984591944) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832804045) (lf 1103483075587145776) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 6494019607249497178132) (lf 3252619) (lf 3252619)))) (node (node (node (lf 106507) (lf 3211591) (lf 7969759141945038684196) (lf 106507)) (node (lf 3825524745) (lf 1053941275965259828) (lf 3825524745) (lf 3825524745)) (node (lf 98531217821735768226848774) (lf 1053962168028708954) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288199) (lf 7305541231908302716936) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1220755) (lf 3506547) (lf 8560118005998136262698) (lf 1220755)) (node (lf 4228259887) (lf 1008906380142968886) (lf 4228259887) (lf 4228259887)) (node (lf 1695947) (lf 1130511268005314572) (lf 1695947) (lf 1695947)) (node (lf 1957999) (lf 8560145008904202862600) (lf 1957999) (lf 1957999))) (node (node (lf 50031738724379) (lf 6641602571436743295004) (lf 7969885260326791331908) (lf 50031738724379)) (node (lf 9002857885867424645268) (lf 125351037042752) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967038151) (lf 1130500274499485732) (lf 14967038151) (lf 14967038151)) (node (lf 8121147495) (lf 7010555458514021908492) (lf 8121147495) (lf 8121147495))) (node (node (lf 53328528777233) (lf 85770363666460) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738356244535) (lf 1026943867054456904) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195679) (lf 1103489673193881656) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211535) (lf 6789122479731647971354) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286739) (lf 3211553) (lf 8191210137324945391642) (lf 286739)) (node (lf 15235063971) (lf 981879282807078956) (lf 15235063971) (lf 15235063971)) (node (lf 4362592289) (lf 954875279644983372) (lf 4362592289) (lf 4362592289)) (node (lf 6913040483) (lf 1103490773510832196) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552966797) (lf 3391829) (lf 8781541981979301953572) (lf 112711552966797)) (node (lf 90068884532267569981440010) (lf 981883682867068980) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 1103458883646619656) (lf 1663051) (lf 1663051)) (node (lf 7584161895) (lf 6493974564656153624584) (lf 7584161895) (lf 7584161895))) (node (node (lf 10537312389) (lf 837764098019508268) (lf 8560172052492199690288) (lf 10537312389)) (node (lf 4362477615) (lf 102262634971194) (lf 4362477615) (lf 4362477615)) (node (lf 1080987069697327248) (lf 1103489670777962516) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 131407411994799) (lf 6789068428839538032652) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143888236565) (lf 7527109337371195686940) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802505322663) (lf 981902372551442496) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272279) (lf 1103483074916057126) (lf 15101272279) (lf 15101272279)) (node (lf 2056429) (lf 8781532961585907662860) (lf 2056429) (lf 2056429)))) (node (node (node (lf 872488965) (lf 3457325) (lf 7969759139746015428640) (lf 872488965)) (node (lf 99517413499013) (lf 8486484153190006341676) (lf 99517413499013) (lf 99517413499013)) (node (lf 15235375299) (lf 981901275053113428) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339044) (lf 1103509465343000646) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1433745) (lf 3277151) (lf 7305739406784581795878) (lf 1433745)) (node (lf 24741897609229) (lf 8633913996089433210934) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 1103489669972656136) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16108036324) (lf 7010510420318724866056) (lf 16108036324) (lf 16108036324))) (node (node (lf 1761463) (lf 116557561364544) (lf 7305793459875714990136) (lf 1761463)) (node (lf 3959873587) (lf 918836587021303866) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 1130511268944838682) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 7969687071156861091852) (lf 974947) (lf 974947))) (node (node (lf 103914654638221) (lf 85770363207708) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416630964) (lf 1080992560946430016) (lf 12416630964) (lf 12416630964)) (node (lf 9224371956933029675210) (lf 1103483075184492586) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1040505) (lf 7305631310497920057364) (lf 1040505) (lf 1040505)))) (node (node (node (lf 11074183301) (lf 3473723) (lf 7969885240535582031904) (lf 11074183301)) (node (lf 100067236438178) (lf 819754096684089396) (lf 100067236438178) (lf 100067236438178)) (node (lf 125908377182341) (lf 1035945570093285462) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616103) (lf 1103509466953613406) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 9731940489) (lf 3441003) (lf 8560199068592405823526) (lf 9731940489)) (node (lf 130304007577741) (lf 100063611781174) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758931085) (lf 1103469879031496716) (lf 13758931085) (lf 13758931085)) (node (lf 9224444022773874507946) (lf 8560081958509419560968) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14563942549) (lf 1053962166686400519) (lf 7969876249829001691198) (lf 14563942549)) (node (lf 101716973740197) (lf 1035930176930496570) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 1130512368859136032) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056419) (lf 7010510422517748121612) (lf 2056419) (lf 2056419))) (node (node (lf 10805829787) (lf 8486484144393913319452) (lf 10805829787) (lf 10805829787)) (node (lf 9224227824150620029082) (lf 116556688949320) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 1130511270421233712) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 7969786154746709934100) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155211) (lf 3342663) (lf 7305703376888051138596) (lf 1155211)) (node (lf 3288637449) (lf 954862082686779444) (lf 3288637449) (lf 3288637449)) (node (lf 117661570228418) (lf 1026943868396666976) (lf 117661570228418) (lf 117661570228418)) (node (lf 131407143526567) (lf 5682263782215928414216) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1269907) (lf 3449251) (lf 8560172049193664806954) (lf 1269907)) (node (lf 7449468971) (lf 1035927978309894198) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 1130514566540247052) (lf 13893198023) (lf 13893198023)) (node (lf 69826572574823) (lf 7453376393276635529224) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 85232590957989897477251082) (lf 8412490002516081475612) (lf 8560262135479863541828) (lf 85232590957989897477251082)) (node (lf 65425170161703) (lf 8456306752) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777753) (lf 1130507971080994852) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 7010591487311040937996) (lf 8523800663) (lf 8523800663))) (node (node (lf 87046201075363972919820304) (lf 810742498980167724) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 96111964126363120197550110) (lf 1035953265466703944) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8265145767599913156766) (lf 1103500668310323256) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326223) (lf 7969714100451206758426) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 6125057710773940551712) (lf 1138821)) (node (lf 12013887651) (lf 94566053576748) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 8634103159368411021388) (lf 1597507) (lf 1597507)) (node (lf 15772459235) (lf 1130522266879852612) (lf 15772459235) (lf 15772459235))) (node (node (lf 7527046286980976582794) (lf 3539285) (lf 6789167522324991524902) (lf 7527046286980976582794)) (node (lf 129205167038635) (lf 1035926878395613236) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829979623499) (lf 1103469878763061256) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584161893) (lf 7969714090555602108424) (lf 7584161893) (lf 7584161893))) (node (node (lf 14295408773) (lf 98965375156276) (lf 8560181059691454447664) (lf 14295408773)) (node (lf 7583834161) (lf 963872580610621498) (lf 7583834161) (lf 7583834161)) (node (lf 5839167571) (lf 1103500665894404116) (lf 5839167571) (lf 5839167571)) (node (lf 1080995317913600174) (lf 7453151215494289850380) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1279039888305635348) (lf 8855274910680699322396) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1515577) (lf 117655797940288) (lf 1515577) (lf 1515577)) (node (lf 52232909840411) (lf 1130511269750145062) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007261) (lf 6051225691885624573972) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 7010591498306157215776) (lf 1409392645)) (node (lf 810742502000967812) (lf 1026915281496997932) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55530505183301) (lf 1008922873220038740) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474425509) (lf 1130522267282505802) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1695883) (lf 3375461) (lf 8560118003799113007142) (lf 1695883)) (node (lf 1351106279510409228) (lf 918834384642506806) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1679437) (lf 1130514566271811592) (lf 1679437) (lf 1679437)) (node (lf 1630363545429098538) (lf 8560036922513145774088) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1319061) (lf 128652189450304) (lf 7453376419664914595896) (lf 1319061)) (node (lf 12148170899) (lf 954865384040333370) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522516036) (lf 1130525562596212762) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 811059) (lf 7010483400919983849484) (lf 811059) (lf 811059))) (node (node (lf 8117288054694580748428) (lf 1026906483658915868) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1414164371814629418) (lf 131949851967552) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956382669815962) (lf 1130511270018580522) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 991345) (lf 7231862348601457147924) (lf 991345) (lf 991345)))) (node (node (node (lf 319495) (lf 3309887) (lf 6494001601647080685604) (lf 319495)) (node (lf 1035927981531652258) (lf 98960878862388) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026937276495052932) (lf 1008926171352268890) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214782563847118798886) (lf 1130534363923857512) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10805715081) (lf 3162479) (lf 6789194546121779052586) (lf 10805715081)) (node (lf 8707709976289488486564) (lf 918834387998048310) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 1130494775330652172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726061) (lf 7305739390291907379208) (lf 15906726061) (lf 15906726061))) (node (node (lf 12416458889) (lf 123154631426144) (lf 8191246185913173721150) (lf 12416458889)) (node (lf 103916265447589) (lf 1080966173204283450) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151174) (lf 1103509462792863776) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 7969741114352389636108) (lf 1859763) (lf 1859763))) (node (node (lf 1302683) (lf 8412724189696705167388) (lf 1302683) (lf 1302683)) (node (lf 12685107381) (lf 1053959967663112264) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451415) (lf 1103500667773452336) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260681) (lf 7969822183543728963604) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1155085) (lf 3195211) (lf 7010591500505180471332) (lf 1155085)) (node (lf 7046733833) (lf 98964100153396) (lf 7046733833) (lf 7046733833)) (node (lf 1035945575865442498) (lf 8855473108646722584676) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131407143297191) (lf 6789068426640514777096) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161240211) (lf 3187075) (lf 7231952435987167510576) (lf 14161240211)) (node (lf 11879702699) (lf 1080963974583681078) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 1103509461450686476) (lf 16040714439) (lf 16040714439)) (node (lf 61030076833839) (lf 8781541966586139164680) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 120407194837147) (lf 810733699129049116) (lf 8781560015069509140550) (lf 120407194837147)) (node (lf 11437512784544503578662) (lf 1026932871938015296) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348809) (lf 1103492970386636836) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986667575) (lf 7969822179145682452492) (lf 7986667575) (lf 7986667575))) (node (node (lf 15100813471) (lf 8412535047308448284716) (lf 15100813471) (lf 15100813471)) (node (lf 105015911309487) (lf 125352782102600) (lf 105015911309487) (lf 105015911309487)) (node (lf 1004422578034032798) (lf 1130531062167699512) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162395) (lf 7305703371390492999706) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204363) (lf 3162411) (lf 8560027928508030550048) (lf 1204363)) (node (lf 3557072931) (lf 94566053642284) (lf 3557072931) (lf 3557072931)) (node (lf 13356277955) (lf 1053954471044661324) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 1130531062973005892) (lf 15504007363) (lf 15504007363))) (node (node (lf 647185) (lf 3277145) (lf 7010555472807673069606) (lf 647185)) (node (lf 6862972516324592599178) (lf 98964503199796) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291179273090748661770) (lf 1103473177297993736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121098345) (lf 6789140484234552836104) (lf 8121098345) (lf 8121098345))) (node (node (lf 117110136348821) (lf 100064887291958) (lf 8560262124484747264048) (lf 117110136348821)) (node (lf 97318457409680) (lf 1053944574500208698) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430150867) (lf 1130534358286712852) (lf 14430150867) (lf 14430150867)) (node (lf 7584210993) (lf 8781316788803793485836) (lf 7584210993) (lf 7584210993))) (node (node (lf 88521223397525) (lf 918820090991345692) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362543159) (lf 1080987063388209216) (lf 4362543159) (lf 4362543159)) (node (lf 1558295504352788506) (lf 1103500667102363686) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1810621) (lf 7231817312605183361044) (lf 1810621) (lf 1810621)))) (node (node (node (lf 4630814725) (lf 3506485) (lf 8560118000500578123808) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 1080958476622889004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 1053958869091172436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307497435301) (lf 1130531063375659082) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 927837191354318986) (lf 3506533) (lf 8560145025396877279270) (lf 927837191354318986)) (node (lf 130304007577771) (lf 1026920777310011446) (lf 130304007577771) (lf 130304007577771)) (node (lf 1495237412451287052) (lf 1130525561388253192) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411962059) (lf 7305676339897124077576) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1319049) (lf 8456241163) (lf 8781541992974418231352) (lf 1319049)) (node (lf 12550824099) (lf 8634058113476532584506) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530437) (lf 1130493677161185312) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056437) (lf 6493992581253686394892) (lf 2056437) (lf 2056437))) (node (node (lf 8117414157133615890572) (lf 918820093944234012) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 105016045559979) (lf 112158239719496) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853149) (lf 1130525563669954602) (lf 14832853149) (lf 14832853149)) (node (lf 925761) (lf 6789149498030877360148) (lf 925761) (lf 925761)))) (node (node (node (lf 4899086345) (lf 3195205) (lf 8560036937906308562980) (lf 4899086345)) (node (lf 7046750245) (lf 981883680853590068) (lf 7046750245) (lf 7046750245)) (node (lf 47834058006599) (lf 1035947769116541018) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608643239) (lf 6124949611188743929864) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1319057) (lf 3482023) (lf 8560081977201117233194) (lf 1319057)) (node (lf 8707709976289488437388) (lf 963870383869182006) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731147) (lf 1103483073171226636) (lf 7449731147) (lf 7449731147)) (node (lf 15906676941) (lf 8781478916191355863048) (lf 15906676941) (lf 15906676941))) (node (node (lf 972878685320413320) (lf 128650914381831) (lf 8191327250706466537534) (lf 972878685320413320)) (node (lf 9002857885867424759972) (lf 116553870278720) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 1130494776941264932) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007253) (lf 7305676342096147333132) (lf 2007253) (lf 2007253))) (node (node (lf 1826975) (lf 1035913684256079900) (lf 1826975) (lf 1826975)) (node (lf 12685058205) (lf 1035947767908483144) (lf 12685058205) (lf 12685058205)) (node (lf 105785658228184424395685918) (lf 1130531061630828592) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244301) (lf 8560145015501272629268) (lf 3244301) (lf 3244301)))) (node (node (node (lf 81000834017446539126980612) (lf 3342667) (lf 8781478931584518651940) (lf 81000834017446539126980612)) (node (lf 7046897673) (lf 7896161325630509187124) (lf 7046897673) (lf 7046897673)) (node (lf 57730333745223) (lf 1080989262948466788) (lf 57730333745223) (lf 57730333745223)) (node (lf 8781695141208057757862) (lf 8559955857719852957704) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10182981046450943836164) (lf 3383707) (lf 8560118009296671146032) (lf 10182981046450943836164)) (node (lf 11745452199) (lf 954865381221597242) (lf 11745452199) (lf 11745452199)) (node (lf 16175079631) (lf 1130488178797658132) (lf 16175079631) (lf 16175079631)) (node (lf 110621361578709332299202606) (lf 8560262102494514708488) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 120409073901723) (lf 810733703289798684) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091751) (lf 112158642372672) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 1130525563267301412) (lf 66526963769429) (lf 66526963769429)) (node (lf 135805122822326) (lf 7305766414088694906892) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 15100813457) (lf 837764093523214380) (lf 15100813457) (lf 15100813457)) (node (lf 105015844192414) (lf 126452293746760) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101321437) (lf 1130512370872401982) (lf 15101321437) (lf 15101321437)) (node (lf 3293467) (lf 7231952423892539605018) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 286725) (lf 3490077) (lf 7305766421785276301338) (lf 286725)) (node (lf 11208532131) (lf 94562832351276) (lf 11208532131) (lf 11208532131)) (node (lf 35738356228129) (lf 131949851967560) (lf 35738356228129) (lf 35738356228129)) (node (lf 15101272225) (lf 1103509464806129726) (lf 15101272225) (lf 15101272225))) (node (node (lf 112710479126669) (lf 3490125) (lf 8560172045895129923620) (lf 112710479126669)) (node (lf 90067113590792198824411146) (lf 954862085505450036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259970569) (lf 1080992561483350122) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 7969687068957837836296) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516339626131) (lf 85766202163207) (lf 8781505959779352690736) (lf 99516339626131)) (node (lf 16040583343) (lf 1035930175722225722) (lf 16040583343) (lf 16040583343)) (node (lf 131956429406412) (lf 1103483073708097556) (lf 131956429406412) (lf 131956429406412)) (node (lf 132507192058063) (lf 6124985642184786214924) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 8043618171440365453450) (lf 819740902544556060) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819292339) (lf 1080980466318344256) (lf 12819292339) (lf 12819292339)) (node (lf 12691900407449987498056) (lf 1130496976098770982) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056427) (lf 7305793435686459179020) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1597603) (lf 3326251) (lf 7969741125347505913888) (lf 1597603)) (node (lf 99517413499043) (lf 8855392013067104190508) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161600707) (lf 8634040113371674230868) (lf 14161600707) (lf 14161600707)) (node (lf 57731139264581) (lf 1130522267014070342) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 81605370723245044590002182) (lf 3473755) (lf 8781442903887011250214) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 8043618185729653817398) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 1103483072902791176) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957033582820) (lf 6272640657369000624136) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1761427) (lf 102263910498362) (lf 7969849224932702535736) (lf 1761427)) (node (lf 1466419) (lf 8486421110491804434490) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 1130496975293464602) (lf 14430134467) (lf 14430134467)) (node (lf 16175177905) (lf 7010456379322219577356) (lf 16175177905) (lf 16175177905))) (node (node (lf 103914386186381) (lf 1035913683047809052) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120639541) (lf 125352782102592) (lf 8120639541) (lf 8120639541)) (node (lf 122610245066907) (lf 1103512761730449446) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523604031) (lf 6789122476433113088020) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 7969876233336327274528) (lf 10000375941)) (node (lf 127005338427555) (lf 8412535051706494795828) (lf 127005338427555) (lf 127005338427555)) (node (lf 125908377247941) (lf 981902374967394390) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 1130531064315183192) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2214731785) (lf 3457383) (lf 8560181054193896308774) (lf 2214731785)) (node (lf 97318390243469) (lf 100064014368822) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 1130484879725854732) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234498218) (lf 7305703361494888349704) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1777849) (lf 116557561659476) (lf 8560289150480558047288) (lf 1777849)) (node (lf 1387139475112869908) (lf 1026922977675739194) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9003002018649834406084) (lf 1130507970812559392) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023651) (lf 8560027917512914272268) (lf 2023651) (lf 2023651))) (node (node (lf 4228112411) (lf 954848890963263516) (lf 4228112411) (lf 4228112411)) (node (lf 105015911211163) (lf 1053958868151468104) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832803997) (lf 1130504673351368752) (lf 14832803997) (lf 14832803997)) (node (lf 3260675) (lf 7010555462912068419604) (lf 3260675) (lf 3260675)))) (node (node (node (lf 221195) (lf 3227975) (lf 8560054952304818077732) (lf 221195)) (node (lf 7046897703) (lf 1080962874132135988) (lf 7046897703) (lf 7046897703)) (node (lf 98531217821735768159698950) (lf 1080983765390327898) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805324288167) (lf 7453115184498247565320) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10403094675) (lf 3252619) (lf 7231979454286396899370) (lf 10403094675)) (node (lf 7449485359) (lf 1026920778652483638) (lf 7449485359) (lf 7449485359)) (node (lf 1695943) (lf 1103490769752735756) (lf 1695943) (lf 1695943)) (node (lf 62129856929895) (lf 7305793433487435923464) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 50031738740763) (lf 6862963500321660567580) (lf 8191246189211708604484) (lf 50031738740763)) (node (lf 1499191) (lf 126450682888256) (lf 1499191) (lf 1499191)) (node (lf 16577716439) (lf 1103483074781839396) (lf 16577716439) (lf 16577716439)) (node (lf 8121147479) (lf 7305703363693911605260) (lf 8121147479) (lf 8121147479))) (node (node (lf 53330676293661) (lf 6715425585324827770924) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823350956091) (lf 1080987063388209224) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025162959) (lf 1103490772705525816) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244303) (lf 7010483408616565243930) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548883) (lf 3244321) (lf 8560145018799807512602) (lf 548883)) (node (lf 11476983971) (lf 1026915279751872556) (lf 11476983971) (lf 11476983971)) (node (lf 35737953509409) (lf 963882478497087564) (lf 35737953509409) (lf 35737953509409)) (node (lf 7181475939) (lf 1130512371275055172) (lf 7181475939) (lf 7181475939))) (node (node (lf 6346382602072256233604) (lf 3424597) (lf 8191327236412815376420) (lf 6346382602072256233604)) (node (lf 96218878664867) (lf 1008905280631341108) (lf 96218878664867) (lf 96218878664867)) (node (lf 50033081294923) (lf 1130480481410842632) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500755017) (lf 6789122469836043321352) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 12147990677) (lf 94567328645164) (lf 7453376415266868084784) (lf 12147990677)) (node (lf 4362477613) (lf 102263037624378) (lf 4362477613) (lf 4362477613)) (node (lf 131956429406352) (lf 1103490770289606676) (lf 131956429406352) (lf 131956429406352)) (node (lf 1080995317913796814) (lf 7010429357724455305228) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 18143888236557) (lf 7896044218846057807900) (lf 18143888236557) (lf 18143888236557)) (node (lf 16577454263) (lf 1008923970718318656) (lf 16577454263) (lf 16577454263)) (node (lf 15101272277) (lf 1130504672680280102) (lf 15101272277) (lf 15101272277)) (node (lf 2056413) (lf 7453376395475658784780) (lf 2056413) (lf 2056413)))) (node (node (node (lf 1409359877) (lf 3506477) (lf 7305703374689027883040) (lf 1409359877)) (node (lf 125906229502117) (lf 981879284820557868) (lf 125906229502117) (lf 125906229502117)) (node (lf 8338874188302428700867) (lf 8412724220483030745172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603336999258325028) (lf 1130531063107223622) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1695889) (lf 3318163) (lf 7453313359374526644262) (lf 1695889)) (node (lf 26941055082509) (lf 837769594302578742) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478226456714) (lf 1130511267736879112) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1925227) (lf 7305658325498614562824) (lf 1925227) (lf 1925227))) (node (node (lf 12282224787) (lf 119856096297024) (lf 7969876246530466807864) (lf 12282224787)) (node (lf 12282405043) (lf 7896161328929044070458) (lf 12282405043) (lf 12282405043)) (node (lf 8043744303020015894674) (lf 1130512368456482842) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974931) (lf 6051252709085342334988) (lf 974931) (lf 974931))) (node (node (lf 121506840682637) (lf 954848888547246108) (lf 121506840682637) (lf 121506840682637)) (node (lf 1531963) (lf 128650914381888) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 1130504672948715562) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1040497) (lf 7969714097152671875092) (lf 1040497) (lf 1040497)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 8191246169420499304480) (lf 13221666949)) (node (lf 126455515504802) (lf 837768491032854580) (lf 126455515504802) (lf 126455515504802)) (node (lf 1026937276964839618) (lf 1035945570495938646) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 57731273252903) (lf 1130531064717836382) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10805715085) (lf 3457387) (lf 8781559997477323096102) (lf 10805715085)) (node (lf 103915460010125) (lf 100064014434358) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832738445) (lf 1130491476795719692) (lf 14832738445) (lf 14832738445)) (node (lf 16175177963) (lf 8781442887394336833544) (lf 16175177963) (lf 16175177963))) (node (node (lf 12416360585) (lf 1053962168901124186) (lf 8560172060188781084734) (lf 12416360585)) (node (lf 101716973740181) (lf 1035930177333149754) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834291348) (lf 1130514567882424352) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056403) (lf 7231871351402665394188) (lf 2056403) (lf 2056403))) (node (node (lf 1319071) (lf 8634058096983858167836) (lf 1319071) (lf 1319071)) (node (lf 9224227824150619963546) (lf 981902372551442504) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690034775) (lf 1103490772168654896) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 8560081965106489327636) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1269899) (lf 3408201) (lf 7969786163542802956324) (lf 1269899)) (node (lf 7046832165) (lf 963869282075738164) (lf 7046832165) (lf 7046832165)) (node (lf 126457663250626) (lf 1080987063925211232) (lf 126457663250626) (lf 126457663250626)) (node (lf 127008828350631) (lf 5903624711100845686792) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1466515) (lf 3473785) (lf 7453376411968333201450) (lf 1466515)) (node (lf 4228243495) (lf 1053942376416755766) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 1103500665357533196) (lf 14966972619) (lf 14966972619)) (node (lf 62129856897071) (lf 7969885227341442498568) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 85232590957989897410068490) (lf 8633850931400998748188) (lf 8560289157077627813956) (lf 85232590957989897410068490)) (node (lf 93696104730989123407855654) (lf 954875276826345536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348821) (lf 1103489671851704356) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800631) (lf 7231952416195958210572) (lf 8523800631) (lf 8523800631))) (node (node (lf 10625756967207516225552) (lf 810742499382820908) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 96114251527134608856825886) (lf 1053967664244621384) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1008928926708973726) (lf 1103503966845255736) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178773) (lf 6789149501329412243482) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 6493992592248802672672) (lf 1204357)) (node (lf 15235113123) (lf 94566456229932) (lf 15235113123) (lf 15235113123)) (node (lf 4765294659) (lf 1026932873280389196) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 1103503967650562116) (lf 15369789635) (lf 15369789635))) (node (node (lf 7527046286980775231620) (lf 3359063) (lf 7010528451209908797478) (lf 7527046286980775231620)) (node (lf 129204361715875) (lf 1053941276905127988) (lf 129204361715875) (lf 129204361715875)) (node (lf 58829979639883) (lf 1130491476527284232) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500738633) (lf 8560009900915381501960) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14295670933) (lf 98965375615028) (lf 8781541988576371720240) (lf 14295670933)) (node (lf 91882494649641645491191824) (lf 981886979388538938) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107603027) (lf 1130525562193559572) (lf 6107603027) (lf 6107603027)) (node (lf 1080995317645164718) (lf 7969660049559096819724) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1279039888305635340) (lf 837755300651417628) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35737953558581) (lf 117656200593472) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558297154224275530) (lf 1103490771497566246) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2007229) (lf 6125012668180596998164) (lf 2007229) (lf 2007229)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 7231952427191074488352) (lf 2483134469)) (node (lf 1026919682631049378) (lf 1035922480349102124) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55531042054213) (lf 1026937271326900308) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 1103503968053215306) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433759) (lf 3391845) (lf 8781478932684030279718) (lf 1433759)) (node (lf 97318390292645) (lf 954863182198341686) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 1103500665089097736) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630361895557480490) (lf 8781397851398063046664) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1220745) (lf 8053587975) (lf 7969885253729721565240) (lf 1220745)) (node (lf 12550856883) (lf 963872582892437562) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522515988) (lf 1130531060154433562) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 679987) (lf 7231844329804901122060) (lf 679987) (lf 679987))) (node (node (lf 8117414157133615939732) (lf 85769960620060) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1414164371814629402) (lf 8456699968) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305051) (lf 1130512369530224682) (lf 15101305051) (lf 15101305051)) (node (lf 991329) (lf 7969732111551181389844) (lf 991329) (lf 991329)))) (node (node (node (lf 581639) (lf 3350935) (lf 6789149506826970382372) (lf 581639)) (node (lf 3288653861) (lf 918833285130879028) (lf 3288653861) (lf 3288653861)) (node (lf 8412670172895966150788) (lf 1026940569861783642) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214755541699262988326) (lf 5460866824533992112136) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 11879456905) (lf 3260783) (lf 7010555475006696325162) (lf 11879456905)) (node (lf 8707655931444491223180) (lf 8265096208204882935862) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 1103475376589717516) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 7453313342881852227592) (lf 16175177957) (lf 16175177957))) (node (node (lf 14563942537) (lf 125353654681700) (lf 8560181067388035842110) (lf 14563942537)) (node (lf 103916265447573) (lf 1080966173606936634) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748167) (lf 1130531060557086752) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 8560036924712169029644) (lf 1728691) (lf 1728691))) (node (node (lf 12819095707) (lf 1026906485001322524) (lf 12819095707) (lf 12819095707)) (node (lf 12685107373) (lf 117655797940296) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451359) (lf 1130522265537675312) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326217) (lf 8560117993903508357140) (lf 3326217) (lf 3326217)))) (node (node (node (lf 42334217805837) (lf 3244363) (lf 7305739405685070168100) (lf 42334217805837)) (node (lf 3825606665) (lf 7822338320538517733428) (lf 3825606665) (lf 3825606665)) (node (lf 48933166964805) (lf 1035953266674679908) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805189808295) (lf 7231790284410349322248) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1220629) (lf 3219847) (lf 7305739412282139934768) (lf 1220629)) (node (lf 11879702695) (lf 100064014827574) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 1130531059214909452) (lf 16040845519) (lf 16040845519)) (node (lf 69826438324303) (lf 7969903241739952013320) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 102814874558611) (lf 7822230220953321111580) (lf 8560262136579375169606) (lf 102814874558611)) (node (lf 105015777091763) (lf 1035940071326974016) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769431) (lf 1130514568150859812) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 8560117989505461846028) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805813393) (lf 819749698234925100) (lf 10805813393) (lf 10805813393)) (node (lf 105015911309471) (lf 1053968763756265544) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843297) (lf 1130534360702631992) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 7969786158045244817434) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1335435) (lf 3195179) (lf 6494001599448057430048) (lf 1335435)) (node (lf 3557138469) (lf 8265060173910305767468) (lf 3557138469) (lf 3557138469)) (node (lf 13624713411) (lf 1053954471447314508) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 1103512763743715396) (lf 15504007331) (lf 15504007331))) (node (node (lf 385031) (lf 3342681) (lf 7305703377987562766374) (lf 385031)) (node (lf 8633859947400709554314) (lf 837769590544482358) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291233317385855918090) (lf 1130494775062216712) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584161865) (lf 7305649318299359805448) (lf 7584161865) (lf 7584161865))) (node (node (lf 117110136283269) (lf 102258876825607) (lf 8781623053369664536624) (lf 117110136283269)) (node (lf 131953275027628) (lf 1080966172667084858) (lf 131953275027628) (lf 131953275027628)) (node (lf 14698586323) (lf 1130491477735243802) (lf 14698586323) (lf 14698586323)) (node (lf 16175194345) (lf 6051225687487578062860) (lf 16175194345) (lf 16175194345))) (node (node (lf 88521223397517) (lf 954848888547180572) (lf 88521223397517) (lf 88521223397517)) (node (lf 66524816023607) (lf 123153356161088) (lf 66524816023607) (lf 66524816023607)) (node (lf 122610379350219) (lf 1130522264866586662) (lf 122610379350219) (lf 122610379350219)) (node (lf 1126034063100707004) (lf 7305604288900155785236) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 9463472261) (lf 3522869) (lf 7305766425083811184672) (lf 9463472261)) (node (lf 1026919682631049348) (lf 94566456688684) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 97926681079912863791333380) (lf 1053958869493825620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041039229124) (lf 1103512764146368586) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1187857) (lf 3539301) (lf 7305793449980110340134) (lf 1187857)) (node (lf 103915460059301) (lf 1035927976698970166) (lf 103915460059301) (lf 103915460059301)) (node (lf 182524098150412) (lf 1103509461182251016) (lf 182524098150412) (lf 182524098150412)) (node (lf 131407411962027) (lf 7969759126551875895304) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1515681) (lf 9329164352) (lf 7969903268128231079992) (lf 1515681)) (node (lf 12550824083) (lf 8855419042361449857082) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 1130494776672829472) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007267) (lf 6789140486433576091660) (lf 2007267) (lf 2007267))) (node (node (lf 1302559) (lf 918820094346887196) (lf 1302559) (lf 1302559)) (node (lf 105016045559963) (lf 112158642372680) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305045) (lf 1103509463463952426) (lf 15101305045) (lf 15101305045)) (node (lf 794689) (lf 7231871355800711905300) (lf 794689) (lf 794689)))) (node (node (node (lf 9740205138888510980100) (lf 3227973) (lf 8781397866791225835556) (lf 9740205138888510980100)) (node (lf 3825606695) (lf 1008905279020466228) (lf 3825606695) (lf 3825606695)) (node (lf 56630687899719) (lf 1035947769519194202) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726957799) (lf 6493884492663606050824) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1450129) (lf 3359091) (lf 7010591503803715354666) (lf 1450129)) (node (lf 1433647) (lf 963870384271835190) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 1103486371706159116) (lf 6375989319) (lf 6375989319)) (node (lf 15906676909) (lf 7231979435594699227144) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269787) (lf 128652189565034) (lf 8560262132181328658494) (lf 1269787)) (node (lf 9002857885867424759956) (lf 117653516124224) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384967) (lf 1103475378200330276) (lf 14564384967) (lf 14564384967)) (node (lf 2007221) (lf 7453250294686092181516) (lf 2007221) (lf 2007221))) (node (node (lf 14966841503) (lf 1035913684658733084) (lf 14966841503) (lf 14966841503)) (node (lf 12684992669) (lf 1053962166686400584) (lf 12684992669) (lf 12684992669)) (node (lf 105785658223678075989245982) (lf 1130534360165761072) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260685) (lf 8560262109091584475156) (lf 3260685) (lf 3260685)))) (node (node (node (lf 81000834017453136398098442) (lf 3375437) (lf 7231979450987862016036) (lf 81000834017453136398098442)) (node (lf 10920940896786848186376) (lf 8265096207105371308084) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 48933166964745) (lf 125352782266468) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076843046387410583718) (lf 5903651732698609958920) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10182981059645553156100) (lf 3473791) (lf 8781478938181588418608) (lf 10182981059645553156100)) (node (lf 12819226795) (lf 963872580610555962) (lf 12819226795) (lf 12819226795)) (node (lf 16175079629) (lf 1103469879568367636) (lf 16175079629) (lf 16175079629)) (node (lf 110621361574202983892762670) (lf 8781695088973470040072) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 120409073868947) (lf 6863008536317934354460) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819308727) (lf 963886874261880896) (lf 12819308727) (lf 12819308727)) (node (lf 66526426865737) (lf 1103509463061299236) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121032793) (lf 7453340366678639755276) (lf 8121032793) (lf 8121032793))) (node (node (lf 1008894837821505680) (lf 8043618180232095678508) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 105015844126878) (lf 1080992560946430024) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101321433) (lf 1130514569895690302) (lf 15101321433) (lf 15101321433)) (node (lf 3326235) (lf 7305739400187512029210) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 548869) (lf 3522845) (lf 7453340374375221149722) (lf 548869)) (node (lf 11476967587) (lf 954857684640202796) (lf 11476967587) (lf 11476967587)) (node (lf 35738356162593) (lf 8456699976) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714764448) (lf 1130531062570352702) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 95118293049477) (lf 3539277) (lf 7453376408669798318116) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 963869284357554228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745161) (lf 128651317149802) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273498697) (lf 6051252706886319079432) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 117108525670547) (lf 85771235622940) (lf 7305793455477668479024) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 1053944574500143162) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123159128408208) (lf 1130504671472320532) (lf 123159128408208) (lf 123159128408208)) (node (lf 132507192058031) (lf 6272559594774731063308) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8043618172539877081226) (lf 837755296893321244) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12282388647) (lf 116556286296128) (lf 12282388647) (lf 12282388647)) (node (lf 123709622509781) (lf 1103478676869480486) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056411) (lf 8191237151226128269324) (lf 2056411) (lf 2056411)))) (node (node (node (lf 873787397950750852) (lf 3391789) (lf 8560036935707285307424) (lf 873787397950750852)) (node (lf 125905692565667) (lf 954857687056285740) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235342531) (lf 963886876543598676) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 1103503967784779846) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1187979) (lf 3490139) (lf 7010591501604692099110) (lf 1187979)) (node (lf 26941055131685) (lf 8412553067204515938358) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 1130504670667014152) (lf 129207314768067) (lf 129207314768067)) (node (lf 15638249700) (lf 6494001586253917896712) (lf 15638249700) (lf 15638249700))) (node (node (lf 1499295) (lf 102263910547514) (lf 8191210153817619808312) (lf 1499295)) (node (lf 3691421747) (lf 8633995063081749282874) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1130500273828397082) (lf 14430134419) (lf 14430134419)) (node (lf 16175145137) (lf 7231817308207136849932) (lf 16175145137) (lf 16175145137))) (node (node (lf 121506572230797) (lf 1053928081825726492) (lf 121506572230797) (lf 121506572230797)) (node (lf 8120705081) (lf 126451891093568) (lf 8120705081) (lf 8120705081)) (node (lf 122610245001371) (lf 1130534359494672422) (lf 122610245001371) (lf 122610245001371)) (node (lf 69826438225983) (lf 7010483405318030360596) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 8560172043696106668064) (lf 11074117765)) (node (lf 127005875298467) (lf 8855256909476329340980) (lf 127005875298467) (lf 127005875298467)) (node (lf 117111747289221) (lf 1008923972329013334) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 1103512765085892696) (lf 1892455) (lf 1892455))) (node (node (lf 3288473609) (lf 3359083) (lf 8781541983078813581350) (lf 3288473609)) (node (lf 130304007577765) (lf 954863182198407222) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832738501) (lf 1103466580496564236) (lf 14832738501) (lf 14832738501)) (node (lf 9224444023324234301610) (lf 7453277314084833198088) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10805747849) (lf 1008926172627337306) (lf 8781695115361749106744) (lf 10805747849)) (node (lf 1387137825643986964) (lf 1026922978078392378) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002018649834406036) (lf 1103489671583268896) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023635) (lf 6494001588452941152268) (lf 2023635) (lf 2023635))) (node (node (lf 6375596059) (lf 954848891365916700) (lf 6375596059) (lf 6375596059)) (node (lf 102816351084699) (lf 1080980466318344264) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832738461) (lf 1130507971886301232) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 7231916391796985692180) (lf 3318163) (lf 3318163)))) (node (node (node (lf 352267) (lf 3260743) (lf 6789194542823244169252) (lf 352267)) (node (lf 7046750217) (lf 98964100087860) (lf 7046750217) (lf 7046750217)) (node (lf 127008023044291) (lf 1080983765792981082) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 7969624018563054534664) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013707411) (lf 3375481) (lf 7969849217236121141290) (lf 12013707411)) (node (lf 3154468903) (lf 1026920779055136822) (lf 3154468903) (lf 3154468903)) (node (lf 1827023) (lf 1130512367516958732) (lf 1827023) (lf 1827023)) (node (lf 69826572574827) (lf 7969876220142187741192) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 85231410240267290920763402) (lf 774704902110019612) (lf 8560181070686570725444) (lf 85231410240267290920763402)) (node (lf 34638441930791) (lf 131948912115776) (lf 34638441930791) (lf 34638441930791)) (node (lf 16577650887) (lf 1130504672546062372) (lf 16577650887) (lf 16577650887)) (node (lf 8121147447) (lf 7969786150348663422988) (lf 8121147447) (lf 8121147447))) (node (node (lf 10625612834976808796176) (lf 810742495222071340) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 69823350956087) (lf 123153356161096) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025162911) (lf 1103492971728814136) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260687) (lf 7231844337501482516506) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548899) (lf 3277089) (lf 8560172040397571784730) (lf 548899)) (node (lf 12013854883) (lf 1053936877918748716) (lf 12013854883) (lf 12013854883)) (node (lf 4362543137) (lf 981896877006602316) (lf 4362543137) (lf 4362543137)) (node (lf 7181492323) (lf 1103492972534120516) (lf 7181492323) (lf 7181492323))) (node (node (lf 7526974222789667537028) (lf 3473749) (lf 8781695104366632828964) (lf 7526974222789667537028)) (node (lf 129204361732267) (lf 1026919679140855860) (lf 129204361732267) (lf 129204361732267)) (node (lf 58829174317131) (lf 1103463281693196296) (lf 58829174317131) (lf 58829174317131)) (node (lf 8121032807) (lf 7010483398720960593928) (lf 8121032807) (lf 8121032807))) (node (node (lf 14295474325) (lf 94567329103916) (lf 7969885249331675054128) (lf 14295474325)) (node (lf 7583703085) (lf 918836583665827898) (lf 7583703085) (lf 7583703085)) (node (lf 131956429389968) (lf 1130512368053829652) (lf 131956429389968) (lf 131956429389968)) (node (lf 1080995317913796782) (lf 7231790286609372577804) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 15944730714125) (lf 8043618171436002656284) (lf 15944730714125) (lf 15944730714125)) (node (lf 16577388711) (lf 1026938369496236096) (lf 16577388711) (lf 16577388711)) (node (lf 123159866687700) (lf 1130507971215212582) (lf 123159866687700) (lf 123159866687700)) (node (lf 2056381) (lf 7969885229540465754124) (lf 2056381) (lf 2056381)))) (node (node (node (lf 2483101701) (lf 3522861) (lf 7969786161343779700768) (lf 2483101701)) (node (lf 125905692565637) (lf 1008900882584829996) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 8855446078252865290324) (lf 1613893) (lf 1613893)) (node (lf 1603338648727093284) (lf 1103512763877933126) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1302667) (lf 3342687) (lf 7969822193439333613606) (lf 1302667)) (node (lf 1351106279510458404) (lf 837769594705231926) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634058123378647646346) (lf 1103490769484300296) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61030076604459) (lf 7453232278088559411208) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14429905055) (lf 123154631229504) (lf 8560172056890246201400) (lf 14429905055)) (node (lf 12550840499) (lf 8855392020763685584954) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 1130514567479771162) (lf 1744981) (lf 1744981)) (node (lf 974899) (lf 6125039685380314759180) (lf 974899) (lf 974899))) (node (node (lf 103914386137229) (lf 963856087936204828) (lf 103914386137229) (lf 103914386137229)) (node (lf 34638576050203) (lf 128651317035072) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029609626) (lf 1130507971483648042) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1040481) (lf 6272631656766815633428) (lf 1040481) (lf 1040481)))) (node (node (node (lf 13221798021) (lf 3162431) (lf 8781541979780278698016) (lf 13221798021)) (node (lf 126456052375714) (lf 837768494790950964) (lf 126456052375714) (lf 126456052375714)) (node (lf 954875284410613892) (lf 1053959968602800214) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808136231) (lf 1130534363252768862) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879456909) (lf 3506539) (lf 8560262118987189125158) (lf 11879456909)) (node (lf 130303739076749) (lf 8265060179407863906358) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480269) (lf 1103472078054785036) (lf 15906480269) (lf 15906480269)) (node (lf 15906726117) (lf 7010591485112017682440) (lf 15906726117) (lf 15906726117))) (node (node (lf 14563844233) (lf 119856096542810) (lf 7453376422963449479230) (lf 14563844233)) (node (lf 103915996995749) (lf 1053944575440011322) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761367) (lf 1103500666699710496) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 7305658327697637818380) (lf 2056371) (lf 2056371))) (node (node (lf 12819112095) (lf 981870488727535644) (lf 12819112095) (lf 12819112095)) (node (lf 9224218816401005428890) (lf 1008923970718318664) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701915) (lf 1130512369932877872) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211529) (lf 7231952420594004721684) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1400971) (lf 3457353) (lf 8560081973902582349860) (lf 1400971)) (node (lf 3825508361) (lf 1008905279020531764) (lf 3825508361) (lf 3825508361)) (node (lf 126458200121538) (lf 1080987064327864416) (lf 126458200121538) (lf 126458200121538)) (node (lf 135805726941383) (lf 6124985639985762959368) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1728659) (lf 3506553) (lf 8781541985277836836906) (lf 1728659)) (node (lf 7449468967) (lf 1053942376819408950) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 1103503963892465676) (lf 16040714443) (lf 16040714443)) (node (lf 69826572574799) (lf 8191246156226359771144) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 87421711769747) (lf 774704905868115996) (lf 8191264204709729747014) (lf 87421711769747)) (node (lf 11437512784544570728498) (lf 963882476215304256) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 48934106603593) (lf 1103490771363348516) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986798679) (lf 7305739392490930634764) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805829789) (lf 6863008545114027376684) (lf 10805829789) (lf 10805829789)) (node (lf 96114251527134608588390430) (lf 1080989262411497544) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1008928926708908190) (lf 1130525564609478712) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195157) (lf 7969741122048971030554) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 7305649331493499338784) (lf 1335429)) (node (lf 8338730055520019054755) (lf 954857684640268332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 1026932873683042380) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 1130525565414785092) (lf 15369789603) (lf 15369789603))) (node (node (lf 253969) (lf 3178841) (lf 8560054953404329705510) (lf 253969)) (node (lf 129205167055019) (lf 1053941277307781172) (lf 129205167055019) (lf 129205167055019)) (node (lf 58829979607107) (lf 1103472077786349576) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121032805) (lf 6125057697579801018376) (lf 8121032805) (lf 8121032805))) (node (node (lf 99516339626117) (lf 100064886784054) (lf 7969903263730184568880) (lf 99516339626117)) (node (lf 132503030849709) (lf 1008908577555415098) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933395) (lf 1103509461987557396) (lf 5704933395) (lf 5704933395)) (node (lf 1076488969238724782) (lf 8191020978444014092300) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1279038238836817932) (lf 837755301054070812) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 3825655861) (lf 119854821228608) (lf 3825655861) (lf 3825655861)) (node (lf 1558297154224275482) (lf 1130512369261789222) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1941725) (lf 6789095454835348815892) (lf 1941725) (lf 1941725)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 7305739403486046912544) (lf 4630618117)) (node (lf 1026915284114751620) (lf 1053936878858616876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55531042086981) (lf 1026937271729553492) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132933) (lf 1130525565817438282) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1695903) (lf 3424613) (lf 7969849215037097885734) (lf 1695903)) (node (lf 103915728511147) (lf 963870381587300406) (lf 103915728511147) (lf 103915728511147)) (node (lf 182524098199620) (lf 1130522262853320712) (lf 182524098199620) (lf 182524098199620)) (node (lf 131407546245323) (lf 6494019600652427411464) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1515669) (lf 8053587979) (lf 8191246182614638837816) (lf 1515669)) (node (lf 12282388643) (lf 963872583295090746) (lf 12282388643) (lf 12282388643)) (node (lf 1531270608053633044) (lf 1130534358689366042) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1666396739890462770) (lf 7305631306099873546252) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 8117414157133615939724) (lf 85770363273244) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1414164371814563866) (lf 1008918473160097864) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853205) (lf 1130514568553513002) (lf 14832853205) (lf 14832853205)) (node (lf 991297) (lf 8560027921910960783380) (lf 991297) (lf 991297)))) (node (node (node (lf 1122313) (lf 3547567) (lf 7305658340891777351716) (lf 1122313)) (node (lf 3825524773) (lf 954862082686713908) (lf 3825524773) (lf 3825524773)) (node (lf 1026937276964839556) (lf 8634112174264247173210) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407277777123) (lf 5682227753418909384712) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1187977) (lf 3285391) (lf 7305703380186586021930) (lf 1187977)) (node (lf 8707709976289488486540) (lf 954863184614424630) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214727) (lf 1130496974353940492) (lf 5302214727) (lf 5302214727)) (node (lf 16175177933) (lf 7969822176946659196936) (lf 16175177933) (lf 16175177933))) (node (node (lf 14564139169) (lf 126453166309478) (lf 8781541996272953114686) (lf 14564139169)) (node (lf 101716973625493) (lf 102263038083130) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 1130534359092019232) (lf 122610110881991) (lf 122610110881991)) (node (lf 9224480056518695862450) (lf 7010528436916257636364) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14966579355) (lf 1026906485403975708) (lf 14966579355) (lf 14966579355)) (node (lf 12685107357) (lf 117656200593480) (lf 12685107357) (lf 12685107357)) (node (lf 105784551419033653416149022) (lf 1130525564072607792) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178765) (lf 7305766418486741418004) (lf 3178765) (lf 3178765)))) (node (node (node (lf 80999653353768227677749252) (lf 3260747) (lf 7969822192339821985828) (lf 80999653353768227677749252)) (node (lf 7046897713) (lf 918833288083767348) (lf 7046897713) (lf 7046897713)) (node (lf 57729259987013) (lf 1035953267077333092) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394310) (lf 7305577260705321746440) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 46732801187861) (lf 3416479) (lf 7453313364872084783152) (lf 46732801187861)) (node (lf 12819243183) (lf 102259413745722) (lf 12819243183) (lf 12819243183)) (node (lf 15101190349) (lf 1103512759985618956) (lf 15101190349) (lf 15101190349)) (node (lf 110620845065368920025317422) (lf 8560199052099731406856) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 120407060603027) (lf 8412526031313100505116) (lf 8781650087062056714310) (lf 120407060603027)) (node (lf 101717107957927) (lf 1053954470104891456) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882121) (lf 1103500666968145956) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781943) (lf 8781478918390379118604) (lf 16577781943) (lf 16577781943))) (node (node (lf 15100813469) (lf 819749698637578284) (lf 15100813469) (lf 15100813469)) (node (lf 860289795624386718) (lf 1080990361923141704) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690018337) (lf 1103489673596534846) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244315) (lf 8560081968405024210970) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1597579) (lf 3244331) (lf 6789149504627947126816) (lf 1597579)) (node (lf 6778363941) (lf 918828890037256236) (lf 6778363941) (lf 6778363941)) (node (lf 14161584323) (lf 112158642733132) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 1130534361507938372) (lf 15772442819) (lf 15772442819))) (node (node (lf 385055) (lf 3359067) (lf 7453277330577507614758) (lf 385055)) (node (lf 8633913991695816810634) (lf 837769591081353270) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291233317385788735498) (lf 1130496974085505032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121032777) (lf 7969732104954111623176) (lf 8121032777) (lf 8121032777))) (node (node (lf 7822230220957683957892) (lf 102263910039610) (lf 8781695110963702595632) (lf 7822230220957683957892)) (node (lf 1080961229026328720) (lf 102262635036730) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916739) (lf 1103472078994309146) (lf 14295916739) (lf 14295916739)) (node (lf 132507192074417) (lf 6125012663782550487052) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 103914654638235) (lf 963856087936139292) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639543) (lf 123153758814272) (lf 8120639543) (lf 8120639543)) (node (lf 122610379350171) (lf 1130525563401519142) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523800639) (lf 7969687075554907602964) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 7969849211738563002400) (lf 10000343173)) (node (lf 6912663591) (lf 819754092523339828) (lf 6912663591) (lf 6912663591)) (node (lf 117111747289283) (lf 1080980467258097748) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074085041039229092) (lf 1130534361910591562) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1140957193) (lf 3359079) (lf 8560172046994641551398) (lf 1140957193)) (node (lf 95119232770189) (lf 1053942375476887606) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980293) (lf 1130531058946473992) (lf 13758980293) (lf 13758980293)) (node (lf 131407411765419) (lf 8560054936911655288840) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1777825) (lf 116553870278663) (lf 8560199078488010473528) (lf 1777825)) (node (lf 6863008549520194945170) (lf 981886981401952314) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510599237781) (lf 1130496975696117792) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007251) (lf 7010501415318493364236) (lf 2007251) (lf 2007251))) (node (node (lf 2214846491) (lf 7896161312436369653788) (lf 2214846491) (lf 2214846491)) (node (lf 103916399648923) (lf 963886874261880904) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305037) (lf 1130531061228175402) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 7305658332095684329492) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9664798852) (lf 3342661) (lf 7010528450110397169700) (lf 9664798852)) (node (lf 3288653833) (lf 1026919677798383668) (lf 3288653833) (lf 3288653833)) (node (lf 98530627489893313900199942) (lf 8855491117547673960538) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 6789032397843495747592) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1204243) (lf 3391859) (lf 7305739408983605051434) (lf 1204243)) (node (lf 3288719403) (lf 981884782378696758) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 1130507969470382092) (lf 7449731143) (lf 7449731143)) (node (lf 15906480301) (lf 7305766411889671651336) (lf 15906480301) (lf 15906480301))) (node (node (lf 50029859676187) (lf 8456699915) (lf 8781650082664010203198) (lf 50029859676187)) (node (lf 9002839869819446395028) (lf 119852807815232) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038163) (lf 1130496975964553252) (lf 14967038163) (lf 14967038163)) (node (lf 2023543) (lf 7969759128750899150860) (lf 2023543) (lf 2023543))) (node (node (lf 1318945) (lf 1053928082765594652) (lf 1318945) (lf 1318945)) (node (lf 851282596235411612) (lf 119854821228616) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 123710025195735) (lf 1103486374658949176) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293453) (lf 6051252716781923729434) (lf 3293453) (lf 3293453)))) (node (node (node (lf 86321394720901) (lf 3391821) (lf 7969849213937586257956) (lf 86321394720901)) (node (lf 1400875) (lf 8412670159695316156468) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 1053968764695822438) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 6789095448238279049224) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10537312403) (lf 85771235328007) (lf 7231979457584931782704) (lf 10537312403)) (node (lf 16040452267) (lf 981886979388473402) (lf 16040452267) (lf 16040452267)) (node (lf 15101173905) (lf 1130491477332590612) (lf 15101173905) (lf 15101173905)) (node (lf 132507192090855) (lf 5682263784414951669772) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 6862900449933387776138) (lf 819740898383806492) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416639143) (lf 1008922871206674496) (lf 12416639143) (lf 12416639143)) (node (lf 66526963769417) (lf 1130531060825522212) (lf 66526963769417) (lf 66526963769417)) (node (lf 8120901689) (lf 7969849200743446724620) (lf 8120901689) (lf 8120901689))) (node (node (lf 1335331) (lf 8633913990591875072044) (lf 1335331) (lf 1335331)) (node (lf 105015575691422) (lf 128650914381896) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321377) (lf 1103500668712976446) (lf 15101321377) (lf 15101321377)) (node (lf 3375389) (lf 7969822186842263846938) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155655) (lf 3178785) (lf 7969849208440028119066) (lf 155655)) (node (lf 12013838499) (lf 963864884029161516) (lf 12013838499) (lf 12013838499)) (node (lf 4362592305) (lf 954875279242330188) (lf 4362592305) (lf 4362592305)) (node (lf 1859683) (lf 1130534361105285182) (lf 1859683) (lf 1859683))) (node (node (lf 112710479093893) (lf 3375445) (lf 8191246171619522560036) (lf 112710479093893)) (node (lf 90068884532267570048622602) (lf 963869284760207412) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12101532535098123534404) (lf 131949852033136) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7047274597) (lf 6125039683181291503624) (lf 7047274597) (lf 7047274597))) (node (node (lf 117110136283283) (lf 85771236081692) (lf 7969876242132420296752) (lf 117110136283283)) (node (lf 1450033) (lf 1080966172667019322) (lf 1450033) (lf 1450033)) (node (lf 131955221430416) (lf 1130507970007253012) (lf 131955221430416) (lf 131955221430416)) (node (lf 131407411994831) (lf 6493920523659648335884) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1286173) (lf 837755297430192156) (lf 1286173) (lf 1286173)) (node (lf 12819292327) (lf 116556688949312) (lf 12819292327) (lf 12819292327)) (node (lf 14564384981) (lf 1130500274633703462) (lf 14564384981) (lf 14564384981)) (node (lf 2056379) (lf 8560172032700990390284) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1089541) (lf 3440941) (lf 7305676353091263610912) (lf 1089541)) (node (lf 125906229436579) (lf 954857687458938924) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 963886876946251860) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727339076) (lf 1130525565549002822) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1302673) (lf 3211615) (lf 7231952430489609371686) (lf 1302673)) (node (lf 26941055131661) (lf 8486340043499488362550) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 1130507969201946632) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16108036326) (lf 6789149491433807593480) (lf 16108036326) (lf 16108036326))) (node (node (lf 1761439) (lf 112159514787904) (lf 8560145035292481929272) (lf 1761439)) (node (lf 3959857203) (lf 918836586618650682) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 1130507970409906202) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919587504) (lf 7305604284502109274124) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 88521223348365) (lf 85769960554524) (lf 88521223348365) (lf 88521223348365)) (node (lf 12416639157) (lf 126452293746752) (lf 12416639157) (lf 12416639157)) (node (lf 120410684874907) (lf 1130500274902138922) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093884494345342271550) (lf 7231844334202947633172) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13221601413) (lf 3440955) (lf 7453376406470775062560) (lf 13221601413)) (node (lf 127005875364007) (lf 819754096281436212) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840311429) (lf 1026938370838528086) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616135) (lf 1130534362850115672) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288604689) (lf 3391851) (lf 7969903258232626429990) (lf 3288604689)) (node (lf 103915728511117) (lf 1008906378532159542) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906480325) (lf 1130488178260787212) (lf 15906480325) (lf 15906480325)) (node (lf 9224435015574619766954) (lf 7969786148149640167432) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 12416458901) (lf 1035947770391609434) (lf 7305793463174249873470) (lf 12416458901)) (node (lf 1387139475112755220) (lf 8634112156672061128762) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9002984002601856041108) (lf 1130511269347491872) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023603) (lf 6789149493632830849036) (lf 2023603) (lf 2023603))) (node (node (lf 6375858207) (lf 963856090218020892) (lf 6375858207) (lf 6375858207)) (node (lf 9224227824150620029098) (lf 116556286296136) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8265136760400524181660) (lf 1103489672657010736) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3514795) (lf 7305703368091958116372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 614411) (lf 3293511) (lf 7010555471708161441828) (lf 614411)) (node (lf 3825606693) (lf 98964502741044) (lf 3825606693) (lf 3825606693)) (node (lf 127008023109831) (lf 119855224127578) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143526599) (lf 8559919828922833928200) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161191059) (lf 3408249) (lf 8560145027595900534826) (lf 14161191059)) (node (lf 4228243499) (lf 1035927977907241014) (lf 4228243499) (lf 4228243499)) (node (lf 1958095) (lf 1103492968776024076) (lf 1958095) (lf 1958095)) (node (lf 62129856929871) (lf 8560172030501967134728) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 85232590831888008332066826) (lf 774704902646890524) (lf 8781541999571487998020) (lf 85232590831888008332066826)) (node (lf 34638307680295) (lf 8053653568) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061571270) (lf 1103486373316771876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 8560081960708442816524) (lf 8523800679) (lf 8523800679))) (node (node (lf 10625756950164884652048) (lf 7822230229749414133804) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823216705591) (lf 123153758814280) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926708973774) (lf 1130514569493037112) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293455) (lf 7305631313796454940698) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 7453376403172240179226) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 1080958476085624876) (lf 15235080355) (lf 15235080355)) (node (lf 4362477601) (lf 8412724216084984234060) (lf 4362477601) (lf 4362477601)) (node (lf 15504023779) (lf 1103500669115629636) (lf 15504023779) (lf 15504023779))) (node (node (lf 7527046280383705464964) (lf 3490133) (lf 6494019617145101828134) (lf 7527046280383705464964)) (node (lf 129204227498147) (lf 1026919679543509044) (lf 129204227498147) (lf 129204227498147)) (node (lf 50032947060803) (lf 1130488177992351752) (lf 50032947060803) (lf 50032947060803)) (node (lf 7047274569) (lf 7305631303900850290696) (lf 7047274569) (lf 7047274569))) (node (node (lf 12147925125) (lf 819754097556504628) (lf 8191246178216592326704) (lf 12147925125)) (node (lf 62126769446957) (lf 954865381221662778) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 1103492969312894996) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 7305577262904345001996) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143888187405) (lf 8633913981795782049820) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361651925158) (lf 1035945568885194816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 1103489671985922086) (lf 1794139) (lf 1794139)) (node (lf 2007277) (lf 8560181039900245147660) (lf 2007277) (lf 2007277)))) (node (node (node (lf 4630585349) (lf 3309873) (lf 8560081971703559094304) (lf 4630585349)) (node (lf 125906229436549) (lf 1026915281094344748) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412161093) (lf 1008922872817385556) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474425541) (lf 1130534361642156102) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1433739) (lf 3514795) (lf 8191183122324250886182) (lf 1433739)) (node (lf 1351104630041640972) (lf 100060390490166) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634058124478159274122) (lf 1130512367248523272) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1630363545429098570) (lf 7969741112153366380552) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 117659959279762) (lf 125353654517824) (lf 8781532985775163473976) (lf 117659959279762)) (node (lf 12148170915) (lf 954865383637680186) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 1130522264061280282) (lf 48933972254741) (lf 48933972254741)) (node (lf 811091) (lf 6789122472035066576908) (lf 811091) (lf 811091))) (node (node (lf 6936696433977169445004) (lf 981870486714122268) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 32439015923739) (lf 131949449314368) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224362949183415074970) (lf 1103489672254357546) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1040449) (lf 6493992585651732906004) (lf 1040449) (lf 1040449)))) (node (node (node (lf 73735) (lf 3277119) (lf 7969903254934091546656) (lf 73735)) (node (lf 126456052433063) (lf 837768495193604148) (lf 126456052433063) (lf 126456052433063)) (node (lf 1026932878448541828) (lf 117656200872022) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798918) (lf 1103512766159634536) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187981) (lf 3539307) (lf 8781695105466144456742) (lf 1187981)) (node (lf 6936768500368374268044) (lf 918834387595395126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 1130493675819008012) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726093) (lf 7231952413996934955016) (lf 15906726093) (lf 15906726093))) (node (node (lf 14564139157) (lf 119856096591962) (lf 7969885257028256448574) (lf 14564139157)) (node (lf 99517816152213) (lf 1053944575842664506) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721031) (lf 1130525562998865952) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 7453232280287582666764) (lf 1859795) (lf 1859795))) (node (node (lf 14966595743) (lf 981870489130188828) (lf 14966595743) (lf 14966595743)) (node (lf 9224227823600260169882) (lf 1026938369496236104) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701911) (lf 1130514568956166192) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227913) (lf 7305739396888977145876) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1663115) (lf 3162443) (lf 8781442902787499622436) (lf 1663115)) (node (lf 7046897701) (lf 1026919677798449204) (lf 7046897701) (lf 7046897701)) (node (lf 126458200178887) (lf 123153759010912) (lf 126458200178887) (lf 126458200178887)) (node (lf 135805726941351) (lf 6493920521460625080328) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12013756563) (lf 3539321) (lf 7010591507102250238000) (lf 12013756563)) (node (lf 7449600047) (lf 1080963974181027894) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 1130525561656688652) (lf 14966972615) (lf 14966972615)) (node (lf 69826438324327) (lf 8560181037701221892104) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 102815008792731) (lf 774704906270769180) (lf 8560199086184591867974) (lf 102815008792731)) (node (lf 11437512781245968695334) (lf 981896874993221696) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 66526426882133) (lf 1130512369127571492) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798647) (lf 7453313345080875483148) (lf 7986798647) (lf 7986798647))) (node (node (lf 123705863954589) (lf 819749694476828716) (lf 123705863954589) (lf 123705863954589)) (node (lf 96114251522628260181950494) (lf 125352379449416) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1008928926440472734) (lf 1103509464403476536) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227925) (lf 7010528444612839030810) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597573) (lf 3408169) (lf 7969732118148251156512) (lf 1597573)) (node (lf 1351717) (lf 1008900880974020652) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 1035940072535146572) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 1103509465208782916) (lf 15772475619) (lf 15772475619))) (node (node (lf 385041) (lf 3227993) (lf 6789194543922755797030) (lf 385041)) (node (lf 129205167022243) (lf 1080962874669400116) (lf 129205167022243) (lf 129205167022243)) (node (lf 99739700883462732043010058) (lf 1130493675550572552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047258185) (lf 6493992579054663139336) (lf 7047258185) (lf 7047258185))) (node (node (lf 117108525670533) (lf 100064887242806) (lf 8191327243009885143088) (lf 117108525670533)) (node (lf 132503030833297) (lf 1035930175722291258) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 1130531059751780372) (lf 6107619411) (lf 6107619411)) (node (lf 1974385) (lf 8559955859918876213260) (lf 1974385) (lf 1974385))) (node (node (lf 1279039888305586188) (lf 85766739329052) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 66524279136309) (lf 119855223881792) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558297154224209946) (lf 1130514568285077542) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1941693) (lf 7010456383720266088468) (lf 1941693) (lf 1941693)))) (node (node (node (lf 4630683653) (lf 3473717) (lf 7969822190140798730272) (lf 4630683653)) (node (lf 1026919682161262724) (lf 1053936879261270060) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734412128261) (lf 1035944470581657684) (lf 46734412128261) (lf 46734412128261)) (node (lf 128108474179749) (lf 1103509465611436106) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1695919) (lf 3457381) (lf 8191210143922015158310) (lf 1695919)) (node (lf 97318390292621) (lf 981884780365217846) (lf 97318390292621) (lf 97318390292621)) (node (lf 182524098199564) (lf 1103503963624030216) (lf 182524098199564) (lf 182524098199564)) (node (lf 130307900137643) (lf 6789167505832317108232) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1777813) (lf 9329115200) (lf 8560181064089500958776) (lf 1777813)) (node (lf 12282388627) (lf 8486484160886587736122) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522401300) (lf 1103472079396962336) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023669) (lf 7969714092754625363980) (lf 2023669) (lf 2023669))) (node (node (lf 8117414155484147122316) (lf 8412634117704157593628) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1414162721943142426) (lf 1026932871938015304) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853197) (lf 1130522265135022122) (lf 14832853197) (lf 14832853197)) (node (lf 925793) (lf 6494001592850987663380) (lf 925793) (lf 925793)))) (node (node (node (lf 4899020805) (lf 3178821) (lf 7969741127546529169444) (lf 4899020805)) (node (lf 2617548809) (lf 963869282075672628) (lf 2617548809) (lf 2617548809)) (node (lf 1630279) (lf 8855473103149164445786) (lf 1630279) (lf 1630279)) (node (lf 128108608643271) (lf 5903588682303826657288) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11879587985) (lf 3309935) (lf 7969786166841337839658) (lf 11879587985)) (node (lf 8707709974640019669132) (lf 954863185017077814) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989323) (lf 1130500272888872972) (lf 6375989323) (lf 6375989323)) (node (lf 16175177901) (lf 8560117987306438590472) (lf 16175177901) (lf 16175177901))) (node (node (lf 14564139145) (lf 126452293746699) (lf 7969903271426765963326) (lf 14564139145)) (node (lf 103915996881045) (lf 112155286896704) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967054551) (lf 1103473179177041956) (lf 14967054551) (lf 14967054551)) (node (lf 2007269) (lf 7231889365801174908940) (lf 2007269) (lf 2007269))) (node (node (lf 1564831) (lf 8634112140179386712092) (lf 1564831) (lf 1564831)) (node (lf 12685058221) (lf 1008926169741606984) (lf 12685058221) (lf 12685058221)) (node (lf 105785658228184424664121374) (lf 1103509463866605616) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195149) (lf 7453340371076686266388) (lf 3195149) (lf 3195149)))) (node (node (node (lf 81000833945388945089052676) (lf 3293515) (lf 8560118002699601379364) (lf 81000833945388945089052676)) (node (lf 7046832137) (lf 918833288486420532) (lf 7046832137) (lf 7046832137)) (node (lf 40136939708425) (lf 1053967665184194660) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394278) (lf 7969660047360073564168) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10182836931262867980292) (lf 3359103) (lf 7969822198936891752496) (lf 10182836931262867980292)) (node (lf 16040468655) (lf 918836583665762362) (lf 16040468655) (lf 16040468655)) (node (lf 16174932173) (lf 1130534357749841932) (lf 16174932173) (lf 16174932173)) (node (lf 110621361578709332567638062) (lf 8191327221019652587528) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 120409073885339) (lf 810733702887145500) (lf 8781695125257353756746) (lf 120409073885339)) (node (lf 12416639155) (lf 112158239719488) (lf 12416639155) (lf 12416639155)) (node (lf 53332287332425) (lf 1103503965503078436) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577650871) (lf 7231979437793722482700) (lf 16577650871) (lf 16577650871))) (node (node (lf 123705863938193) (lf 837764092986343468) (lf 123705863938193) (lf 123705863938193)) (node (lf 105015844192430) (lf 126451891093576) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510338081) (lf 1130511271360757822) (lf 6510338081) (lf 6510338081)) (node (lf 3277083) (lf 7010591495007622332442) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335443) (lf 3260715) (lf 7010510433512864399392) (lf 1335443)) (node (lf 6778429477) (lf 918828890439909420) (lf 6778429477) (lf 6778429477)) (node (lf 15235326147) (lf 8265105231896812109908) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 1130514570432561222) (lf 15772442787) (lf 15772442787))) (node (node (lf 647199) (lf 3391835) (lf 7969786164642314584102) (lf 647199)) (node (lf 8633913990596238000266) (lf 7822257256844736544822) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129206375243971) (lf 1103478674856214536) (lf 129206375243971) (lf 129206375243971)) (node (lf 132506789404901) (lf 8560027915313891016712) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1302675) (lf 981886982677020730) (lf 7231979461982978293816) (lf 1302675)) (node (lf 131953275027600) (lf 102263037689914) (lf 131953275027600) (lf 131953275027600)) (node (lf 14295916691) (lf 1130493676758532122) (lf 14295916691) (lf 14295916691)) (node (lf 16175194289) (lf 6272586616372495335436) (lf 16175194289) (lf 16175194289))) (node (node (lf 86322065875085) (lf 981870486714056732) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362543157) (lf 1080989262411497536) (lf 4362543157) (lf 4362543157)) (node (lf 121510733373595) (lf 1103509463195516966) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523735135) (lf 6051252713483388846100) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 11074084997) (lf 3408183) (lf 8560145022098342395936) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 7822239241346715402292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840311491) (lf 116556689244244) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003056068993060733092) (lf 1103503968992739416) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 2214731789) (lf 3408231) (lf 7453376409769309945894) (lf 2214731789)) (node (lf 103915460059277) (lf 1080963973643763766) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980237) (lf 1130534357481406472) (lf 13758980237) (lf 13758980237)) (node (lf 129207851638955) (lf 6789194527430081380360) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1515657) (lf 9329115208) (lf 8191327247407931654200) (lf 1515657)) (node (lf 1482805) (lf 981886981804605498) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 1130500274231050272) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007219) (lf 7231862344203410636812) (lf 2007219) (lf 2007219))) (node (node (lf 4228128799) (lf 8412670146501176623132) (lf 4228128799) (lf 4228128799)) (node (lf 103916399583387) (lf 1008922871206674504) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101304989) (lf 1130534359763107882) (lf 15101304989) (lf 15101304989)) (node (lf 3227907) (lf 8560036929110215540756) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1138699) (lf 3162439) (lf 7231889378995314442276) (lf 1138699)) (node (lf 7046832167) (lf 1035926877187342388) (lf 7046832167) (lf 7046832167)) (node (lf 98531217785703672605851654) (lf 1053962167626055770) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 7231754255613330292744) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1812111379) (lf 3424627) (lf 7453313361573549899818) (lf 1812111379)) (node (lf 3288719399) (lf 981884782781349942) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 1103489670241091596) (lf 7449862223) (lf 7449862223)) (node (lf 8855504637150434525356) (lf 7969849198544423469064) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 50029725442067) (lf 9329164408) (lf 7453376426261984362564) (lf 50029725442067)) (node (lf 9002857884217955877012) (lf 123151745351744) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134471) (lf 1103478676735262756) (lf 14430134471) (lf 14430134471)) (node (lf 8523817079) (lf 8560054939110678544396) (lf 8523817079) (lf 8523817079))) (node (node (lf 35736342749213) (lf 1080949680529866780) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564735) (lf 119855223881800) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 1130507972423172152) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162383) (lf 6125039693076896153626) (lf 3162383) (lf 3162383)))) (node (node (node (lf 95117487743109) (lf 3440973) (lf 7453367401470543560740) (lf 95117487743109)) (node (lf 32438747504683) (lf 8634031088580233429044) (lf 32438747504683) (lf 32438747504683)) (node (lf 57730333745221) (lf 1080990362460094566) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870067985174806694) (lf 7010456377123196321800) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12147925139) (lf 9328656391) (lf 7969849220534656024624) (lf 12147925139)) (node (lf 12819226791) (lf 1008908577555349562) (lf 12819226791) (lf 12819226791)) (node (lf 16174915729) (lf 1103473178103300116) (lf 16174915729) (lf 16174915729)) (node (lf 132507192090831) (lf 5903624713299868942348) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 8043492070650799079562) (lf 7896026204447548293148) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135802102669479) (lf 1026937269984591936) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210438565960) (lf 1103512761596231716) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 66527500640313) (lf 8560145011103226118156) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2885984291) (lf 837764096744439852) (lf 2885984291) (lf 2885984291)) (node (lf 860289795624386718) (lf 128651317035080) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101305049) (lf 1130522266477199422) (lf 15101305049) (lf 15101305049)) (node (lf 3440925) (lf 8191183115727181119514) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p41656 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc9c1a151b1864e0eca55ec7830f0e2af498991b095db1e0c3c38b05157b1e0c55e83e107ce2eb255ec78315da0f8c55e531387ca2aa2988c32706814c3e6fd84d91c0d4c363d48baaa6171ed4642423b83a208ea984c32907ce0eca983c7830606139c38d87108fdb1fb447987cca4df348c3568d2c9acb49ec6b2825b04ce09cc6ac926f1935359693d92391b16094c12e8d65194a49be9379288a347468c647530589ce1c52981c4e701714c0627985eca5c7136c26b92e2a5ff1e1c0eb837b07fd4ace06492b2a45b038c9244cfd814e02b49164cf999fa33e46618189198d33e60c7818b19f133f667e8d1b031a332a97ec7830e1a1c5438b84d306254bee27084aea5c30c9c97052f9816e0fea976c0a324ca206a40cc8f11031485e90b8a3aa5a74bb49698cd4a5ef137426c84d325b249dc67452f58f0a1e0c6da91d51b654bce3c2878309564b64258802900ed4bc6100864d047d4bbe4718810992f094c12e8c96a5db0aac1538d5ca5d7202c3e7c8e30f9d4ba63c287831962475465752e78d5a365a972c7850f06136426e92e39b2e47546ca52e1868247dc1d9484391f2210a96fc6490c9a38aa96ec0c5018248ec64552db816a0ffa96cc7850f0601bc8ea84ab097e339296bcbab0f522eb296ac15119394b4e1528ccea5a3365c3268e1e8faf23cc3eb52cfa4763342966c7850f063484696864d23aa34aa965c7a918bd4b2667292b919dd4b1e314923d8e6a48f445852c58f3e3182961c0cf2583011404552bf8272327295ec80f257723cc40d52b989de4a6a95bc1bd0316028c03b92b58fbe23c43ea52b380d200ec04552b18f0e1e0c5a586e5168d4abe3c6878b0272495a956c78d0f1600ec01e81b6a477138491d52ab89b2137470f47c18f824aa63f180a2a54f238c43152a5902a22ac43352a380a2014c6ca52a183fa0a8294fcdcd253b193420b8462a47701a43c2878324754a6e3c29296a533007c15052978ac217c294ac7850f06136426e92939b9e47546e652918d5a105c2c8849c847701ac11d528fa3aa389a946cd2b23aa34b2945c03f23390c4e18980a2a51300fc02e52878f0a466a942c06f2507138405c47c58f8a329413a8cbc9be30174650482f89c619d23e2c27304ee37c2189c7e706261f14417528180c601946915231814648c43e5437985fe0de4124527f91aa1fda93ec38707fd49ee1c383f8a4f30bec1fd52778076467293ac25d1bb549ce47987f2a4e3075c1fd526f8f0e486a936c2d924d70814150526991e2217a933c7f324cb23cc3f05263839a49863c3925f85ea0fea92dc1d724b5497640381e6a4b748e41fc83871b4a37cc12d924b05ea376a92cc0a32462201a92bc1330365495617f83faa4a700ec02e52518f0e1e140c0c06b030148be917818b00d233da927c787249b07341fd524b8f0e0fea924c1d32411491e1d383f8a48b2024921c8f30fd94906392831ca47f0e9c119523d91f2236a91dc4bf095546fe03791bea4671f1440a48c791ea231a11dc7870f0a48ca119c233002a08ea91cc78706f60fda91bc06b246548d609483f6a46703a40c2523191e21f7a917c1870312062c68c8cf7245b010c045522b8f0a1e0c26d84d7245338bc8ea8e3ca44f488c6c05215a42a0172912c2ff2447080c124522185fe487e101824aa43b1e1c02e921b814e02a41fd52198f52485e3da8a12a42b1e243a48739007e01043205213802e48460118230a41f01048ce520d9476482e3d78a10a4131e1c3c2920780d606121fcc78707ef0fe405983f6a40b1e1c3c183030e2a02d41fd51f7a3ee210a901c20d041e1d523e3c7c711d948060b08190a3ff239c419c8f5106547f63ad832b06b547ee8e28024907b23e441e51f98eb214642c385c3021a15128fbc8f9106147d62898532a3e7140405c48df91be1cd244ec7ff111723a444547c98f9222742c951f186b6012411a51ef89f217c28f6c8a5115e212a8f5c88723d323e444e489391f2224a8f3c78707920f2c19c829a906b23a441a40838b8a020c0fb81b4a3cb084c17e829aa3c70bec14c450d85f20a6a281c503015614328f0c56d23bf144429851dd8026008422651db840e08148e951d98792474c036820505f60a6a8ebc20505760a628d4c4212351475603784e9084212ba1e6c78707a60f328e9c7870799474605380ab0bd917a627781d90ac217a2426c8f11099473e235877308d1473623591cb8cae19843aa51c987a20cb41ac51c7816200928e2c20704121d528e1c4e908d147060378783197246fe27584aea37b13cc05c51bb89ca073c2f451b98042107420f811d069e1d528dbc58f2336468a8daca1107a62c228d9c0b303f546c63c18787169d46be069805ca35b035c18f51ab81fe088c01251a980de13a425351a78c021e6a8d2c5f90f35468e65885911971465e037841b232d468627185eb883211aa2f3c5eb016a179a8cfc4e30a15467606a805ca337073c2fe84e50bd94666271846aa32f12f427084a6a32b138c2345193845e089c01251918b8a0f6c3cd518f8b8a1e6a8c6c2fd0539462e1058298a313239c459c8f51165461e2de879aa30b12442cc48f791f223da8c1c0f102fd46063a787450cf619d48bfc301049145f628e851f0049457619483e1076142de8ae91510c9a42da8bdc20b05f209428bcc45b090d) (q (ReplayFast.packedGroup 6 0x1e243c191f109be135c26d928d24564bd438a93630ce2387c715923b232e4b640da82d51c16062c153848312cd47c638b823b00ae4d1c94081bb0166013c3c487c524f61c9c6be80a30fca2354427826904e635a4202831305461ce46c08d1f1aba1e941d683ea8e731e3439c874d0406092c124869f06fa47c41194d69a6d235a23e2c05726c61f129b4d3691bbd35f69bc82e11b591f1602b80551afa1f149b4c37d26d1015e05a80b30f06015c38893a7275e361c13b871b1b414ebe05a878301664c6c02b528d8f0a1e0c26b84db25194eb6062871f1a7d4ea66ec865d1b994e9e05a87830166015c388825d04ca4e2438d8dd8a7371e143c184d709b637ec9cad1d51bf1015e0eb805727174e2c17682ef1b194e2e6d282eb1c0d015e9cd81cb03ae076405980ad0f061e1c02b8da51aaa381c726938b1b7e0a8410282571b014e2e11d8d3500c606ec027922b01461f84479881b0fe602d405380ad0f0a1e0c1d6820105060a8c917816502d200042c88e3d095612c495b8d39a47633da02bd39b03ae076411d87850f06015c6ce8e011a6234e46dc83ad2716136426e928fa51e38d29c5cd391b72080411d8d3100c606ec05a80ad009e1e143c180a30fc21f8c47988e31036218c14486ad1c6a47542578e270822106c3269367a6ce385269cc0b3015a1e0c3c382a1040a095c6bc4057a736072c0eb81bb009e1e1426f8d3900ae4e9c03180a30fc6238c4319395275234ec6c68d971b0e1e949c553a98166097412b8d60a71710149c553a784764e9202bcd390476015c9d2cd2104ba349269cc4df273608ec0dd80b5015a013c3c287831a724c3469093a52502348c93780a30d5a475425787e3259a34ac208841b11c634a44319366a74b08ec9c1d34504ae347a69cc1cb00ae4e0c69d82571a714e0e26f939b0376013c03180a30fc6238c4318057272a1f9446a88a90fbe23c43ea81cb03ae08ec05980ad0f061e1c9d293a7275a1e949d485911b6a0a749a782a3270633a29d6c063016602b43c187871b5a0a749a782a3270633729d4c1cb037602d405387490e82176c2eb854d0be64ea46d993ab88de142c3928676a75308ec059878d0f161e149a79345036a273c0c58257199d4e9e3c6878b0f0a36346cb8d830f4a16449a781b519a2062c4e753a589be4e6c0dd804f00c6028c3f188e310c6015c9ca87e511aa22a40eb87490e82115c33f93a51b1a365c2fbc7a50b2217dc2eb53a589be06ec027806301461f7c47887d5016602b43c187870c9a4e8414e934f268a0a8c12b9383199d4e863c28dad1b6a1e942c88c5aa72b02d405980ad009e1e143c18787091212bc011841108360a846d88d83273e4bd202bc4df273606ec027806301461f9446a884f0fc6238c43187df11e21f540e581d7016a02b43c28783272a475425584af0962104420d923b27424e8c02b8ce503164bca9d1c0631b223344017818b00ed015e031804f0c9a117c02b8477256e33829d0c04f1a7635246a3939f8c9a4d9a9cac1bb0f0a1e0c9cc8409272a37ea204c7a5075a10241f553998f0a1e0c3c393991a854e763568b38a737072c0eb81d9047602cc3c287830f0e030c06280bd1a36350c6a78d551a7e332c9a7923b1a7a4e666a59397875a1ab42c88b38a72b1644962c6ad25894d7e3c2878309b213749af53938d5a36b29c8c1cf03b6350a46ec8f511ba1cd29c7c2a305052a8e3c2878715460f841f28b3ea71b1e143c38ab7172e0f9c57e538b8b222e5a9c4c0b501664e1e3c1931aa70b0eb41f453838052062c03a53819b7e4d146c0537f8e2a376a9bed23b1b694dee98d8da6a6f30b9c16e8dc4a6ef1eec0f35375816a02cc3c184d509b2389c72693738ce21c529b8c6ad1c694dbe027802f0906016a971c7850f064b8a9b6c2ef1b7d4dae9a38d5d26d302cc911522786c602cc9134d7d84d209dc6be536788ee117a9b2c64504954d8e05a80b30f06197c38a4adf89be48aa551c7850f0e2b7c1f18aa2a6c31c94725535f9a9647546a4535d91aa213a69ccd3d268a34e29adc0a701664cba935c2a306312af655e8b04a4cb003c05192650f79208645588209ac31e0c3c38d611b4e01b49355357a6ae34d29a2c20526894d662578d72a6af0eb46df5355895e373a42dc8e310b54d4e1788d8290d3214c43453518e3a0c7a9a7c0690f061e1c15b829c936b1ea44da51ffa3fe4c4295ad2b501454d361028230a6971f840515267875a028c9338164a693369c1d68dc4a68f01b499153458f061e1c03682b3053d0de61018378a687013c05e807500b64d063e787d8a67f0eb4141533d80ca0a0a98ed31d014520be38187490e8220ba99dd20901c606e251bc2f30631283651b87af14194ce63c687890f061e1c16c82d7266f0bc415053358f5e2eaa991c7830f0e4c8a422c8f510894cce46a881ea66300f48d7527185ea49c23eec82111561f72997c725063d4cb606682c306314cae332846ea65326943da89dca64f4a2468f52c180d2033416192c0952b2a4c3d48a94a64b0f8c970532384160be4150532185e6092298fc7410e9604f42b35259a4b207a298ec8d50fc94c6e38f87108f8f1f1c447531985e6488a986d31926361e0c986489f91ea227a98dd3190f062eb298cc7b50f061ebc64253178fce028a98ac23b1a4d222647a8888a627) (ReplayFast.packedGroup 6 0x235445487e111e621c440d87f3250206ec05a80a70f0a1e0c670816902ce002c68383ad1bf2381c8ea92271bf5341e3f288d511521f8447988711b5a4bd46dc8dbf092e1e9425885d70be61412670c1bb014e02b43c28783030e078c6898ce11bf2350c8ea8189031637ec6838cdd0d5a010c24d84b1011933863c287830f0e0eb46708b3f16724754917c7a526e1344e6aa8e07245e0eb4151816b00120a0a0f1c7851b5a34f46dc8dbf0f4a175c0f18b968fd31fa405143ed8bee0c4c11d8057268e4a040dd80b5016602b402787850f06344c0e681cf26d64a446a9937301461f943f388d51156213c46b8b0707da47549ba83ad15da38d43d283eb07de0d8c3dc824f0c8a1be2576c3ad0f061e1c57653759c9a164491443eda68e354c1d687850f0638bc71385910f4a387c1f784af06c60fb2689c1d91a2534369a38db30f8a3432948d29105ce0ba46fc87c51c0d4a469a38dad1b661f146a34d0da5ea13646df4cfd9a8e4a42670c1871a9206240c58d0d19ca4b0467e8ce11add4d960c592d89a27015c18985f726e64d1c6a9823b250206ec02781d726d60eb417380a31a261f8447987f3103605940049364a6e702d405987850f064e1c56f8e2726ea1bb2689c18700ae4d1c2fb8d5303ae4dac17383ad04764a040dd804f0f0a1e0c05187e10fca23cc46a881b109e2c1c9b98e271c9a353c8ea8189031638d46898cef0d5a33f41518286a6e74dac17383ad0f0a1e0c2c892290f4a0fac9b98d4923aa4e629b9c78b0f0e062420181e3168218140a181371a0948a63c2878324514dae3c287831bf238048ea85911bf5354e97a85911b7117de11d8057268e4a040dd804f160e354c2fb8d351a464dac17480a2a52336b41748e068bef17dc6a98b070476015c9a392810376013c0eb8d791b5a381c17480a30fc223cc4389373252237ea9b9c23b00ae4d1c9408d530376013c2fb8b071c0e36b417480a3016a02cc05687850f0612bc8f8841b1bed4db63d283eea6d7354c5838057047602d405980ad0f0a1e0c9ac84af23e2106c6945367896212aa670c1ff271d17de11d8057268e4a046a981bb009e2c1c6a380a30fca23544548ce126b24d9c6df8db5039617dc69e5367960e33849ac823b00ae4d1c9408d530376013c6a380a30fc223cc40d83ad26ce4d9614182a326c94d9e583805708ae0c4c05380b303fa1d243a0824b265e19d29b2c31326c7029c0598318a6b3015c9a3823b26ab4c349378d34a45733a467b8591244f1ab424e45f783b217dc6dc49cf8f0a1e942c889ce9a8f0b9c9b64ce19aa62c1c11d8057268e4a040dd80b5016602b402787850f0612ac25784bd247612c46708dbf1b620bbc8f880a299c3354c11d8057268e4a040dd80b3009e0b9c05191f11a52338401492b70396351a8f8c7e311c6218c2088023009e11dc9b2845e9ad334a4017847700b5354e58384dd09b607647264b07a7120c4a39cd3911c0207346a7431386261ce40eb8dc48e73015c9a383131b4e08ec69280b501661e343c58787075a1ce494a8ddb26c61f146ec8dcd08fa136c26a8dd51b9e073c91d8d3f036a335c4c3c18b130d1ce602b93470626369c11d8d25075a02d405987850f061e1c39c8dcd23aa373c3e28ddb15db1ab43d08b4e8f8b1e0c9b9449585ce0eb4005800d02d6125414447398476015c9a392810626369c17381bb009e028c3f188e310c602d405687850f061ce46ec847d0f8a117c208841726a91f1605a80b30f061914323937e8e731f9446a884f04760c4c6928057037602d405980ad26c6376c39c81d91ba91ce69a38da705ce0eb43c287830f0e1e9459f83ef0b220d8c6e784af07db008c124431383960fb402b9363062609dc6a943ed8626015c93d83ed15da015c9a3927b1afa0c4c11d92810376013c3c18787160e1ce405181cb0fc6346c69e88e3075a2c2c58288630d5a1f1239cc4d90e712c1e11d8057268e4a040dd804f1aaa4d5c0e78e4d2456028c3f288d5109e0fa4134922695db015c189927b080e0fb23e2c739016a02b402787850f061e9437787c5039e352c8ea84af1a92104420d845f08ee351a3e2c0b5015a013c3c287831c6a47542578e270822106c9b347398f0a1e0c9af84df09ba073c94746eda3aa38d21f6c1cb1a850c4e189831107d91b9e1be824887db1ce402b80b50f0602cc388927b0f1a0c4c18693471afa08ec3c487870dda0fb469a8dbf251a0b441018057016609cc124837d1be50fb602b80b5016602b43c2878304d20fb4124936b15da008c10186ad26b10fb611d8057268e4a040dd804f0dce028c3f288d5109e0d8c1f686e526191bb602b826904e635a2373c7830dce1bb45d6431380ae02d43c180b30e721c4493d93470f0e0c4c1858bb1160e2ea41408dbf1b5a1e949d7431380ae4d1c05a878301661ce4388927b1afa08ec0dd804f0f8a4a043c1878706262ec45838ba90de64d5c70347c58816101402b82691ad11ce611d8057268e4a040dd80b3009e1e343c4871723e21f1493d87271afa1ce415182d105aa080c91d824b0cca4aac18984051af14aae9558e2f09aa38f26bcc1d91c011ce6134805703b202cc39c8d78a7671f7c05153b1a47637ea9d7c1d91b714e9e13b8dbca6d309dc702528d880a0eb44fb51f183ba015c9a3823b016a02cc3c6878b0f0a))) (q (ReplayFast.packedGroup 6 0xfba03dc0570f0e01ec204934724aa36b2204c07b0812381c17d82f11b1a09746e24e078812101c03787850f061e1c9da4d538f061b9437492b102c2275a5a0d25b1c0d102603d8d831b5a102403d8dad05ea4efa204c26125fe36aa03dc40700de2c5456f81c500c6013c3c687850f121e0c20480b705b612ac25784b10046005c208841b00f64d1c1798d531b62369c0178477018a1ce405180710fbe0b5447887d510ae01e421d92d30c4208d203dc40700de1e143c18409016e12bc01182db0f0e38e4178829f00f61c6691d93c280f70a8c58a87410f061e1420391d50e9219fc03784ab15be07140ad878d0f161e1c3a591f10f4a48ec03d8b4f16961b8c5a984fb1682172c59a8567027a04dc0da8cf9132901ee031804f01461f7c47887d50f0601bc3c284ab0962058403d92f319a2335c3268718a3e349d46d24e39962a36fc71c80bd0e711026203806f162a2b7c0e28063009e1e143c193b708124d1c6a98d470146465c2708db123e212ba9dbc06f00ae4a0e05d928288132c541ef938b0f061e14203806f15be0714031804f0f0e028c3ef88f10faa102471c93b58542008c97d53b1805201e271cc7a5162a2b7c03181c507be4e2c02780a30fbe23c43ea87410f061e1420391d50e9219fc03787871aa6360c3268b4b02c21ce4270802926ce01da204c06f00c61e143c187871b7e0a7415082a3004608142568d81096212fc016807919ed101e2c88409080e37ec17f82f52771101e2c88e391b6a102416d8b151c7a2b7c0e28063009e0eb43d293b105e6373c06280a30fca2354427840707d54ec658a85911c7a1e9471c8db5075a102416d8adf038a018c0278d972732028c0618d4b27620d949e453b187be1d343a08787155a04ec1c753998b22365c3d283ad038a1f9446a884f27960fba71cc4090b220bc46e780af26464eda38cc0a30fce22ac46b87190df1102658a85911c7a2b7c0e2806300ae013c9d88db505d238e49cc8dfb275e028c3f288d5109e10229d7c0c3018a4ed46a553999b6a1e1c1d687a5124a02e406d93ae9c732c542c88e3d276236d41748adf038a018c02780ab2732028c06180c51a96373c9318dfb075a1e9418f84e31c3e1e1c392882f1c72191c5a55399962a16449d88db500ae1e1c9cc87e71156235c3f288d5109e38f41748adf038a0eb43d283eb279a138c70f80ab1c7a0c7c38b87250df2191c71c53cf9c7a1d243a08787279d4ec62c893b0a79f19fc9688b4a8813015c3c3939905d207143c383ad0f4a102449283eb1a9602e406b93cd880e373a9d8c7830f0e01b49d853cb88120d946a593c98276379a9d8d3230542365c10282571ae54dee27687831c334e3c3884b15962a386417b83011baa392e12e8d9c9c33139c58a87830e221c7c38d8dd504ee392a58ad3b106020bdc16d80b7015e16440e2937b00c61e143c193bb23aa12ac91d84bd095e10449e193c90e3613ec58a8e191c16120c7154e1988fa11dc70c53c98f061c2c32287c1278f36549e2c25d1b991f0602784db0f824f029e1c0c5017a335a9e0c04f10c6117c23b8d9104ba37229dfcda7277b09746c153bb86020bdc9dccdcf276f09746cb53b18b22015c3c187872762139c388938f27312c563c38b1f0b9a2c529dad2631b9d4ec62c8937b00ae1e0c27387110e3e1c6c9bf93b1271e242602b84e70f061c4438f937f275e02e46e7878d0f121e1c48453b1a74e17da484c06919d20b541538908a75f373c6da878d0f121e1c06c80cf1a964eb667482d5251b0a9c946538f8f0a1e0c9c7537f8f1a1e243c1878700da0a7415080b9040a4dfa9c4c00100b54dee9bd93ad06064e2470053ad80ae1e1c9c483fb1c014dee0b0816300c6013c9bd93ad05b60bdc18182fd26ca36b49cd8dc5017a00a415392b500e94eb627380570f0a1e0c38893ad271f01bc9c784aaa75b4dec2c880570f0e4e661fd8dfaa713015c3c687890f061e1c1d68db900da0bf414e82a1040a139c9c4539186060fea983c4e70e921d043c1878706064c1c1ff8715070e19ea9c7c4ff01714dee2c880570f1a1e243c18787075a4dec6a9806d05fa0a74150820526fa387c27193898e2202e438f937f819e0b629bec78700da1e0c17e82a100461e1427684aea6f70eb42c8816102c6018c02b804f0f0a1e0c22b84db26f6036427393591b6a1ce403784ab017a00a405c84b100ee0b6c95a537b89b6115c2c88063009e1e143c184e726b236d469e873900de12ac061802909624adc16d82e126f54d6627387490e821e0c036932305fa0c4e38887150e3619ea02bc783016602d411d8313018a02f402b8d25198e48ec98d9358a6e71e0c38887c50e3e373202bc1cb00ad4dc691d8ceea6cb380466e859127611ce66dc8cd50b224df22fbc71f1b4d015e18980bd0186015c9a387850f0634f4665923b1a9617dc6aa86ad26ca0f7c39c859117b701645ed53658626030c05e8ccb2476015c9a38d3d0bee35549cc81d91a9d17de18980c3016a02cc3c193ad0e210c4e02b823b016a02cc3c287830bee0c4c69591d50f8a4d62189c1cb06254a469628dfa9a271e942eb87bb172d33861d6816a862707641894b079a924d9495543ed800a016a189c5f700ae02d4059831303ae4a42189cb0700ae0c4c2fb937307da08ec9a392810376013c05181d70fca) (q (ReplayFast.packedGroup 6 0x206c3f9807b00ae1e1424a84e5080e17c42f682f724eb153422e85fb1b2311ec723440780ae013c3c2878309ca17c42f6854d08ba118c23d86450e2a17ec72343eb838601ec03187850f061e1c1f5806f23aa13ac2578023080e351c991937d05420bc49e384dd23e1351e03787850f0613ac257841b00ae12240ad878d0f164bd46d884dd08ee36fc91d937b233633540da82f71a7a062c6d38405132d101e3c2805709d617c42a6806f0f0612bc20d8411004647541ef804f0f0e101c991937d05424e2c17880a30fc6238c43191f1278e013c22e846308ee19346c844078f0a015c275806f0f0612bc2088489009e4bd4203886311c61f8c05182db26f6351a1f5c07b00ae17dc9b8927505de070c03d806300ae013c05187e311c6218c1f593471b6a4e8c5a9d347082e1394203c057009e1e142f885ed0a9a117423d8b5287d749d417781c300f64e7c1f5840700f64e3c9dac057257236529c7c05725724f12203c2ef03864ee4031804f01461f8c471886300ae1e1420b84071b0e35cc05b85f10bda153422e847b1b3717ec6cd4d7380da1e0c3c382a1040a09a46ac4407882e013c05187e311c6218c02b8785271d0fae0368063009e028c03d80570f061e1c1789345259e0a7415082a303fa0fac66784071c3d333e2778e06880f1f8447987bd0fbe23c43ea8063009e35bc672802d080d0fae031804f01461f8447987bd0fbe23c43ea8ccf005a095c6cb8cd1082e0faa667c7e111e61ef43ef88f10faa018c0278d73199e105c01483eb87d601d29cfc2ef00c6070c02780a30fc6238c43180571b6a360c9cf93a3a57236ca9cfc057009e1e1420b938f8c9a118c2a6938189ca17c293ac07b0bee49d29b8d2b9255549d66df806d2646369458c9274a6374ae4717528389ca17ec2f64b199b7e01b49918da504ae4e022fbc1c300c6013c3c184f325064d1c18087c50e2236cc98d8b1910c6238c3f180a305c217da941c057091e4bfc9419367a5724c6e58a93591b652c5622b84d516294bfe17082eb1b0d4a0e02b848f0386018c02780a30fc6238c4318b1925724f1a70ac2fd26fd2c663c2805709e617c42a685ed009e1e0c58c841708c61174322847b0e2a0bf45a9c5fb1b6d2c6622b8b15a6b236d2247c4f308131e0c17b931a80f72c5403d8409091e0fb470080570f0e4a0c97f43ed9632018c0e183ec963302f49b843ed9c9a0ba43c1878523aa389c26e806f009e028c3ef88f10faa0fb46ea923b09c24ac467743ed8f061e148ea8e151c9a389c26e82e9009e028c3ef88f10f961f8c471886316a6393471384dd009e367432683ed08bd123e03d84091b7201bc9918d9d1632123a70ac7830f0a47547138477232e385258cc05705e238e2204cb1500f6393471a84090186031405e8d4f1baa33bc9318e01259e36e435683ad0f061e1c02c8b18a6cb367472687490e821e0c3c38e270cfe4d3e3268b46a59f0bc49a7440980f638d402b87870812380496792ffa4aa3672967c07b2507123c930c05724c1102658a807b1c9a10249a38aed1b71102658a807b1c9a136403181c3009e0bbc05187e111e6206c6ce84091b721ab41d682010511102603d8d9d162a393426c80630386013c17780a30812123e12e8dd4881301b43f088f30f7a1f7c47887d500f6018c02787830f0e0bc49a7829d054233bc15181fd0052101e9d88075091e0fae0af800e80f72c54203807b08120fac94180bd24f64d92941c07b162a101c20483eb16820ba40378adf038a018c02787850f06028c3ef88f10faa4a0c93d8dc525fe4d92958c2a7259d4a0e203840916a7015c38cc2f31c710fae0e28063075a2d4c179871900de1e143c18b53016e12bc20d841100460bcc173827d23aa2b7c027878d0f121e1c05193670fc61f943f387a511c623544558863109e235c1f783eb24760b5450092b10df24a0c1878dcca5630d8c322824ca507013c37c845f061e11dc6e44b5380de015c94182e704fa1e0c3c291d515be015c027878d0f121e1c05187e511aa213c95893670f4a0fac91d9197271e0b545a98a01061e372458f84771b994d9e56f82e7009e028c3ef88f10faa376c03787850f0634e497fc2a709c24b3e9b393b08f8302ac18f440980f6101c58a92ff08121f0405e936505ea1c623e0cb15080e01ec97f8409168201bc3c28783016e12bc20d841105b6475456f81c500c6013c05187e311c6218c96782f5278e1f043268d87247209cc6c552cf962a2d04027936b1b1a4e7c6fb440980de1e143c180b7095e106c20882db0e8247543a4867f04fa2b7c0e28063009e1e1c1ef83ad060a102405180bd25b234e43d28b4b0c9a4b3a204c2db0e821d2433f81c50f061e1c3f288d5109e10243d283ef16962d3c3718b53047a365432387251b4110263f288d5109e1f8c47188630e821d2433f8adf009e36947178e1d081211dc2e8845ca5ff101c02b92ff1c721c6297fc07b162a4bfc5a082e90f061e1420391d500de2b7c0e2806300ae013c05187df0fc623c447187d5276a4f1c91d919709c212ac25784b1082202e49e080d90c9a4e8c69d53b5a562101a71cc06f1c714bfe58a87410f061e1420391d50e9219fc03d80570f0e0eb497f87a516962d3c3718b53271f13849c752ffa3e24ac603780571c731384703c0db017110263c38b4b047a) (ReplayFast.packedGroup 6 0x176a70cc07b0f0a1e1c7138d951c5e1e9459f83ad1b664d1412b8d6e93f3360c9678cd082bf115c22e84610822105c70e92d11c79057666e92cf1b5901ee02b878700f6057c0ae80c3018a259c92f896282bb1e1403d805724ea17c44fc815c9b37201c0f549f982520fe24c8c30300ae492a0aec15d00f6015c0af8313a57237e20aec07b0f0a015c93a85f10a9a17b40af8063009e05741898991168249ec26e8dc5270e259c171847b037a028c3ef87e311e2238c3e5886300b6001422e499188ae015c0af878306021c5432f930726d23712189c15d24ea057c03d8063009e1e141898b4109ba354c4fc886311c61f8c05181bd12c6466c12e8d3a92cf1e146cd431388ae1e1403d805724ea17b40af878306264bcc26a896708f638c49c383031c31259e93a845702ba0c4c97984d500f61e140af815b0f1a1e2c3c4899106060bf46e28dfb1b5a48ec8cd8cdd05aa06d46a1818b054e259a4c8c45713210c4e3a487410f060b6c18952f388ae01ec3c2805724ea17b40af87490e821e0c979847b270e0c0c18953878bf637fa979c15d08ae01ec3c2805724ea17c42a68063009e4bcc05187e311c6218c22e8411082e38749dc52f382be01ec3c281bd13220c0c6cdd19b1a8526463a487410f060c4a0aec4570f0a01ec02b92750be2057c031804f0f0e057438c82f3250e26445a092ab1b360ba49b880a325e649f46fd53718f0e06f493e8d42a5e7105c179854d00ae013c3f188e310c6118c322824b0036390e06d8b1a9b374d1c3c3927d1b592646179938682bb115c93a815f00f6018c02b804f07d62d0426e8d9b1aa6218c47187e3014606f40ae92871a96350c17a8e3882bb057c22b927507d62d0426e806300ae366c027807b1aa6218c47187e3014605740b181bd10be23c43ea815b0f1a1e2c3c287830f0e12244c8868b00e200a403b8491131e466c0da4d5389ba115c3c280570be215342f6804f1aa6104420b8e1d25a238c42304e1d8f0a1e0c708c06f095d366e3c382db07f64e2a6a9c4dd0f0a015c2f8854d0bda013c22e846308f619346cd49f985c60bb46c3415f80f6015c3c2815f018627e48cd8d39a57235224fcc07b02be030c05e89f900d203144b1868b075a02ec02b9275163648ec4c84b1b85e602e24fcc7852336332a4c8c4570f0a1d243a087830f0e0fac33f919b1a96355469d86ad269d258e3c2919b1a7d1a2e3c2919b1a7a4b3c665448b9b7e4b3c67b43eb8e921d043c1938e82bf01ec02b878d0f0a1e243c1878707d609f41d6848b091201bc8ea84eb095617b40af868b12c61c646e692d926e24e7c03882a724521bcc16a8a0092c701bc3c2878300f613ac8ea80570bda09f40ad878d0f161e243c389911c86373496c8071054e466c16a8d49036a062c4b149918f0601bc3c284eb09564754244815b0f1a1e2c3a487410f0e48a433f92d900e2466c27d8b07036a26446a989948d17057c03d805709160fac1d684dd0d160c3c4c3c30126f50c3e03787850f0613ac257841b00ae17b425583ad04fa1e343c487871c8648ec8cd85fb09f60b544c38b25163627e41878af4964b11ec23b8e10930f1e343c5815b036a1e1c6e48cd71a7e11dc4c3468b80de1e143c1807b09d612bc20d84ab02b61e343c587871c3a12fc69c8477233635540da898682bf1e1403d8057091613ac2f685f10a9a01bc3c184af0836104425584b123aa0fac17381c300c6013c05187df0fc623c447187d510c61a2c705802f02be4ed438c8dcd25b20a9c03c415f891601bc3c2878300f613ac257841b23aa015c2f684110be215341f582e700c6070c02780a30fbe23c43f188e310c61a2c705802f0fc223cc3de87d50402003c0af92f28d17013c22e847b08ee17ec708448b87d601ec02b868b161a122c71547c586021f12245c07b07d61a2c586878500ae134c2f683ad0f061e1c26c848b09262c949d18b2326e30c049b853a38f061e1c490805709a64e8c721931aa747015c95c939f8f0a1e0c3c38dcd233635249bec40516094dc63c184fb0e21390e3a487410f060bdc3888715199e4df2586c3ad08ae135495593bb12111a2e1f5807b00ae390c3458aed1c551a2e721807b00ae4dc45918b0d0d1638ae95c8e1e961b1e0c18087c50e2a2c346e6865f04ee38aa591c05726352c36179830726e51a2e3c2807b00ae4dc42f683eb05ce018c0e1804f01461f84479881b075a1e0c3c393b504020a24248931b273e4e8c385871b09f62c8c5868b270d1609746ec53a384ba09949d4539f85ee4dc402b938726354dc627784f31c5d390e1f583ad00f6015c3c287871c862bb493a85ed1c621e8458f4e3188f617ec718527589ca01ea721c3eb075a390c93a8e3d0602242293ac3eb05ce018c0e1804f01461f8c47188630fc223cc40d87f300f6015c3c28495273e02dc18085f124ea17b2721d37127720fac17380630386013c05187e311c6218c3f088f310361fcc13e83df00f6015c3c28783092a139420385f10bda0c142a6845d08c611f423d86450e1617ec38d8e42a6e30fac1d6937105e64e7c4848e3ca73f0fac17380630386013c05187e311c6218c3f088f310361fcc03d8495080d4dc622b807b0e921d043c193711c7a13cc9c7c2f70e221c549bec71d0cf54dc61f582e700c6070c02780a30fc6238c43187e111e6)))) (q (q (ReplayFast.packedGroup 6 0x35660e181bd12ce0c4a591c07b00c6013c3c2878701461f8447987f3103609746c683ad123e05ac0b48009030e0a0c15182a7054a33449618d58880f057c03d80570f0a1e0c2038b231bb628a46e68e0b09c635846d386ad259631826b0c2fb26fd28a693d8d871bb61e343c287490e821e243c1878708ae193433f8c55166e095c6b0827d0d5a0a046e78a2924760b526b0cda705f63582591c991080f057c031804f1b8a070c2038ddb05de028c3f287e711aa22ac45488d7164637342718dc51bb60bbc0e1807b00ae36446ea894b24961e946d3854d0bae4dfc2f980a918bb467c38b86f90c8a11ba591c15f1b8a070c031804f080e376c17780a30fc6238c43187e111e621c403d80570f0a31749a38da71646252c23d83ed2506374a62ecddb18ba13946a9440782be37140e1878309ce101c9a3830126e6369c3888b230e3611f46ec440782be139c6e281c300f6018c02b804f0f0a1e1c97f80a30fc223cc3f984071b9a38546c89349273e3752203c15f1b8a070c03d806308ae4d646d39349164605ac23d80df080d382e3c287832525381e139825d2472362a6c8c0572535343646e88be9a03015c70a4c5d88ae1d043a4867f0f0a37146c38ddb1baa315e3d2864d18b52c8e031804f02be4de405187e111e61fcc3ef88f10f9609f403d93492689253e3c2878318ca31743778c569297371458c8dda880f374c09b8d0082bf01ec02b87850f060c1c0af934705e6101c2698b231a1a4dcc6c88b4101b602e44a786f31295364656f807b00ae1e143c38ce1075a204448f8cce9647134c17984571c721024955440782be0bcc02b840703864dc493192870625101e0af82f300ae1e1c1fd840702be0bcc9a3830700f6015c689937319ca2c8c6c88d6e99cb2d0406d8e3919ca02e26c8c7850f0e36426b7c7851b7e36b43d280db129e02e2689c4e509ce123c38c8b53163233825a9c4e31bf12c663c28787075a1e9459f471989ce138c717448f89c636ca203c15f05e6015c3c3927d02be0bcc9a3807b00c6015c02787851a26102467e80a30fc21f8c47988e310e2218c6b78b1916a60fb42f68719091e38c420b8947080d2c66031804f02be4d1c1798d13081233f4051807b00ae1e143c38b191b230eb448f8e069a27057c9a38063009e344c2738cfd014636442728e009b231f84479887109ce057c9a384e507d9344e0af82f3268e01ec0318057009e139c67e80a30fc223cc4388d131adf36b45a08e39128e37ea689c063009e028c03d87850f0e4e8c58cc7e511aa22a403d87851a262c62672c6ed1bf52c8e179934700f6015c3c287830f0e33842f88b230e3233941d68b39123e1ab46678e1e99cb15846d94ce18f0a1e0c3c38e271b7239348ea83ad273a38d25a9c7e311c6218c3f088f310e21fcc0af934700f6018c02b804f0f0a0fb42f8854d0e321174247800b19c10fb603d80631c9a36e41f68e35128f105c913448f8fc6238c431934716a636d2189c1c3038a38020afc0570f0e497c03d80570f0a1e0c0af80db0626134c204930f092a4e52189c15f01b601ec02b848f1c02139420484950625123e0af80db00f6015c3c28783038a123c2048b41092a37e48ea8dfb0dda02e417892748ddb1e143c1806d2726252a24acb411b1a1e143a487410f061e1c22b864d0cfe251c62a8b3718b602e437282f118ae36b418a82811451123e0af8d8d00f6018c02787850e921d043c184e109c6139c6fd8df90cfe4e2c5a084170c9a028c62a8c5b0fc61b944718c5710c61c9422f847d1c09057e03d805702be125424786ed160f4ae4408c78509a6015c2f6807b02b61e343c592ab2476465c8cd85fb036a382c5838e23090226ba376c78509a6015c2f6807b02b61e1c22b84dd255638e48cb85fb05e22c949ab8b12892b134c3c28783092a2b7c72684dd09b21bb4983449589a610220afc1c300c6013c24a84e5091e4e2c05187e311c6218c0af8d53276a125427281c300c6013c02b848f2716028c3f188e310c6057c6a987df11e2201c3c285ed0be6466c95c8d4903ce095c0c3818b1ade4b04672415f8f0a015c2f8854d0bda013c59185fb1b22057a24ac07b00ae1e143c38811081212546ce8da50f4a036c59f894f01720eb49a944958386018c027881108124e2c05187e511aa22a403d87850f061e1c979845723aa12549d583ad167248bc59f53ab80ae4eac9dccdb9276f036c9c453ab8386102403d87490e821e9492585d70a9a17cc06d93aaa453062c4e744958386018c02780a30fc223cc438881b0fe601ec3c28787163248a406d83ad0402125424b891f02d20a0c2588073030e0a8c0488cf6a5e701ec02b87850e921d043c187870cfe4c1c9db864d18aa2cdc62d83ad0f4a1b946dc92f318ad2046273938b1022138c70c48118386018c02780a30fca2354454807b0f0a1d243a084570cfe20446ce8da525431e949258c5b08b62f7a408c1c300c6013c05187e311c6204405b80b100f61e143c18787276e193459b8c5b075a0f9c3d28db9254208fa9dbc07b0f0a1e1c7268b1927470eb49cfc7a3167d4e3e4798870a71301b417880b8a70f01bc2555345a71205aa983c7850e921d043c187871c4e38bc33f87a518b62cfc63086e3075a31946d992f385e21e0c3c3806d053a4b1618b80b8a4eb4b146d6524b8f4a) (q (ReplayFast.packedGroup 6 0x16402b804f0f0a1e0c03d8873091201bc25780210822106c9048d291a6a34c4966847709ba1e9422f895710c6238c3f180a3017a48ec663487382d21c6411d8057276e206a204c78d0f161e143c38408903701649aa4719a61a015c05b881b268e252c4398718929702dc0b4934712121e143c380b100ae061400f824b0e921d0422b8675015602dc997490980b24c3402b8d351c7249ba439c48f0d5a38e42718e1e903702dc02b8e39102305a411d8059261a34d4690938324dd1a2e6df864d1b05122e1758d82881301ac928818501c602e406680d703710fb693487ca82d3139c204415f80b2015c3c287830f0e349c6d6806b2532061203dc1c7047634c202cc0570f0a1e0c03d815f0186031402c8169278634fc91d93af061e496c5148dcd09c635846d386ad17b50c3e181924e82d3498402cc15f018a030c03d830f07da01644b1894b1ba90166031807b02be02641f6830f02d22d0402b848b05e633945a98e391bf6251c43988e310c6030c4b384171c02350c027805908ba04f42a78dfe82d305a41f6448b87da01ec0af80bd061e030c3c287830916259c66e8b411c0248ec94845f79b1a2d043c287490e821e0c33f8df90c9a3152245c3ed04fa01ec0af830f01861e143c18787075a2ce4245845723aa17dc58c86ad19c2466c6a545f78f0a057c3c3807b07da0eb4061830f167e35548cd87a31c99122e3c3878500f60fb41d6830f0e921d0433f8b37061e1e1403d87830f0e2ce459f86ef1b4a057c0618d5504c204ec6f943ed82be031418780c307da258c6e28ddb0bee37521f6c05700f6057c05e830f0186122c345815d07da4d1c1798d3d1b7235bc3d284e31a2636e43c2931f027a310c2a78db687db057c05e89f901861a2c187848b00ae0fb49dc85f78f4a057c03d878500b22f7a203c7850e921d0422b864d0cfe316c3d293b887db01ec18787850e921d043c184e30cfe38643268c5518b60fb437287a508fa4d844a743ed8f0a2f62187c15f018a015c273840907da37140b4c3ad02be01ec3c2878700b22c4a0afc15f02d20c3c203925b24f6126c12e92e4880f2644187c16902be01ec3c287830f0e101c1878adf093617dc1d68b39167e1bcc726919b1aaa1f9e2028afc8bef05a41878adf0f0a1e0c9878b411c02475426e8810861f101c0b484d300ae0c3c3e2830126f617dc6fc84d51bf517de3c184d30e22015c9bd807b0f0a1e1c1d689091672247c24680b909fe2c82187c16909a6015c3c2830f0bee4e6c70092971bf117de18785f7080e01ec02b87850f0e0eb43f3919b15fa101469c47e78fce392c2fb47e782d217dc12e92e2861f17dc203816909a601ec0ad80570f1a1e2c3c284d509b60c3c7008dfb0bda259c8cd923b232e17ec0da8cdd164a062c4d7430f82d2136c26a815f00f60eb43f3830f16191f9e13e878d0f0a1e243c38e3524760b5467782a713f517de0b484d302be015c2fb830126e64dec26a8dce8bef057c6e2840702d2015c2fb8dcd1c16135c95c8dd48bef05a40af84d509b6373c1878dd4880f05a40af8057080e2b7c24d85f709ba136458386ed8f0a1e0c94745f79b7e01b4991825d1b49126e94a8dda880f05a40af8057080e36b424d92f50912135c2fb8db88937136c58a8d471b71101e2698e1487db38546d34169880e05a493d8e0682d3101c0af807b00c6015c02787850f0635643f393471afa028c3f088f30fe6206c4388b2319e60fb40b48b411bf247546fd86ed0d5a489c24d800b001a12c40b38285030e0a8c1538cdd019e02420b4cd131afa356403187850f061e1c1d68b39123e05ac0b4800901be061c14182a3054e0a9496c8d1916321ab47158ce087db33cc5918d5900c6013c203815f0fce4d1c6be80a30fc223cc43887df11e21f5403d87850f060fb45a089471bf601bc91d84e1256233721f6ccf316463564031804f080e057c3f393471afa028c3f188e310c61f84479887110361fcc03d80570f0a1e0c3c383ad16722cfc48f816b02d2002c00480df030e0a0c15182a7054a340468c8b190dde0fb4231854d0be1346668c8cf71b0201246b94d018f0e1e1403d83ad123e2cfc03180ab09ca13841f6922b0f4a022c68c80491b0133ce20387e7268e33cc1398daa99e71f9c9a38dad00f631761be8aa395464e32591cd5900c6013c203815f0fce4d1c6be80a30fc223cc40d87f30f060c045918c5d09ce1c5432f936898bb0c0403d806300ae1e143c18787075a247c0b5800905060a9c27387150172197c067827719e52c8e18093470f06139c38a865f274d1f9e6ac840700c6013c591938b01461f8447987f31036354c3f38d9100f609f4689938b1ab2018c3c287830f0e0eb459c816b00120a0c15392d904ba4b9c6d247e7880e36446a98d5900c6013c591938b01461f9c45588d70fca2354454815f00f6015c6808da51b2a360c9da84e31b3a4dfc92587a50bae02a42a685f318b9354e591840708ae354c6ec83ad1b2137663a087490cfe057c03d87850f061e1c59c8b3f166e1bbc8f84d73819e022a6a9c4071b2201ec59187410e92115c33f8d5900c6013c9c580a30fca235445487e311c6218c20387851a0236946c18d731aa64a846ce4d73816e35ca680c25d080d2c8e6ac840702be34049bc8b229b2309746c64d0189ce101c0af8d012779) (ReplayFast.packedGroup 6 0x335469e818b01821014255c1e9134a267c4068493263912563f280a283c7014403d92ff0386018c3c18787091e12542fb83ad0e7212ac2c88d4f080a031c582849301461f9446a884f270a0d940f147399baa1bb62c884aa8bef01c439c84ab827e057224ac78d0f161e243c382d5036a12541d684ab095e16446a7928d19dd12be3c2878715fa27ec20282a7199512ae3c287871a7e335c6ea818b0b22263224ac7851b4e335469e8db9031610142c8899e891f015c3c28787193a328464991a3075a1f9a0c2c59102a205763a68741071e2a8a03dc7830f0e01ec05680b302ba05a49aa82a1002a015c8ce8c8e82bb01ec05980ad00ae1e0c3c38185194e05742478dac82bb06140b48b4100f637ec0ae86ad014e072c0ec848a891f1fcc150418582d2061471e8057196201ec3c6878b039607640928d4b1c6a1e9424783ad1b6a4b3c67481b5027e062c02c86ec891f015c6588787155a04fc02c43eb8d5a2af20c2c16902ba115c03d80b3015a1e0c3c381cb03b20614957848f002a00ec15083ea891f029c02e43eb8f0a1e1c1f583ad091e338458c898d095e3552247c7830f0e16449ba8d4f19de1ab40c5898e87d736fc66a8d3d245236e20c2c0570f1a1e2c65f91a31972324c58c8c9d259e06d40b1d2291915057603d81631bf6363405a83eb168237e432687410e9219fc3c6878b0f0a072c6bc8d430b2217dc3568dad02ba4b3c0c581b51391058e03d8163016a0fac71e92d10e821d2433f878d0f161e140e581d91c6a1e949e78c5b075a05846da89db259e06d20b1c74100f602d41f587490cfe029c3a681d9092a123c09f838f154616446ce8ded06ca061203dc07b00da0bc440884ab00ae329c03d87870f0601b417882a10d46058a255c07b00da0bc4255881181b6138c05c47f381a61c6600a805c830b164472692df030912ae03d806d05e21a8c25546ed8f0e260c4bd83e312f91a8e06d868b89ca02e2255c1690f0e01ec3c1806d05e20a840b184958e821d2433f80570f0a326c65f8caf2346315c65c4163803e1d343a0874b027e0e3c09781410acd057e95a807880f71d243a087830f0e057c03d935503860c4c6fd8d8d1b5a2d0495c86ad0cfe37e42fb864d02c62d1a03dc4ab1a4e125403d44ab8626125695c84aa8917015c65384570f0a1e0c9b5805d007a00ec9568cf913950da64bd83e5130906163d08ae882bf06140b49355091604e40c2816926aa1a2c24a92b908ae122c0af87850f061a8c6fd8d4326d62d0435692af06d2272c0c58cdc8d474ae422b935525021a8c5768d971a961bb40288adf16324e640518369017e33a2351c3ad2572115c3c287871aaa4dd49578369131a12be0c58cf6892b122c09c87410e9219fc24580d30f1a1e2c3c18787095e37ec6c68df91682125432686ad168e058492b89d6895f1d043a4867f0f0a1e1c1d684af1b2e387c71e93cf0c9a1e9471a85f116060f940948aa6895f0eb43a087490cfe034c3c287830f0e12bc2f88557091e1a8c3568b4725be36543238da08d471d043a4867f0f0e36947178e471ca211e43258b16895f0eb43c18787095e1ab45a787a526c912be3a087490cfe034c7178e4d0b22123c257468b82d2061424584e509c602ac3a487410cfe123c3458dfb1c6a38f41d687a5279d1a2e3458e011c9a0eb435693648d171d043a4867f0b22344c25785f70d5a2d02257c7850f0e0eb458c8b371b4a192c728448f8e4a4854351448b80ae1e143a487410f061e1c64d8ca7196232fc1d686ad1672468c95c867f269e32ba203c59100ae1e143c393a3194d078e09f8dec830b015c64e81391b6a05a46df84d91b06014402b8c9d1a46057c9408d3d030a078c05180bf19aa0da601d91ae83c736fc26c8d8300a21e143f188e310c6078c95c85f11b66153420b868b08c5078e3f288d511521f8447987f31b7e136402b8c9d01a6360c6d68db90b22078c0b384070016341a0c2cdbf0e921d0424784e509c61a2c6dc867f2741057e0af82e705ca36320afc48b1b5901666cb83651bcd015e3c3805700b2495402c80570f0a1e0c3c3871900de057c0c2802125f212ba0afc15f06d11c6611d805900ae1e1c93c805900ae1e1c9c8881a895713cc1f5415fa4c2016602c815f2629102626984d50f8a37e20afc15f00b2015c3c2840909564d1c1b389870e3206fc03d84eb0bda08ec2fe8d1a8e331e0c3c291d500de016402b878710221c64695481180b2013c11d8d25250234d406284dd01461f7c47887cb09c2387420d8d688e33061401092fa8813102425593470476206a28ac40503c912ae0af823b06d1102611d84e702be01643c18d2508120c0438a865f04ee34ca204c15f06d301649d24367a6f235f46d3415f80b24c3402b87850f061e1c0b483671a4e2d0403581850042057c35692fb1bf5057e1b3815f05e236b21b3c16900ae1c641b3934705e6102448443678e32016402b87850f061e1c1b3881100de47542578d2b004206121b3c16927161c6402c8057009e1e143c1878710e617c42a68811091201bc25584af0962008c0108411083648246948d351a424b34017847709ba118c42f886110ce23c447988ab10ae1ef440a843b08724cdc02c930d0c16013c9408d2304024bc4007826504ae0da41b38515258d21ce3a081690e92115c33f938b0e32))) (q (ReplayFast.packedGroup 6 0xc4e6d38dbd04d64a246ae4283a68e015c3c287830f0e32746508c93091e1fcc1d6885f080a0c0427983eb160a2bf43888caf09221c6c57b8cbd09922bd423a8caa82bb016402b87490e820bcc0ae816905060c4c653428382d2057402c82f300ae1d243a08283062632c2257c01523390a0e0b4815d00b20bcc3a4874105060c4e069831309361c9433a84ab8e32092a24dc0d309170bcc18f431389ca034c3c5878900ba004400b803b0082333c8ca84d10bca1412141d34700ae32fc5768c9c82bb01649a3928100ae1e143c1831302ba329c6fd8dad1a86380406984d70b2205a45a08cfd0d5a25242458df9128e21c447987e1014602fc9298cdc82bb01649a380570f0e05746588d4b1c6a36d41d681691c7a1e945858403027e379a0aec059268e05a4141849b1c9a36e41be815c89374d1c24d82838956353c6dc8ded075a100c14144ab8b2212ac1d68b19050635542018df289571e146df8d3d1b561e942018b968937164462e4407a5da0a221f5c4f10f8907a602b8139191d06160ec92b880f701b48c6405980f601646908d2500ae323c06a8253264d058e02b8139194d016602c807b1b8a36340b1825b1bbd058e02b813f194d01663c28163233601620aec7830f0e0eb41f5405982c607a403d80570e9a1d040ae8cb11b9e38f471a87a502a20e3c6f3805908022b0a0aec16303d201ec02b874d0e820614257815d197236740a8838f1bda10041b2884e82bb164409d815c83c7015c64e91a3163232e20c2c057197e0614726416383d201ec97f81e302c6365c6e78d4b00a21014063849b03b238d20b1c1e303b201ec02b81630e723282141c7850f061e1c57e8b050b221ab472641e380f607a497f81c300c6015c3c281e31962365c6e78e3d1a96014420280c7080e126c71a828300e213942f685f7101a23543f292f701450a0e6e78d4b018e018c3c6878b0f0a1e0c67481b50506062c05b89a9134a17b437985f324b1126e6a58e3d0386018c3c2878715be1e940518b9716161f7c0b088f1100e0792203cdcf1a96101402b8cb1060a36d420383ad00d2032434587e683c701ec0f4805703c6126c0b184ab0dda49dc649484f8f422b0a376d2ff0386018c3c28405018e1bb46d292e509ca17b42fb880d11aa1f9405192b925451bb606384050386018c3c280510dda136405187df11e2201c27285f70bd91bb602880c7080a070c031878509ca17b42fb880d11aa1f9405184d5263517de2f981ea8957172497f81c300c61e343c58785036a0a0c05b85ed0be217cc2a684ab1a7635549af8ccb00a2030405187e311c64ae4431929d1a9112ae0e18063080a031c2fb8cd10316240c25545f78386018c02884ab031633dc26c80a30fc64b2447184170c9a218c23144ab8f0a1e0c255416383d2058c93b80570f0a32fc64991a3197210143d28b9682c71e343c581b502c617dc3c6878b036a058c6aa8d4f0b22273c0ae814b19f117de20285f70dda33bc40dc18b0f4226a22fbc7851c9a33dc2c8818b133d058e02b8cbf1926058c65c449ba5fe015c6508d871a7e126c6ed86ed1baa49dc02881c300c61e1466b80bf01461f8c4718863050602dc2f8854d25724a7a141c06d0f1a1e243c1878724da0a720f1c07b03d20c1442781e310be0a0c03480c90d150a0e03d81e90f1a213c3c587890f0e0b540da85f71036078c03d92ff0f0a13942f685f10be60a0a2fbd2ff1b0634f466a8051080a062c2fb87ad1351217e02b87830f0e32fc64e8c930d5a0eb49be484f9b4e2bb46ed41e980f61e0c0f4806d05fa1e1c1508205002a213c053885f00ba21ca42fc01500ae37c2427c7890f1a1e0c03682fd0f0e0a74150820505b2217c427887380ae325c64d485f80ae3284427c0c9260507a603d81e9109e072c02b8cb1014e352c9298406909f07a40e581e903b2078a40dcd3b251a33423f9c78d0f120b5402b8c9d0fe632820f1c07b091e078c3768d9c83d301ec02b874d0e821e1c0f48cb11b9e36d41d6881b02a20e3c6f3805908022a6a40dc057102b32c46a59277080d1f9e3c2878715fa2c2c3c58e350ba2173457d8aff0927162430244079b6a373c3c687890f0e4eb20f4c1e9092604e43c2919b00ae101c65c44af80ae32840c28dd489271e148cd8db90b22057402b92d483d3139c03d92ff0386018c3c287830f0e07a46c18d871a760eb420280c712362c1457e84930b22028c6ce87df0bda23c42f98d9a83d301ec27392ff0f0a01440f185ed0be217cc14180cf03d20eb425792530bf6015c3c287830f0e324c65a8405160a2bf42488af7099232ac57a92b908e632ba257c07b00a2078c97f84e70f0a17c42f685f3050607a41d685fb00ae328469f8dd3095e1f9c201813f1b851f9e27387830f0e2c142488af7099213ec6e4870b15ea11fc23993a883d31e1427385ed0bf617cc2f892ff0f061e1c6d38d3d1b6e101406384af03d22c142488af7257213246d98db108e62bd2257c129154507a60e1806302c207a440688d50fca4d9c051428380a2070c031878d0f161e243c1878705aa06d42fb83ad04021f9c257881519960a9c06089fd0506124c97648158fe60eb43c6878b036a1e1c2028985026633e23f9c0570f0e324c9468c8a8fcf0eb43c38d3f19ae062c4ca898507ca04a44bd45f78386018c3c287831b4e) (q (ReplayFast.packedGroup 6 0x16c663d34100ed32fe36786c6997b004402e4cb98c2218ea64bc3fb07fa0f5464b4cb5807a0172658c2f706311c8e391879a995f18243154cab85d24aa2653c0b70a09329605b8318994317f40fd4c9d85ea4cba64dc3ad038605920d8c2c70361325e19991d298bb0bd462e4c9383b62cfa647c41308b9322e37f80b898bb076c3514c5b81c204ba62bc04d08991f860eb87e098ab079c03b8bdb8fae20225ecc98908a12d4e2798abc969f003422e4b47910212d25a0c38b07061d5259fc30323792ce630886c6966f01d407b8b258fde1f62591c6cb0d8d2c862778468963305a40b34b15818e063c0188b14962f0c9c1d84b15854e2642589d37703c92c361a4823683632c140d84b0789c614120d8c0cb03612c16390879a95ff008c2274afda38a08d257bd2e101ed2bb6457925c95bf14bc07c4abd86061c4a556c5c10f352a8e27885ea94531f0c41849fd899a023a169c4e508e10b3e1698797059d27ee11882090d8d27e602280cb0596276e0d4808a93af0c0c1fe49cf819e022a4e5c419089d272606784c9011d26be20c8450934b2084142499f8da20b524c8c0750fba0a124c7c1a903561e6a4c4c41f083a1d523f1c2cd0fc5123e0c6848e930f036428241b18a1606c428349858eee0e3a247c0df091d251e952845e82bf01840af48f9817e4ada47ac04b237123ce08791aa891f0b9c24748f180ca4cfa474c067244d238e033894691c3137c92548df80a64bc246dc061268523663c391d891af01849d848d580ae468a468c7852381016e027805a82cb018c0b2407980c201e2142c0650509059e031816682d7018c0b5445f80a6117a03ac06100e91266033849888bb014c22e446380a6118a230c05308c108fe028823e892f019c24b407780c201da144c06505111276033849c850f019414348cb91d2237a460c8e9118121064748840916b23a445a487d91ea21f2412c8f510491efe47187be912f238c44b47ef91c61fba457c8f1276521be47888d090ab23c4437483b90aa20ea416c8551059201642a8804914b22bc452488f915e223a441c8af1105200e4578802918b236446548c391b2230a440c8d9110121b646c886c916f236445b47c391f21f0a45ec8f9118922b647c88bc90a7214c456489b90a6226a42ec85310b922ae45588d691532354454489991aa2262406c8d510191ef647987bc90b323cc42c473591c21cd23e1c8db0e69003e3e1800e8f7f1efc00747bd8f7a003a3efc1bd0fbd25ee271932a92d701b48f2450d80da14324b3c06d23c5258e03691d692af03548cf44a780de129a049c0690125023e034808e8c7b1d5c31e435d8eb60d721afc75b06bd12a603784a8895b01bc25646c38f061b0a150c06d05410a660368298853701b414d429d80da0a724a7c06d23150a7e036829e87931e1c1e445458eb215122d5c7850b551b1e3c186c68b5b1e142d645af8f0a16ba2d4c7850b510236034808c811701a4045409180d2024231dc7570c75190e3ab86428c7f1d5c31f46418eae19022a5c7590a95151e3ac85468a871d642a145498eb21522362c7830d891b263c186c88d831e0c360435b8eb60d6a1b0c75b06c10d663ad8358879f1e1c1e743cb8f0e0f2a1e3c787078d252e035918282ff01ac0bf417d80d605f20c1c06b030516c63c285b083c712240f1494980ae4ba248dc75b2391242621091c2920700fc8d7487980ae32fa439c057197121c602b8cb490c7015c658485f80ae32ba428c0571955213e02b8ca49053015c650481b80ae327240ac05719351fde02b8c928fe7015c64547f180ae323a3f3c057194d1f9602b8cbc8fc70b2c3cd47e186064c0a3efc06301be06240b247c58c3a00923c4c8370e73236441441b1899a469a0d7c1b10f3206ba247c06503860eb424781648e3317f48dd46e78c6e113a2fbc6030a15123e14493330fed1026455885087d7096c1308ec484770fe402c41e990a621e20f1c78724e201620b4c8f10fe1016611d805882c7018406082ab006601d20aec06b03aa1a8a051c0e30049016602c934702ba34b49aa83eb1a56135420b816303d24d1c9408d271a3606fc1f58d2b00a6348c1738d25018e028c3f188e310c61f7c4788807080a0c0402b8c8f02d2080c125864503d6050422f84630ae234ba0b4cd2507d634ac0298301268e348c9408d1f054a4bf4135865f1a65058e0ae8059268e05a49aa415d83c6058c0ae41e382ba04e420483ad091e057402c934700ae1e343c287890f0e32840f186e715fa0c2c20089fb194a0b4410185f68dcf015c8db41e380ae1e1465f919b03c517de18086e6891f05740b484090272015c6588aed197d10260ae8059268e015c95f4313839602e2141c02308a5057602c93472502015c3c687890f0605741418ca71bf637146d6831316821ab406a805d007a00fc01d92ad05a24b4c67c896a862737146a180c7037a015c653934706ce1e0c18083eb081237e4029841701461f8c471886309ce1c4438a871b0c8a381422f8475241e37da141c15d00b24d1c02b881500b205741418313091e17da376c203046917de06a93471b4e36fc69e840524a634f43c6878b036a206c66a431380b2057414193470f060c0427380d50e221c6c189848f875a46743c587850f121e0c3c3803d00764ab40208cf909a226344c784911311) (ReplayFast.packedGroup 6 0x40141d988471082222c1b6839b121e0ffc2c485bb0b7a017c494892701e6144c259853487ff01a40358f23015a02940fd892d1fc6063c7cb813702264a044944371886e249405680af00d201ac1ff8137027a25141fa837121be058493a4371928a0ffc0a1813d026e10dc4928371120224540b083a525050dc649280ad07fe02bc1fa8143027a10dc86f926706e1251600c80ad07fe04bc2c4895112890ffe0568019025e25441ff89fa9a6b49c47d2818d1e6127ee3da892a91ff211441f43ff815a006409783ff1b8a10dc49280af00d201ac1fa805f120224540b0891907c63e5c791818f1fc604ec1d28ff680bf27ec02f884b87c20dc61f3893a80bf437c0b08765065201bc034805f00da01ac69a83b31f2e3fbc7918847109600c40c78841114a1ed47f18371125223fc09c82e50a2615ec73f8595127602f402d84d70ba648c24fdd0df02c227ec09d9286a4eb49d47f1528780d201ac1ce926093f701a403589fb1f394a0e034806b1fc23c840c78f94a50301a403585130af214cc4fdcfe9031e3ca21ffc0ad015e0ffc4fd49458f6625124fdc131026a10dc4fd927d8f6a24524fdc9fb21bf1ed448249fba4ce245a4a8c06f00d614842d748d78052016c9a088d6886f250421b494d925215e4496494383ea06d24a0c7b5122f1ea449d490f922e24541d0890e922f0e6c1cb8910886f02b44a08925015e10dc3cb83db07b20fd448b494180d201ac09d8135035d245e0378069002201b448b8937121a244c1f0839321b63da414082a912b627ec8384437924a10dc0fa89370f76254221bc019015a04bc8fc818700d201ac0d781b501e6042c09a81330b8a16e44a0894d122e250c48983950a2601bc034806d262620e44478535085e10d421b89531672256c2488f6f1da6437c14088da924b249448e52759f2e063c79152718312062c785526d831a3cda492c7af1249499e034839b24da499c937cf69031640c2936c06b1fee499e1f083e5124949867e88ffd031a3dc292ec2f90416092a92dc2f3243d1ca6023808e8aa31ca43978550842308441098754a4b337ec1ed808ca4af136420b864d08c549562548e110b6e388a928c06709ae22ba927c27723ca42c2925c1d3078605f206bc0d72473073405c522f8e4a0c6a915c1cf017148a6278846ea44f1c942718506a42b0bc415991f1840a0a628f2d1e51d92098485051e584ea096c1398eb0a3831ec48e051e38f6247663d48c02a3af470c8eb87ab0f5e2eba8ebcc870f722eca8e4cc3f0f5e2e128e1c7b10f5247063da8bb0a37b182c31551bba33e02e403591d2a373222c464489b91361f4a8dbc591092d1f7615387dca3570a9c69f47dd80ea1f7499e51a38d5a126256fc03715bd1bde35686f6a33f01b417d80b8a33747548d4918d8d9e1b0a3f6c4810a5e1fb402d518b85ea0ff23f6c7ed01f1460e0268024a21b07fc154933c9faf18647bdc7750ea93b1605580a90e21394616e81ff054a0a12726c4dd0c8e117a255c0b7015612aa725c1d101d204ba723c4ef08dd38062748e009c7b0cac1ec835a92cf0f0c4b34d6980e612ec6b4819486430334047431b864202a418d4e398b8a02240dc4e358c1218a2718c8ad116138be085835a9c5716ec3cd4e278b76150a711c5210b55387e071817c9c330bec1fe4e158bbe12a2705c51b0a85381e17e89629c0b1b2c3cd4e01884211aa6ffc8b5119111563c2879a8897112c00b84549bf7033c0474df9808e130c6fbc41b089937ce41d83409be30d746f6c7510c8112de44084b69bcf220425c4ddf8b6a146c2a24ddb8942348a6ecc32d23a5375644488b30c4e1cbc2984dd38a3615226e7c22b06bd373628c85469b931d3c31e863b009a10742264dc58a3215126e1c32b06b936fe22186409b7b0a441e64db98c221b026dbc5b902ee16aa6dac615004936ce08b85489b63185430980249b5b146c2d44dab862a4b126d3c3d30f3507de0fb81ef0171369608c835e9b4304342a24d9d81ea06526cbc8851b2b20b415747fd90861ff26c8c2910d8536360a781b29b0f0a441e34d839102228a6c0c327076d35f6102829a9af313948f94d738c161aca6b7c5130b3135a644088009ac3019c26c88ae9abb004c1184d598b6e16ba6aac41908d1343668686509aa7011c04643ef875a0fba6a7c355009208da650c0d91941352e0e780d90d1535260c780749a8f1d6c3ab82368813185c36043e985c2101498b840907d1350e06084b3006a01e269fc0c1096600d40af4d3d8b7e06e269dc02f08ee117c1f6805a9a7334e48868481220934e623b847b220d34d68028fd7031a3dea699c03b011934c617b871f09ce1c3a697c1d101d205f2696c6dd09a134ae2d1894a97b701d45ed81e69a5303bc196817c9a4f034c692c04100b9348e29085b30bba16a2690c0e3039206640be4d1f84660f6468dc233046a0cbc1ad4d198832344e2b08b2093230b94100899096731b3459c4d0782fa060407885a89a0302dc28347c58c3e1f1267ec6670cda1d5267cc5c30f3533de21284230ea933ce03282e724cd33be1ec8358880f019417383ad080d33a626581ab011927f64c4844c85930b244fe4ce58a26164a670c4b5110620e266ec32b06b11e263c482ac99af036c9974c9d81b6327266ac4190ab64652668c1d70171333e17a83189997))))) (q (q (q (ReplayFast.packedGroup 6 0x4ee26dcc6cd1b7103c60ea80f0a70719649c143b985f60ee2933c3d724cd38f60858e3c9a570754695494f85f2253a9eac6d70d961b549e293d50156024404793cb002e12b29eac6d70d961b549e2938709524f2c00b8092a78b4f149e8808ea7a713849c353d1802a005c9e7c29b016e12a29e6c4e109514f2e3cb8795279305dc9e3c5ab0ea6474a9e2c0a901560a6c01184a8a78713cc17e80b8a78313bc2aa8d54a77f05dc9cd4d959b2a233a9dec333071d4eee0988604a7730f441e343f58d0e0fd29dac2f3049d205e459881692d70f241e783d312d5276e06589da86eb0dd412653b3840609329d8c6110d9a18f29d7c32d07a20f229d6cc5b02b14eae0678090a75313cc0ed85ec847f080411f526d809204727f4c43523793ca6794926d1fd14e9e2dd8544a74b1db43b1876919014e8e5f98bf90dc62ffa5f9c6e90dca2fca9d0c7750c1e19d2537c6990d122fda4d8ca6f178203d44d847dd8d361a645f740f181e21f7259fc0c9167d34ce0648d32a73f081411a539d8b664e6e28d85aaa733075470f53958eaa26249c9c61b00494e3620c9194a6af1974966450d8416143282ad05504ba4d5a972c4eb0b4a17b24bac3d725c925a6367861d093e1b024b0c97512c2087c4b44975843608744ba53238b7e0f6c991538b8cf219d41c68773025d1c360eb83fc8e171c2c05b870ca70b0a4416853838e861cec3a4874f24064dfe179824aa6fb17140dc537b8b8215229bcc19b02fd4dde2898530a68b00c49a253758b4a05fa9b9c5ff0f354dc62fd85ee87730ee44b1536d846219029b5c06100ce3d3a9b4c52b0ea93ca60c781891e514d9e25f808ca6cb12f48cb93619bbe11329afc4831c114d6629680f88f8f1f1c3c0535784ae41a29aac18f017e01da9a9c031031a03e29a7c0f926931fbc3fa5345831e3152592c031017e2c929a1c74f0a914d061558078a67f05540dc533785024572999c89110760d1a767cecf1da212048944ecf88f611cc76747c78f8e14c28b9c8710f35459623c847f1dc545868b99161090a45928b9c481090645ca8b4c47708fa11ec8b4532f84424cae1a393279ec218b2773ceef08e63b9a991c6d70f354c7e01a82a702bd4c760f188628aa31544327531b8c1e18f2764cec91d61463e3ad918e91f31aa4353860f0c8119f603188f88cf319f43a18678a62b17046e2530f88f644da592c18f16493c9e7938fe7031a3cd2793c18f03123c9a73dc4a10d8139ae1ea83fa9cd3105c24b4e57843e4c4272ace551cd6394c0c58e689cab395472b818d1cf539560c781891ca94c36110862c964b01dc59280f8a60f1b5436584a8a5ff1b4c31d52fd8c12189a97dc6db0f3534ee2098d3aa0ab4154134909aa5f3094c12b8ec6a5ef37cc71a4ec984a63b2271cc3db1c714bd61e8879aa31f0f648c74e899d0e097c744501b84ca09dc80d52f385660c62978c5b90f3539be7e58e6f04ca3eda976c84b26254ba612e825720c94b9e017847711b54b9636d822b1bda0d62971c6db0c854b7e307867a8b631e4c2d852d9802a092296ac6bd0d7e19d2969c33325a30f4c1e452cf882611cc22e4547802e0074011917d0a8d4b36278846aa05f40bc12e9024a59702ac054871490ef130c410c41b094d1fe617180c125511f762d192068deb480c124400389321bd4455887680030eb4153800302ca000400487dc80071fe493f88210fb623c40018074a5930f548c752c78b2205aa962c1c705de4db23eec2dd0fb94b0e2148754a57f16948d4423f85ca08fa95cc4ed0d7210a425452b7918a228a95ac8bd1061188e418883b0f8623bc3118780a56313ec22752af8496006c05c419780e6065a956c51925571ddc3aa52a58a3a113a487c4330e5b182c313472b8e561cb44874e3d874e38f2951c4310d26189a950c51b0bfa180c2d58d211bbd4a7e0e6919ea53b10cc6ea529b8f2e1e540da81b30086023a703c6111672381c36052998d0a18243139297896a4a5644188b89bef18f431d804d1bed4a4e308828d0d854a463bb8566a51f0cc4083835ea51b22f4357489d87b61b7404482d4832f065c44e8534a50f087418582b0a507162c6ef5281808e024a93ed12f1db211dc89c52759d4e429c23b90a8a4e3424485586ad216549be30586291be737cc45d526780d201b436d822b05ad437e2168546a1471ab48515067843a18b2803c01b0491401610e8f3e9f4b01bc0368b3900d2007400886cf1f493fde21a87358e6a3fbe44785309fc71b4c3cd4fa38dfa1c9a7cacfa31f2a062c7844fa588a213427b0c8b7106d3cc619283429e4716ec2c28dc49cff1be445593169a8f3e7c0c58f0093f70aa41528f60929b3cf41539066928b182c314492d8ea20d7a494c60b05021ac2492c4910b252126037806b0b6a212248cc60b0502245624886b2921f14cc480c343109720ec44848498a3616ba02fc05f1081195632a8754908324dc3d7895e8b63351c16b4437918a21221ffc8b70c4d0fd610e8e3480bf017c492884b12320f8c48a405f80be49f21b8d26f1fed017e21b90df015a02bc1fa8371086e249400c812f014a01bc034806b00be27ec2908d230b6216d40fd855707fe04d4420926f0736245a420c06b200e3fdc1cd894c87ff01a4035836d9a6a49d202fc76506520064056812f00de01a403581611e46) (q (ReplayFast.packedGroup 6 0x1cc119844b20094b0e36a9454a52f1b4c9e75081896e1b5ca2b4fb18f2a37fc9e54a29864a28a49f74b99918618343778b989b6b190c31e84471b6937ce19283409b3b3d841a34d958a424a42607c78707aa05dc6ca44b7a83a12da50fc693121d2716192839304420d024cdc4b9252a18aa4ccc43500e622124b8c4b9252a1cb24b2c9c50f5e266a25bc4b728351dee0228092896f1dec50f84b726524fc4a2d93f10ef6287c25b8971181e26644b249bb844210d494b8fe8933312244b789e10f5e26843058221086a13847f484a91162008c00b841b117a08e4840879f0d5d25be4dd87af133125964b787af12c9303e50f91f6976b0e5c6f98fe892e325e43d78970943f16e41ea93c8896f12dc96b4a1b884e4b0a25bd3f128b612da2cfca3b0f5a28b225bd41101ea1dec9f8848928ba367425b87ad143e1e642d9859f23a60ccc50d8073288a31a250dc7ad181e286c1108837116e46f42198bb4943f4fc4a0884b70f5e3674244945d288201cca228885085e2d8225bcd9d09124fc43bd941101ea3ec43cc859f23a60c8c1998a1f00e651145728395068612dc41b4a1f982a287c1108837116e517c8de4fb19b3a12249f8941101ea061ca1d8fb100e65114442842f17e13ec660a822109c212a401180170836047411c8fb128bf10cc5dd4d9da7e25044244945d1b3a1ebc9f88a109b3b4fc451d488581ea12e443f88851116201429a8d9d0a1e056c2d5545d8f6a1ea490c8b7900e62e8ca22c221086a5112a2dd3cd26db008c00b936ca8b3183437786aea8af27ac3d789e4a8ab29dc3d78a52a79f29743d78a8ea78b01cc25c51c781b60c626ffd3c5238d36562d5873d0f351dee3bd941a959b088403982ae868b20ec1a24a1b943e1eb45668d951435287e50f8ad11b2b08841928344981f303c3d68c148ef74fc49e28d950ef637fc4d385b9238f0f540bb81b503ea50626ffd4190f5e16cc6ff89e08ef74fc49e791c7278a09f424492d728321dec2d98dff87aa05dc4a14d95a7e24f3c8e3827d091251546ca8b77175629945d08a110c1610d46b982211bfe18aa6cad3f128aa4f3c8e3827d0912510496b94110f5e28ec63d822100e636546b95455830e4fc49e791c704fa12243bd92d6a79f007c01093cea7a3220c25c51c7a7a2471c011936d8852106c9b651c78952471c1098205289f1134320543d808a02329f8d41b283a4b5c9f89419282250f43ab944f28a703d4a28d44323ef1ed48fb544fa8a25104a2987af289e2e82a29d44f18f551463da87a916f22e8ca27c435043e3fa4a26c8b9117620ec44787330689512e02294488e671ccc29a5449819e0232a23c763172551167f492950971510e4f087af134d51065bb87af18391dee3d487b528222de44d48ba3086a03d43058d73119222d444586270ef614daa1fc60f0d3e18f2a1ec5b31b4d50ee294817b0b5550e621a91dea86f1dcc33a54358f0e0ccc7eb5433884213a425453f18b7205dc9f8543186660fcc1e3542f8b8212f427085430a3a146c7084da78f0e369aa16c7730cfd50ae0828024a85317442c95427916a46f2a12c4e11c21028e03785430a8a106c0514db38b8211146d94d219a421812a11d4210f5e1ea45ca5421972e1ed4633541fa3da0edaa0ec4fb2831506e98593e38f5e4f8a985cb870f6a30fa96bd2d70f5e4c2aa0cd419173b1ecc3da87a917395066a0a87af282f1eec637541597661eb45cd5411a822504e3da924ea8232a643d78a64a81f23146b94ba98f6a2ea2a06c7730acd502e29a9409911e22e2a03c429083618eaa02c213040a18f2a01c5890acd2f8e2bc857b17c550063a787430acd4ffe0e880e902fd4ff6473883311120d0c3998532a7f7036c18f4bf58dca1bbc5fa53f98ae615f45de45258a4a1d529fbc5131ade47ac29851f78f5226a2636cb050c7530ee3d787b516a930c66c091f726212ec65d887af0f7630c25d8cb7d0f5a2e1a5c0cc3b0f5e2e025ccc45b0c9d1ace46588c90d651ede3db87b90f7631b23dbc7b70f5a1eac5cc47b797621edc5ce53f5911614d29f9c43323c12fee234867e97e72fcc5fd53f18b561cf43c28da6a7df0e4c79853ed888e4fae1168640a7d3072405c4c6d98da1ebc5cc53e78aee15e45f75333a66614da9f2cb8727c71ea45c253e18f522e8a9efc2fd0e4d4f76059817ca7b7038c08e53d98aee15e42b58bd283f707240fd53bf83a602e29c2c5770af229c29a2ca65249f1ea4533400389b2000a000c2e1000140be02a924e8dcf01343734bdb817e2f6a679c1c319e5101e0e18406a03702fc9a245b18f1e16c24fdd01b205d25364fd894c8ff301843fc529988624a629bac0c303cd0fbe17383ee962b0b7458a496b8ea225aa59fc069167d4d4e3689384a683037c9a952e980664d028b4c26125d145868b491609c0f1e5c70352c7838a4b1a950c5bb25414ab63ac92aca44f036c91340d785ea035a920c0db248135260188d4891e30b9c47848e989b223a2471c4d511c523860e388e091bf0ba446f48db8052236a1bac5b5277d08361068374a5cb0754972535583aa4dd2717c3d91c5d4a4e0189354a4b31b449494fa58b7a3e924ebc1db13ad33a606792589943073c65042c9819e0b22468c0cb19d1015e02b88d0a7af1e143c3818300421e0c0c080b51c22074c02c53b9865a) (ReplayFast.packedGroup 6 0x16fc39f83d50f3653446db4083a5ae27143da8dff138a506c041941907aa13ec3d49423118a2de2041c0831701188e3058622902f0c9440b4dffa3862712507c7b50f62283a5c1c7b10f6a2e0a4e2cdff23ae1e1ca0c85bf0e7e0f543cd94d106660cb46db91c928222714a11920d044251e48f3c4352881271651a8c1918be2bac5d58435138936de1998753283216fc1ea81771b6e16bc2f0806f23ce02a40fa929a938b2714425c84b26ed2d9660187af16c953c63d78b76a9df22dc31654ed980a532e3d78b66a8f3532c9bb4dffa9d20f54a0d8b8128464b5c462944097030f54a0c85bf02ee4db400a83c923a60beca3c8dfe82df0f540b78b8081071b540419418a9d71da43b58ad8a9d35064607c4fb23ad020e2df83d502ee303c1e491d30106177c2f0919ea9cf10cc34b9066a9cb144c28b8c2489eb13f427a80b8a9c7170c2a252b7a56e4612a70c6af256e165aa6fc7730eaa4e4e30c93928c471d9431154dd8c360092a2fc42d28bd536e21e8548a9b3013422794d7804608d29cac773272952fe45a8835068e0d040798731297e1522a6acb9507262b72a69c39f17294f2e9e588b0a94f0c943b588ca9bff529c6ff5409886a3fa4a049376a92b21543ea4625a92a22c2311c325072e1f0c39a862311ca0d043128780a9a31b5453e54cf909614d2a66d4091fd1532ea0491bc8f931f2445854c9892241faa63c49511521752a62c4912851530e043937ca98301bc05c49eb843e27aaa5fc42d0c5537fe2dc81771bfe16b2a5ec221261a52ee15794b9905a22ea40bc22124dd09ee40b827aa96f08f43284d6f9ade52d695b86aea967008c29553f78a6a50243964e358d0a38d24b7c2211be52316248843526ee4fdc446815b118a25bc8e954b199ee11c2a57d4090c59304621a8c108deb0c0437a54ad8c76013411854ab8eda52a62888734a94f37ec6a581b4a94b042c1af54a3816a1412a50c3df2771527e2919192a93b13ac9c3549b8a461d52a4cd24310c1525e8f48594a92b47a4a3e5493822a08bc1af5491808e06da70cd1d31c320f226c6c1551b19523e101867aa3cf0ff48f3548d89d612a2a45c42f23c1228e5a388a2a9130814a3454878c1e18faa42c6d3287d520e3698642a9032204446547f89224fdaa3ec513230951ae00a80230899516e0948570a7f315743aa4f7b8eae183c7bd53d9887e19029c2c3a1156530be1ce83a514792b86570857715912df61ca8ad494db30bc5be4a6994d229c45458577150129a653693850afa29a2536ca6d0af629ea617c57d16b12b4e569857b158d307e1d18be5872a51aa5c0c0ad28b528fe5408a55073628fa2b8cb8127b24fe42b84b81983e2e045f24c1f983e30bc2ba8bbea8f711a433c547980d6006c9b64be597ca15b46224571984a15c45e354778ebe1d943b08ae8a8eb0bc4066831ca8e70e94533547187920f2c036946f86720cec012546d80d601a40db546b873e2b02a12d42509a151a6178829aa48b49140f34fe38eae3f8aa33c44328cb106c25454638eae1e1c19c86150ea9518624884b4a8bf143c2a1545d8cf619dc2788468a8b702cc0ed91e6a8af1d5c36c8a7ca853145ca145455885218eaa22c787004a0ce49ca543b883612b29f8c04301154f5636b8da6a79f0e7c5d54a2785e61c9a051c0a3144d186e3ba861b0ea94f262e885cd18893e163a787451f094db68e983c905f60a6a994c5c3259304342a44f85848a19fa467c751078d201646788cd100a220c7c25189a3121e02961c5b50a36150c6ef92978836012c227528d8da6516a840c6d30c1e1a7c31d4fef96f201cc5094d9d9b3a46f2051d41d01453ec62c59418814712dc28d85b50b56506427084a90046005c2c580a29f0b01cc25c8195085a03cc2a44dd586660fc41e348c1919223043284d738b6a146c02680490a913296369936c986b1c140fb4c1b86660f3a608cc110e593056219890f18233fbc45c4c098a2231025c5c7b317031ed42b78b8a96eb10d49fb4a7f849219fa53ec787259129ce60287ad17c912de25b8a2792ca5062506cc7b0f5e2e824f3c04d08a1275621a8dd493771ed45bc4999831a12e24bcc0ab194925ce065808a92cb13ec9e948858e6e1cec33a44b7910a2e0425b86d70daa3ec4442896512e612dc442848912f2182c4cc8221137601cc4cd843117921ebc5ac49bb8daa30243d78b6a93331b5c51387af140925e63698c350f5e2dfa4b9c4b70dae1b547d888850da64f5424489e714e629fc4b98a8314fa01cc305844b14d210c425c8f8510f61e7c946496f84fa35ca442c4b70daa1b5c2448fb112de4ca436a8795152a25e4442899918361ebc5ba48858daa1b4c3ca8c1100e622142178bea92f31b5c506496f891225e4840896f137612dc36b86d51f621b4c60a89d50f5e2682480c9010a6d30564b78979210212dc3698795091201cc442842f182a1ebc5b04c15896e1e544bc908112de12240398885085e1b4c5f8496f896e1b5c36a8fb112de25e484084b70daa1b4c60a92c304424a5c21993c8a79714443e153c98f5e1b545ab52c38f5e2dc260ac6d50da63054110945f252f03d4a2691bca10312dc84087a90f5e1b5c5085081896e1b5c50986d70f6a28ea802c015264125e684084b70dae1b547d893d5252e4b0c9a284350daa1b4c36b87af12f2))) (q (ReplayFast.packedGroup 6 0x4c441928aaa85172b4c2be828a9bf31d5c6fc87570a4a527a0c2c16d0309532676a90f704ba42b20c2c6d30eae0614a0c94c907b24a8c3a694932a6953263698081030a5064a64856924ee07d4a9a80450c821844aa5954f008613e4a8e81d90be1553e2df86d30eae1e142ef92a3034613eca9a8017008a12a4320874f0b5d552e2df8e1495230e7c54854c9a832061404090810da61d5caa586410c0e1d2430986150c224a8c14f81a32a9e532427d87a90f5e55465bb8b9516ce29945848ba5170a10bc19387670a261cd2a64c4fb12ca532451d8a99187e301460e923b043610bc82f54c9a5ae508ca0887b514262de4a7f821b299137fe9d28dfeaa9f1d3c2df85ab0b5e177caa6c4fb0951552ea0c8185008a54d627d8dfaaa0b0f64aa552bd86061c5291dd535147548165aa83e115e53bae30886d31b721b1c10295309bf30cac9554863894a36e20c2c081210249dc369875705460f6c0448185283216fc95187830e921e1432084ad057a0b0c902886300b2206c414887907ee49ec16e91990d5a0d8c40a885f0402237c95e8284981311d47754ac7a91a16ba562d4e5181230a20c2c08907b6020484092770da61d5c309864104560af499394190b7e4a8c3c2881b030a213ca3993d3240a218c43c86ad0f522a4a0c2c74b0b7e07d40a1860524760614215417182e216aa145cac5158e15e45644081810205b63698757020b1e1c1ea95048103011c03486d30eae0a2ca1f869f283216fc4e483db0102089416187e31bf21c9c41784410e0a009405c81f7020a05b26fccdf900d21b4c3ab808105861f8c39387e100b1552e8c995292a95546e3ba95190ea953cea79951aaa97040c1ad4a9d87c62a72aa4c02b00b5551e533931116152fe63468bf8aa8b1064a94554396160a045d64cf381be33caaa0d377283530c610d8c30a2d31b4c14f95311b712be657c8e9922d2414aa9fca85279f0e7c5c84a93a79e2a4aa9ec3a50746295aa9dc3a3074a2952a9cc21b262154de0768754aa6b32141408b5485170a2c4e445258eee1492a99c63d0ea20d62a98c6c70e020a62a97c63d0ea2184c30a835f2a5b040c0124a15942e15e450a552b8c221b1c9a6863caa530cbc1988024aa330cd4a945205a40a1e6a4e4c047139128b650c8a2d0aee2892a33c52128612be6a8c8af885170a2c6fc932709c2519aa94c3370049549e2728504aa4b4404770825d2171548e180824a85171d5c36983db051618dc16194192a434a8c3939205a40a0162a8ec15908ab04a41d4428b81120f6c36987572a120a2c6fc841b0b861154256551b96120f9c5604c418b9e3102a83d0ad20ea095c76a416d82da06ca145c3db0da60a2c16892770eae4c74a82428b87b61b4c3ab828b016a49e4a8d428b81020f6c023927700d254742e18441021a547c1458fb19f621512145c10d22fa14e414580b903da541c0ac551fa51e0d7c1978024aa3b5424023808907b61b4c3ab844d00460a8417d951b80b25412a04cb4d0dde2d2252dd40914b554261ed86d30eae5422a8cc26904a63a9aa8bc11906c154561d49140a8e751cc1d19513873e2ecaa88ced721f20974858550f974e1a3c5b4550d8b8645f401281050a89542e0dc81b703da481aa84c7832a0929b6534839f14d9541e09283a8aa0b1e6ca81c5bf283153d6a7a8b84aa0330142178c3ea9ff2da45bc842f170d2a0e5989311150553f60858360a9f71d4c1c74aa187c60f945504ae195c22b52536ca6d16ce2e142bb8b9a94db29b42bd857916bd53e65d98b690af62e1a588c57b162153de89190f7080a40da200c401080640b257cd09722d23afa559caf907ce2acaa7ac39f150153ce1f283e31555457656b8b3122ba2e1a8f2d1e504f209d41318ea481cb03940738754a9d71b44a68c7830f3553063af94eaa67f170c99f8544a8f307cc02e4c97992e425c1328ebe829306d40a481b6a8e751cc54c54578b8a34b2a18c5b90b514c9e9939418a8130e7c1d18b9a94b72a2c1d28a5a880f080420353c78a5216aa9c2c39f175d312e3b08c4a992f097c13b8ea6948f30bc5234abd87b6184436882910d862af40bb85b9278e0f2c18181db192d2af6a2b86110da20a4436186c709da0f6c3ab84a70836109c31d8abd270a1c743808da705aa069438683caa70b1edc993c75717cb1b441ed87832545291e5f28a4707322992951c5bf0f3546ee40c8806957b0a441ed86d10f060ccca188fd7078e0fc455e91bb0e3a020416a4c2f874630ba94dc5bf03ea1404085835f0372011404751c996d215d45c94c23a70a0e5c51f4bd1984615ec2b78bd098472f0c2ba8c229fef2d642ba8b7a9c2b07d43024ba98ee619da5b7d32706812bc63d88af09563182c95143759c9606ca0b7c7b11751020e04194190b7e2ac45b7808323f2020c3ac941923ae53441ba8ab103ea50642df860502de47ba1bad41907aa146c0bb936d00460dd26ffc76718910dd62df83751c2a16ba6dbc7af15e52ed63d78a98970302a405383fc96df1d4c6d04ab1a832162c0414a3d883211b2504c4f90a0246ea4e2c60b0d5d231627694c08c47239c3c04083a5ae020c199832d0e7e0c8c4e2860b28361ed48e194d1118a28f450485130c4627bc5588221281128265048ab716de08845da4a3d94b228f452985130eca3fda462c7872832) (q (ReplayFast.packedGroup 6 0x1a7c10385692a0602043ab8d5d046252b400d820328322b4c3c68c3528ba1d1408693a683ef1e2484086d3287e540c040910707b2506484086d3287e0134307869f0eae338427d92a3089a37dc417922d00b2007420c81f707ee0c0c9d0521186563f5a883d41d24211e26a0e878907b21b4c3ab941925461d3494d4789a83213ec3ab86d30102540c1038569283252a4569947919c24e748838788a953506427d94790eae1b4ca0c8ce1040e540c040950129521e22a80d4790eae1b4ca0c8ce1040e15a4a8180812a02441c636c1f50eae1b4c670861118d95406a3c87570da650646709555220d51e610387a92a021ed48fc91c8a73b1b4c308956f1092377c705804b034211049ce85e128f154063d4820729ff1ed4a7c54a98eae1b4c67085690c2255540fa8c6da9523bac6fb8c6d0e360424acf54a98eae1b4c670956318da5562a3cd50d1af20a4c9e3c7010d854e5614082ac95a733849518ad30e96389a955c5dd20d206743024ff79fee15bc2bd8b5aa0d317747114c6d8c0a16940d74ad38e9648b42a29479028e213a3d1c6d30eae31b2103d41909f6081c84087570da65064670950301021e8c1ec92a3245a51e430188708f471b4c103943f210250649088893040e1a7c30790810da650fc9088441009a08c410187571aba52b400d80812a0650643d1878d186a51743ba83a919c25644946821709f2483ca3d871f15a61e2496b94230f6a2de464b849122792b4e21687a925ae508ca0887af15a62ddc5a38836986b14649ca47a399c24a8c3a0882f245a30d433b4207a83213ec10387570da6506467095030f460f64951878527a641a4425c059243655d49448d648f471d5c369941919c2081c42587a30f132ecc51d8a9916aa48ec185821b0f1254e23d1c7b52a1e1e8a425d4190102212c95583d902324ad60fa8d3ca557506410387570da633843d49107a4164b5ca0887af174a2c2430686ef1bff0a04a9c92b50d61212eace884b2832081c36987570f0a4a8c1ec928d1a4633843d48dff25ae5044a0d87af174a2c245c8860d064e52a26b2cd651051212eace86d32832081c9e9875719c2540c3d4884b07b24a8c8348059045e486caba805d2a4218dc42850698da61d5c95187490c823384ac9955b254533863c383d52545081ea0c84fb040e5064ab78893821a4a0a103d41909f6081ca0c86d30eae1e0c95183d907aa540cab4889329fe1ed4a804893aad61844369906924223bac31d8e010d02224c5d98a3b180a3204185910519c2441a834c6410c7a1a042f58893176628ec6028c8115320c2c10d906b20d233862c488ef88b6313a449c7b50f472e9c9e387610ebb20ec4778780840f506427d8ce1283255bc36987570f064a8c1ec83d50f524aac10387af0aa32d9c3478ba4840f146c3c187571ae608c48e2875d0c221b4c9a686c30dc2081c10b94110f5e2d9c5d28b092b424c443d183e7106e20c456088c311261542955c8490c221e0c3ab86410c7a11042248681241650443d78b67174a2c24ac68767262220dc41888c3112656843d087a307ce2b04a8c8551a5562e4422d8550ab434c44418884311ee4b8458b815b04fa4e7436185c90dc21e9aacfd34d0d8555be36987570f064a8c1ec83d50c2255bc320863d2ac2566638d8db899c31844a0c86d32b32190427d94190da61d5c3c192a307aa3bac10b8ce12b3b1ea43d7959b970a2d9c2178b7699c312241ec83d50f5250443d78b0919c22ddaaccd41909f65662425d4110f5e28445c28b092b1a212c5ca5599885a506436987570f064a8c1ec83d52422556424494110f521ebc5848a1116ee5634670cce12621565e220851d0a912d1e2488b46ab2b1bf43615593aaea01643cd55918c221b4ca1f869f0dfa3bac361894f1751563e7759558a9a31d5c36994d0ab1b086c53255578da6555aab1c6112ab23d76369864100963d72aadd20f2b153d564a690d31eaa0aac82e506180de558a7b2c1db07913d76369955b289d3d067a090d71eca0aa48354f419e820a941558f5c9e833d04153906093db0f941f189ecab1720a46b28058ab1313942f75547814a02bc18c4ba98cf22ea448453c794ce284c10d954682eb05d49e3558785e20a72955c521255551ee5d4947aa6771e6c99d81b4ab0b3294254557b8da655eaac1c2f105ee1b0aac0c6110da650fc37e92150d8555a63c186d30eae1e6c30886d307aa0f64ab495590c7a329438e944f0d860054abfc2f1053155f614083b0aaf74204908943eaaab55bcaaa5479808251e2aaad56b2aaa5562abcd0751ee20aac87b552b8c2218f4a959577809a18ea7d1c6d30d3e3e8a908c04d24221132abad21b199d55ce9658cb0aae3081414f556f9dd655acaaa54ad8ea2081ca56556d865a0d6aab5c6ff09c236e2653c0a9194d55a690a86d30c223bac361871d1bed559e0e99206a947029ca514d5d803e357288ad0c71de6097488a5565884e14aa916c1b5037201ac92480e3245a012c02c956388360092ab0c41b2abf1384253555d895a184caadc41b0c8155666dc86d30c2254c4aabc0150046513aaaacca5094d5406a808c1caaa71ab4142484b90964c42924c023003e1e149039249016a387670e8058aa9f109c253554b808a37ea0c2c10d293d02060c2810d283206142e18081293f162c2a54ad38682) (ReplayFast.packedGroup 6 0xf9c19483b0924b145c4924fe18c2e5542638d5e118e206347f055e58b861522af1c6fd081140260de81c1037e4022af0c18f18e13c760c781891e39577e890864b214953ee3ad835b0f1a1d52581c74529f52aee5d38b0307ce2aeaaeec2ff0491576e17e82a086d71dbc11e836aa2ef138c23750cba2ee576c86590f904a642c2aedd5db04d6096484b55dba0ca097c8295177a2ee09d4137826320a145de865825504ce4282865d06d20b2096c83b4fe58b82152a7d5c4310c4d3e8606c86049e673ccc864916f0c9a45da799cf33217e191c8654f338c9619248b84f259e4a06340c48f329e4b3c940c78fe49e5f3cbc7874f219e423c0a7ced195002e01727cdcf131f3a062c7d54f939f32062c7d34f2f9f52062c7cd4f219f26062c7d04c719e5e06247904a6f98e229baaecc01300b9290e10d821d151927c6aec8a43043627c2aecc21f043a278a638c68d0d2a1a646384a6f94de575e600869718f129be34d8a6e997b035465e5007a00e02e2aeac25d1ea500b6016805a8e230c0c38855d3803a113aae8c02900e9573e1088298ab9b13ac41055cb8b1e05faae4c41f089d571e2c58604ab8b19643aa55c3882e135422f55c18052016aadfc0ed025d51962709464ab77004cadd55bd86520ecaad7c6332b5d56ee010844eab73008c010833d13110be601f823704621b6c31d420b84160be412455b789d210842385383a706496c32055b588365232ab6c6cd2ad956ce26f86faab630c04127428381ea3cc211cc04d050608e2ad7c04d047156b6a94802501fe0d6aad5c3d106bd56a61ac87970c79569e3a785ab0b5e10a4a4655a589d6129a908c75b2421568e2ea816724e6229aad0c4e10dfe1b02acfc7990a8956760269060a3db47b42ca559b8b223faaacac64d0c9244da524ca49072a0e7c5614a4994ce0e645244039839205f2007c4150072003a3d1d203049917ae33285ea86ff00ac06f81890186059c3d1805a841b083423894b100460dfc12652cf89b64b3a345c1db0d15564e26a841708b9332e06f81bd02cd0a7624084b31995084e14e829904261b02ac8c5f503824dd2ac7c0e926a91fb601587ecab1b104c239852f087155ee06a85fb2a4d55be06784e1097e023400b84a6aadb1844361539b8b6a4e6a435c88910d555ae30b8d909b43170c6d05569864e1f0aab1ce310ca50dae19483e106d5361e1e98d86aab7364414888ce9b231b446c85559846e08d4aaac3d706560e9c1ad43ef83860fbaaa8c6cb2b29515e0449456a9fb0f64a7e549387b2524a9f6c6dd27d936fe36c8dbe967f076c59f535387a64d4a974c0c125d1352605f8d48a0d316cc83441758b7205d2a4dc6db293554e61e8956c9c1716d470552498f0e49221f4c1bf07d1548644688b720cd543e39286a6aa1b044ca3c550987ae1e6aa82c04b0899534606c9302a8f3162c9d3542f816602d43884ee58d86253c33f4c0980d201bc2684a5980d601bc2d74a41a2c23b946048ef8873754642924397873629641cb8ab687370e841cd8a4081930324047542b8c26110431d539d82a606e2964d1070f5e4a6e6278c050ada30fa883d1071709100620090ff081640f2000c0c10001498e321863d0c261132611cc23147d45ce931805895c32e9c3068bac8f4749cc3e6466f871e04941fd428b8cde1d520fbc5130a6905b6270850482930a2c5704081810207dc0a4939d02da0f6c11586d305b21714a68831505ae1c94a3c414983ee02048b985c3273a110c0a487a30e964b223d1c3db08864a6c112822d28ae01bc2e187a30e9e184ca1585488293170c22184fb28ae0f6c55e80a3285e4b940a455018a36147c903539d82da45cc2e181f707b602043698757273a5062a54c4ad00b1526e30a82250c7951e6a0282a0a88b1bf438282a0a79307249034c51866e481a620d3c918823142902d205176550fe85282571d9945cea0e81f707b6020436987572a0605b48b9939d83ea4a8c69e81b526761e0c3c280fd2ace02d499cd38700b145ce04081f707b6540c0b69339288a089436987570b1a15c4a1f939d05aa240c8b9539da42a4e72a22d50303ee0f6c04086d30eae50640fa85890c0a179499d543faa1207da99cc6d305ae4a6c99c863d280a184461a53398da60b5c03687570c5e555c99c879aa74b1854aab539d85aa329c150529b8da60b5c16c8641062a185430882a0a51b1ddca4d4c4ba74a312a61ac2d705b20c5415041f783ee540c04086d30eae50646708551821a07d42c58605035e03c42a241f783ee0e442a88c350da650fc840804d0c1e1a7c1c88757148e55ec6ae94ad04621dd4122843f00360e3c33d867728ba04b42af8705288a0fea8bcc22f2a0915460fb83910aa230d6a0c83d90da61d5c951874d1c5d15460fb9473148e154461a94f502521ebc883cb670ada2e4261ad53b0af621b61d283a314a11546a0c84fb0eae1b4ca0c8ce103ee51cca818081186a4a3463694f515261ebc5d2855110da1834691955098db1ea4a394c358eae1b4c67086112b1e55546fb86810f5253d463685890f5e21b2569c39f14e921b65b38ba52b362e448f0888d10da45e2529c3a314a51e26a698a88840f0e8c52c41f7aa061b4c10385690f124204a1f804d03ee2b4c1ec822702321514a36917c95a71e2484081f708821b4ca1f804d0c1e)))) (q (q (ReplayFast.packedGroup 6 0x50ca7a2c75b0752291c6f74f2f8046005c2d84ec9862a0c5c02e80170022204409391949d63011c34d46f785d21bda74cce9920ee42c412b8ed69d333ac413282591d313ac682982711d4d3a26744905904f23a52744c26d04de3ac21e6c3cd03a60f1a72dc1f10c0939667448ec91cb6097c72c4ec984ca09dc7a24e899ece57547334c97a3ca325ca88459d83aa16740c049fb93f63a247494e87a95a08ca742c157126139be12c82651d4139b6736901104ca3a12736c27104b23a1a604ce6f181239e412e8fbe98133edc12f8e6c92633b246048f2f12623b246048f2f1d2d3e6e0ec8d78953b0f9454e4ad795ae2cc41f08b869e3f2cd456d83e1172500ce019818b17b53026764826b04e20964752493184be3a52495c6cb2b061c04393459b9bee112a260c4c10b365732493c9411081242e08c8926920b2414485492787b2170ca364921874e370a299c5110ade14ca48ec6d91811241648289311256249c48e828100de01a4036806b00e63d6c78f849102c22482794cf291f3530262e08443181152d6008801b046d4646034806d133d164e24894b50b253ede13282771f6d3ebe15482a71f5d3f7636e91909f3f092433b4f918e8e1d4433a44bb80e612ea6a3cd471f213cae7958fdd031a3e7a797c26504ee09c48284f2d831a3cb2793cf271e5d3d56034806d1ea958462d985ae9d473a8c3568eb2ac1f062c0f3560d8a7e1142b05c06d00d60f4c1e54dd980da01ac1e88dd89b6b1b646da55a98e861d1cad456098db218ea9a1c5c108864d0c6df53bf87a60adc17a93bf23a5581e036806f16714fae36d844927d5581614883d326a6547616b80cd0119534630a82251b7d07b62b981eca97304a45235453886a1cb2a1bc2b725654f9e15894b90c554f3e648840b193d4a563d48b929a8b0e8c9e74c45818a016a1d0c3a128312e2e58d867693a31c946af43a187421d64a0d489b843e30ca1d0c3a103da07d4a2943a18eb650420f6c56901e61d6c1d0815903da0ea43ad8129150a1ed452b41ed8ad203cc1d081590eb60ea409481ed2c0a1ed44e841ed8252226c0f685790f762e420f6c0f30252226c29781ed0eae2e2c10f8d4497171e4c3c881b900e21d5c5c58c45099213ec3548e16988b1d5c6228d45988e1ed45c64c45977a2db43da8c0a977b12ec94a862c97172e2c6224a798e620d0244dc89b0ad203cc1d081590eb611543ac8570913715a41d087910eae1d643ad86051a8a29e45de889b232a34640118017046e32542408d6a913715a407983a102b217cc44d87570e761cdc3ad86a90d4a1c6c33f837d075135162b480f3074205643ad845491370e840f68d51197638a401580c308f6016c44d857e9843030c02d43a198420e840f6852f241e351470b852f01e61e443ab87930f1e1d6c93b94370d5206e490787251ad6534466f4961831e2582610cc21027e3502610c1ed027e4f9c6f74a798eae1d643ad8c21043e29e29f3d3e7042e03cc3c887570f261e3c3ad92770d5206e409f951d19b153460c794d0aa3b063c39294d185b22582a1bc75b0eae00fc11b820504661e4c3c7927712060b52a12d26911294f9e06a9289027e358a615c7250d5129ee3ab87590eb630ac10f8a7a87db0fb4ac953c7897e033c2708506a00f182470ad23d0c4d31e63eb9292947f070480d43a18eb21d6c51f812907423092611c4c9089514262f98508980315fc3d9858096fb033c2648d528aef1d5c2bb89d294eb03d453a49d18eb6274251fcc2316fa28fa5e9c1f10bca18125e7c73b0f1e4f1a5e0c7590eb62f1c53880f5136529ae3da8ff687431d647fb875b14d60e842bd8a7894d71d643ad8ff7074229aa4e8ca850eb2309407a89c6937f1d6c3ac8a690eae28b41108c3327ce31a24a8c7910eae1cec3ac878f00da004400e806900de029405889510d8e1144a1285048d371d5c3ac89ae8aef1d5c3ac89bf0af227420f9c7af189d07b60f6852f178107b60f681f30eae15dc623869717a515de3ab857b0d2a2f3a0f9c7592c0e30920f6c5690aee1a045e086870d2a1a5c34880f30e761cdc3c7875b14e224fc5fb8c0101ea26cc34d81ed03e62f84a1b87270cee119c58d4be18e0a534234dc7910f261d6c0dc92772a3915de5e080f30eae1e4c3ac875b17c215ec2bb84850d362a346348c7901ea274c0fa8d3d24ee13ec2258ca897c31d5c5f78bc10af21a3434c90070ac215a43c887570eb21d6c5f08e151361401e340856901e61e443ab873b0e6e1e4c3ac875b0e7a159c0ec8be117d226c45f681290bc619d433d81f503721c14067900697831d5c3ac960918661a745e056098eb21a5434b8bc6ac0f1d5c3ac86951841563601b958cac0b1d643ad8b7b14ae03d44ce54e189225382b01c6d10c2e1b0aa5bc76f296d5806ad893b50e4d33e63ac83db19f157fe10f8395064a49baafec55512112bfe00a8afeabf7010c04955f98db618f2afbc5c10886150a1cdc39b004957d627984eb08113d960ea8f64a1431484aa74ec9a1423b2474f50a1a142097412b906ca143416413490a094470c4451155f3809e031416e8494abe31d643c285b50f3557be2d985bf02fd57b63ca879905a9032601d80c885730ae418d55eb9c3a106c02c55e9826a37123e4c5130c1610d431384910f91579e79185bb0b0a57860258542aaa3) (q (ReplayFast.packedGroup 6 0xd8c3ad8a47075207743c887931a0605240dc872502be219c7a24149823e0d8c00183cc823f047c13d80030e761cdc18a87250e3e052433a925b049e05041be8cbb192a09bc65141498ab6174c82c8df4823f09ec0ee856b0ae6052438f8725023e1cec18a8a81024a249c6348811271612aa0a4c75928b605222e9d195002e46ba13dc1dd000609ec64c813f000632640a08d990eb63624099857319fe07b60f68a5a84f7000c13d85779bea04940948c690ad613e43ac858c8ad7000c6fa812518d204a444d8cb284f71d6c0998141027e09ec6888d03148e0494094889b18d109ee0ee8133028215cc09f80030eb60c5413d8a5b0eb61eb4a3941ed8eb21d6c1d081ed0ad653d213dc27b1bd115ce3c8860509f20764634427b83ba1e443c98307054615cc6b1932d056606e466c8da9017e063c6a48031132215dc3ec92ef047e1a1c13d8944896f005c23543cda4ee37d2001c3cd02861d6c1e683a9000604941be812918d2226c12b8d98879b0f3400182710e4a37ba1e6c26d00050736026845280070f344d882b30dae380c001400d817a235a001c7570eb626c4a5a83cd00060c54545800d039a1c7c67a84df1a9633b20e6ca8b001a026408f800313620f341598f2f054629ec46b88db0962061c25b871f1942073471d84df1c65073626c84b31c3500361e689b105663cbc3ab875b296a000c3c8873b0e7a0c5c18a86d7001a1c9438f8cf10d86073467384e11c22174c0e481cf0b55174e39d873710222c6c33a8d92839b1c7c67a82b30dae1cec361872519e2334c3ab875b296a1cdc18a86ad039a204433a925b1b25073667a87910e7a07240e681cf198a16ac66d8ced0f4a1644630400d854602f446b83cd13620acc79787570eb652d4027873b062a1b5c258800d19a6337c392871f00ca00bc67886c319ea4f341748ce7082a016c3e59269115e39340dd881119c5003625883cd13620acc7978003023e0a8c38b8a7b096e2eec2598daf0e3e386c35682e900520184027805b11b61f2c0c3881910aa21bc4578ca1050a1bdc709800d0ba623a25ddc7590eb61c9471b88db030e49b44338d0e896f1e443ac875b0e7a12dc0c388da94f70acc39d86d70e3e1b0a25bc4a9291a12b405a84b702fa16aa4d8c3cd00061e4c18b83150dae0a8c16b8ccd00da02f454588d714f635ac2598d7109c20c4a4a3c0430239219e3ab87590eb62f0434a89b0879b251c16182b71ab601a4001873b062a0c1c36b82a313a21c7c53d815f0d8635fc17483cd1ada137443343cd85860adc6ad80690f221cfc3c9873d0799251e16182b71ab601a400187910e761cfc3c9873d062a0c1c36b82a3012e02644e8871f02be1b0c6bf894710ce0f3627188111f6e352c06b81c9079a35c42d48d771ace4e5c68e48679ad61c7c6bf8d7b0e761cdc38b8d6d0cea104c72686471b462184433824b257622ac6a581fd267a1be46bb83ab0f4a49346b349478eae1d646114003862a000c06180bd1a6e4cb4664423780960472001ca7b0e4a057c38f873b0e6e0c5436b8717128e191433b867509c631a427187910eae1cec39f87930eb62f0c23489090046005c3609321046e35fc6b58d7100060adc1508ccd09a23d941f984b31aee359c3d28bba97872f0c0969318978735ac001812d0415000e6bf87570e761e4c3ac82d71ab61b0c1748fb71ae210543568beb178610d400149478e4a057c38f8757062a251c92d824b1af635fc01191991ada191c706494794f61c940af871f062a368c99682b31e5e46646c98e171e8a393c6cf8dbb1c520d8c20984dd11be19344a34d938eae364c706cbf70d2a2fa26d1cd7b04ca355a53dc7570eb229ec2254c698eae1e4c3ad83170dae36ac9c48069296a0b5a53dc72502be1b5c15184b10992380c15988d71999047e08f8a7b003236ac3ac84f90246163253dca7b02422a02545c72502bd2a063ad83a9148e37a253dc12300320c5c18a889b023e02e244dc75909f215c22b9c3a10eb21d6c44d8a7b0ad615cc5404a7b91361d6c5458a7a91371d5c44d8a7b0ade087c634489b8eae1d642b585731135364e6c986490c9638b26c9cda30c8e364a6fac75b0752291c6514a8b8ade2a2a0afd01102be37d470b8e0908f211f47078141195137d60af90111bea1d5c3ac83170dae112c27b84c91c0604949c44e038eae1e4c3ac82d71e5e279a6fac75b0752291c7a28de31bc211f49078ca282bf404439d87370eb60c5438f815f0752291c6f0869b234200547cf415f9c063b24808815f05863ac46b582711951057e764901102be32a4094938c82bf0c54493881109c64044096938d121211a466f8e0d1bea057c7974df5862a249c271831719a1057e1598e03090a0c5449388110e3e4044151815f1c3604b49c6415f805202f40278927102206ec3ab875909b237d40af84b1089609c46b54df585de37d466a8dfc9c073b2480887570e761e4c3ac83150dae0a8c70b8cbb1e8a112c34d8eb10e3e013c25884bd002a0044013804d19e2393c71b86c110220b5c05e84d9054206ec0af83f305de380a808d011090611dc7148f450902390418a905989c6156c0928469003a2042808d01119763b24714847302823902808c75b08ea40441d48a471bc63b24651501188fe11d48088cad02823882808c927062a04944084fb7897e) (ReplayFast.packedGroup 6 0x3ac076800501d23bf40e1806301420ae4781805103c2125400c812b09a602e41698f150d460354783825d1ca50b4e6618cc109b63c3c67e92cc83c3006409580bb260500160748efd03860f7c15c8f0301d6028406e8019003e04ac78c8005017602e427184e509c23c3c78a8f110c9a1e942c882d30a9e3c4c0f088d310ea56cc47182df8d560e1c78241e189ca3c542708f110b22026493f88a902ce175c0f0813d1dfd0b4e92b8d0f11c1001678c83ef024603a477e80630142070c15c8f0300a219a498b88ab246600840028f1505a6193429242d38f4a0f7c15c8f0301d603a4050801f2b661aac1c38f05047e0d8c16f400585723c0c334802105a63c3c0028f0904aa2a9c1308f011e0e240c729400585723c0c326805101d23bf403180a103864aa43e792a7027e27dc0028e528cd3137c26e84d91e2a3c3c78885612b6d0fbe78c82b91e06014407480210c8a19a43a187730eea0b7c1f784dd0a4b465478743ef8d56191478c8efd03860f7c03180a10042004c00f9317092a22ac93f880d0df61e9478a83ef09d657d436487970da251c414c43ef8386037400c812b017217c42f7858f0be607e40b58eff07c607aa16fc0e91dfa070c1ef82b91e06014403180eb01420374010801f070e3c1410083ad05be0fbc1b288f105123c2415186ad027e3c447298525092a49fc12e816b1e0e163c4bc8e108cd33c640748efd03860f7c15c8f0300a2018c07680eb014203740108013003e330c66087550c2e183c1c38f05079e08041d683ef11e20a2415186ad1e22149424a927f02d608d42c78f01237e087478a87a51689149601084df09ba3c546898f0e87df018c05080dd103e4aec93f934b02d6137426c858f1e1e4754788438785424b4414d42df83860f7c028806304fa0eb411f83cf1552204c977935d25521bcc1f742b9824219a2145c66b0ce61d52050c2db003e0b7c12480a11e320b7c6618cc1066e0ae4076828a85730b7c16d801f049502861c382df05b6007c37082e905c63c1478380a10496102436582b881430b7c16d801f04920e1c1748f050d7e0b8c78382ef1e161b842928f0f05be028404b82db003e330c660833707121d54294824b0c8a19d4634849b1ca531a669d8c688a4b0b7c6628cc9066e0e1c16f80211986330417782e71e323c1433886bb0a4a11c2662c2df05b619a600f8248870f0b7c16d801f04920b7c1c38f1905de33221c3c4e705be0b6c00c801f025602e433482a11e0a0b741738f071e16092c6628f01070e4c62334c01905b60b7c0108013003e330c660946f01da092c145c66905151436968850d079d0b7e78182ed1e3204ac27382de8d7313b435c925493db0cd47c2861a93233c2c0df89ec8937036c02e849b13223c0a24dc725093533fe17b93029777104c26e84730c8a117c43487d3005e308477f8bbb1e0633ec622caa71e0d2eee017841309ba11cc322845f10d21f4c5dd8c451e0d2eee239802f18423bfc1798bba99f7115c37081391ca6036c6618cc11e0619e439282571e0246b491782c5058202dc65ed1a70a152eee09c8e5319ae04ec78b82791e1123a6174955284b30354272812b04b23c1c65e8b1b13623c0a12cd28b1e0204fc1338f08849f096412f8f0112063c1a002c05b000a117a095c24f1ca64a2c780812b11d23c0a127c24f1e2e02cc67d812b17850c7638f850a84230844150424f82560994781412b8376029c05981d703b2072c7858f151dfe04ac092824f24463c0409f81411e123c4c68e826f0bea3c6478b84df0f4a34943328f0d0bb23c3a095c0b31ca6352c78b812b243e33fa095cd4b1e2e394c02781bb014e02cc322865f0cca198c78c8f0f09ba075c0e881d903963c2c77e8f151dfe0bbc3d28063018634ec9a593171e1a4aec45586f90e2e04ac124820b03fa3c1447882a3061a0c74783412b815a330c660824517760e140958b4b1e01352e72980b304e209e469bcf011e120df49114d1d8166049409f9223049e3c24780865f04de3c5a2ecc54f259e1764687c8a910c933fe780826919f7335c7834beb83b62faa238c4f108e133d60eb812e99db0f5c8fe4ce7870a1d544c480ed22fa14aa66fc4150931336e1798cd699a70bdc9a84ccd875a05aa664c3871e15331666280d51ca5331632f82711e2d264601f899099431994255846a98e3034c05c4c69a32e3c32630c1bf05c222ba172c06505ce4aa216fc2df05ca3c1c9db8f0497d7139c9b84bc384ba3c0a5e0ccf723292eee13682571e120df47814b4b9312460a574d2d900b92b96802805c957703a49254aa784a60974780928b1ca52a9625e9464951716948ea4a7b87aa4df24fbc13f0286394c23d8f1293eb030c4f6c13b1dfd26c648189919e0223a609f82551e11235e09f8f0891374664437c0172339219e16189c88cab196c32a45d398e23e522c9cabb16960f84574457795ca2e8c1f08b448ae715cc55c83e7160115ce1f283e3154915ae55d83e507c62a9a200c40113de27dc1f38a12880327b44fa83e114010f36a79920484f72e144d380f514c907b62b2875482e316e40b8415f8a2e164a0a4c40129ed047e011820f2aae114a001c11f000615da08fc13f0292047c09c8d408293052408f875b028204e42b98cfb03da35320a4c3171969047e0018317023e0d8c6fa8cb5023e))) (q (ReplayFast.packedGroup 6 0x1e5c32048c1888a4dea451c32b074e043c1ae48758f322f4a30cc61908ca19d240fc63d0f2e3372409d12721c20eb4800480f843e49ba3bfc91b24351bee1eb8dce845308a409546f389c212fc9c342a580de13ac915423f847e3d9c7a182a51ebd1ae61998c508d471d5c97d4669a8b2183446046638dae1b7428346578922228c49245f78d9636e4ae486c08a6f1464afb45258b0e371225bc0f525da14da255c44108921504a8f410387ae0cc40818dce89171d6ca84445f8db619021f7c3d91b490e162b7943885f31b4414886c685bf128465f42d38452046c1af42b9804a45f421e95e484b31d443a1838e849f0c0c91c4243818e096211fc23f21b20aa4836423f85560a9c831420d882a468a100c70b0e2613b436341e18d9e1022095c32d2b5503b60548248800b078406d8f0701da00140948f0703c202a41068e53244608fa002c20d1ca60014095812f04023c1c1218f0306fa09cc7844243988a080606d81e183c203b40f0820d1ca6080413b8f16840307846618cc104023c3c332897b2332109412193b3070a4a32121c20d1ca608fe1348f0084030834729820103c209a41398f0107de3c22100c20106023c6405781e10cc6090c1068e53000a330c660826904e63c04784823f1e1a2eec292423f809a18dc5868b4a840307841068e5304d209cc69b41e19e0e04ac1278f1703c2138c16f8f0327123c14100872505a63c6415c831f06360bd41518f0b047e203c40992bb115223a44788f111dfa24242a68e011e32195cb01919b1516163c4708f14847f0c6c1068e5304ae08fc780826106c63c24354822b07510b7e1798665255d07861278f170e4a07842458f0283c3093c78b872505f23c3c1068e5309563c442eb8f0d08ee3c3c1278f1705f21c942558f110bae3c3420982d31e32137415c820d1ca6013c22f92a703c212dc18f8f0b1dfe0bc406182de8baf12f428344b7849e3c5c39282f9041a394c6618cc104ae0c6c78082c5058232f2255cf0f049e0b4c78c84dd1e2e1c9417c82b9041a394c20b84ab01863bfc25b845f10c24aec18f831b05e20a8c782820111d112de1068e5308f6142c3018f128957019c12782d31e320bb478784dd1e2e1c941068e53009e09840f0831f06363c2417882a313223c1498b86ad0402269224dc2f125e50be612780b719ae3c5a15cc2f91e0619141278f1719a63c643268f0f1c021c9491391a109c60c6c15c8d2c85f3093c66d8f16849f0834729826504e209e47818f011e120df498c420d89363c5c127820d1e32249c095830101aa4c0a106c49b1e2e0834322864711363c3a137c05d095612da12cc2e32551083624d8f17041a3c3c9078f0d08ea09bc78984dd0826117c432889902723bfc12c8f150a9e17d42c1877f11ad09be06a849b1e2e055c9448f0904de3c02106c4e309363c5c4938005198633042eb8f0704be09ac13a8f031e023c2401f8203004a1064211842505f20d241458755049a1ddc10645d789363c5c493812b01a62c6c127c24f1e05126e09f8f0925163c0424d82671e0d0fbe076837d27650b96308864085bf3c140df82e485a73c5c16f80d51ca60b4c78384e70e360fbc5e1452582863c4a16fcf1705a63c1c273812b05be03b2203c0d90e36139c2fb43ef8152197c389438788324d5a16fc3010cbe4aba169cf1705ee335a15cc5070b7a142a144c47d1c9905ae0e092508143036c67f4005800a028478c82f71e0e0c04076caa71e05028615c800501d23bf403180ed01d602846618cc105a63c1c1798f0302d60a244d88e5304ca3c5c16f91cb1e1d0b7e781805109ba4d2c0618cfb1dfd0a260b5880f000a0b4c78382f31e0601440748efd05ea3c2c1788f050572018c050866926960a2478788df06ca26c478489f51ca50a2600280b7004211aa0b5c0e91dfa00141698f0705ea3c2c1788f05075a0bcc7818201057202dc05080dd00424aec939828902d61aac356858f1c223c42169caa71e060b4c729801f01d603b46618cc104ee09cc78b8f0906fa093433195c485a7001405495d88573001405b80e91dfa00640de81c31dfe3c2c09c80d705fe394c5e18f06800b001478582b91e062a9c78381e11362394a0f0c265193a3c5a002c2b91e0601440748efd00c603ac05080dd003e0f7c0e1800503c20b4c93f838709a613c427984ed0fd23c3c78a8f1103d216449638417075a0b7c24e4387800a0ae478180ed01d600646618cc1070e195478b812b04be09947838c711ca50e1e00c812b01720b4c93f800503c203a477e81c307be0ae478180ed01d60374010801f0a4a1a8c1f78f110bae0e1c8df8f050b1e33321f7c021000a1a8c1f78f0f03c203a477e80630142070c15c8f0300a203ac0768019025602e429287e903d2105c38a80510256330c66086ab093a163c35c87550d76101a35cc5630be11a8e00281e101d23bf403180a103860ae47818051004203ac0768019025602e429287e903d20b4c93f83df01ba007c6618cc11e2a1a8c7888591258e0eb478283870d761aac3aa849d082e3c3c2b284708d473bf42eb866b9c2212a42db85aa8baf014435586bd080f101c7824525998633042928f1509b6135c7878f1108e21ae40f645258256330c66083ef1e1e149426a8f108a4b1c4c27f850125721d542b185ee87df158423842d38042) (q (ReplayFast.packedGroup 6 0x16243cc80270c0a19ac09d8139224609cc76f466b8b121e64013860502b640441ed83d707a6260c73b81290cd604c409c839704e644fc930859112fa26321cbcef71daa16441cb466b8b1239dc3cc80270c0a056c80883d7054604c409c8ef3232e19ac5238ed52256498497391328cd71624013815b20221e4c3c6856519361d44212866a9de744ec1398ef299371e6472d8fa107ae326c523913a99371e5c64d4e778b121e640138e658276181264dd2850842475414686c30e1246624c1c13b1cc9009e2c483d7004e260c64d8e65a9723dc264dc58920c617f44c183db07ae49dc0ac8123128d260e2f985890bca178c2fe80271936260c09a800505960b1c7d982691f91260e80883db07a6037c01581290ac2017c1fb8e770312030c732880b10121f3c939805b0fbe25f47be914f16fa11dc8a4497d930625f44d44e7780c6412481e81c31e6e013c1ed956f057e0b2c1638b7d019e02e416d904f2052405c8169043082a13540ff80c524c939960de818926e9326e7e885890bfa009c73b80df07a620249399037031204a409f83f71cca3b7c15f8c9b1d753f462f985890bfa009c73b9037037a06240f380c7027e3f4281bc13f1d213f4673282c71d8d009e2fe90630b1217cc1eb8455004d39de09a813f1ced04768ee8236804f0f5c1e983db054604a409183f7004e292408e9059207904760c59450804f40dc0c581bd17b6009c018811d1fa1418e2c483d707a61e643c9878d0a323c8c6d7902f020204a4af481330ac6017cadc81111d12480c82dca472a0d41663d494f292fb0f9c4be502f8a32389a808c3d328320f6c7ca4d218b0a34847915005832230fa7dbd4f3190d3e7e1f095bc93070f8c1f089829f2b34bc8344f85864e203a175c2a1059d0b9e17582e721213d9630887970c7a37dc7034f5f885e12da711c5570aef34bc71145738ae615da690d0690bba3482108c7470e7e1d343a982109e5f03ac67a4f199a1e16ba56dc7650ebe2b6a78bd4c10ee22bca78acc4118cd04460808111004939fe0de8e7e9b5f16ec6d74df58b6a37d26ddc0d91b7519463b3865086ff06f41bf4ccd805e333237bc4d90ded0dae1cc836a9e270194af94f118d965682625c78718953c3e2df92aa8003070c000430784ba0c1a734c4d51cd11a0e39d8682863b036c18e48d38236234a786c2b728e918663b9861895cb034c57242d387ae0b4a785c0db19613c262e094da9e0f0824ad74f05817a5702781c2f524993c062a792ce999706246654dad8b6a36b2645c1a7191532e63668cb89dff1b2caf14efd8a32579a764c1d1246d13c63c187410e921c2c33d84f10f0a475438880589d6716eca4f4eb187b254ba19bc3372a6d3a7e3659530986b1b5c61a4e998da6513a1f4c0c707d1312e3c6922c8aa316fc2a84bdf821a4cfa183c307205d186e3af8c4a866b0cd430d4bd78832108c2a44bcb89c635fa544cbcb17be173c5eb4397872e53545444e89809247ea73fc0bf2c1d39ee15395d09cdf51ec2354e6b808e106c261844e8baf13842eb4e5383a6467a726c2fd0d7a35f271dd069160d38de0e387a51cfd1a0e3a187510e9231a21ffc6090d0615bc1ff4e3382261492716c6d719f138ae34b877108b6182411e865294fb1b7453e4e1b8496496c30a863c87ff0ffc8ef4e1189ca029c2f74e0d848a0852702c3ff27e5380eadf8c5b0a8937e608681589b43162c6d04daf8b1636ba6face0b154a36b26f6c6dd1b4d373e30494b69b77139c1274dafa7763c8a641c7591c550ffe1ff888c952710b4840419181ea0642530cc6702c22782374ca9307460e9453046e58dca31fc3778c828dcb1b943748c7c9b53320464386e319090c76273831c9b4b0e9cad6810f23f9194630686ef0ca1368e5c380f51351364e2e085429aff180c4c34d77809658326b8caa51a4535b6369863c9ad742441d690a49acf124495b86ae9ab70584ade4d4b865637e2696d2032a450b9636682e49a3b0ca446e4aa9a3fa337408786ec94f30884459883314f218a2553c7c51645275e5548aa689e70c0c0ed8d1d1a5a0fec0bb89d709e634de09485f09a5b39ac0da4d1d8b7216fc9d44b6f864e2dba32fc65f2b61344e34192f69a1f05f40c181d50b51083626c820c99ff33dc2344cfd803e008ca358db508a1225e07a9332813315fc44a889724d2202c22e809f0132079a67dc4db0bea153c22e94250afd218643087cd08ba026402d4cdb87c20f9c5b44cd389ae17d42ea4ccd890256449758c209993037c3f64cc589ae46da335c4e91c02157c2b087550c2e19aa21bc43527ed0ec635884370761330e195921129b933066d8822b08bd32f6071817e993b010ca244c8b819631c6021808c98d333dc2364bf18d2a2fc2628c22b09571e543cc84ab188b37b41af4bd38a52149c8c94bc38eb654a470e875497772a8455a4b458d8e0b5c2768876961b31046374aa99d32098c7444aa79d323a2413082551d3d2a2e3678e7a92d3008c14c829f05fa25a24fbc4cb160927d600f8013046912b6368829107a60b5a214c429095926c636a9186934b2694867908d04ae3bea4d2ce6f1d6609c482d4229822a08a24c8c1150255249636595e31fc246a496a48f18f063812471c6fd2ad523863808c8a91bf0f5ca94835e91af10d431348d38ea61d3c117844906be) (ReplayFast.packedGroup 6 0x479c5f750958f8a1d52845d3c9037110f621e8d92a0eb0454a965073882610e2836c22b0db654ca812c22b05b10fbe08c83ef0ea6579280cc11907de1d4c2a24c9984a63262702c4330c1238127ecc68725f93a4e3a993a69cdb16cc4784dd38b6a374a72cce6d20323a4c12b902493f727ec0c78e589f23163c0b34f7f8eae1b6c8d34f2b82321b52399c1b319d206ba1a1c73306853a5e1ed80891c3b1b7416c4d4782320f64af2875306b533f667e90729a53096c74b4cfd8c9a41e2639c6d7091531ae1348eae97db0f444d84bbd809652424a5c51b12952cde218807317792ba65748c730d2e2fda574c68f0d0e2fba37ad09504c23af233dc7510e8e1d343a9867b0dea3e423cac6c10d8e0bf4ae7421185f6084236ac5c30a95034606881531a4a152a338c75901ca14ec744426f8c2a080c31e40ed827203b48ca80d508ce19c4137805d002205042b0812716361c9c3ca86d50c0a2c1a257c4af1a8d2b9635690f4944701ac9f444af9e56063c0c48f1a8003062c000428b8b6616ec2954251807a4672076d19502522b945748bed24ee09bc945820b04a2521c09f84690d2208fc1678f45095e03b4124803d01660bfc2af828b166e43e40a08fd3225a37348a0852f1446281259bc23f059e307c523812b29fa34a420090e720163f648808b371efd2fb693d8e1c95d302dc0558ae88fbb20b49ca46918d221a543ee869d17d91a46aeb86910fb930b627490a1121119ce6358be31859149693d805884a3106402082510a4a091402e80a50b0f04840124525a51609bc020841904a2418c34d852508d204cc0a080b5025e03acadf85450f160a2a292c251008209bc94584670b0d0946020869b083209bc9458a3d08d615942af80b1016e04cc094825119fa480c3c585248b0f106483186730d3611a428c858720da040483a9203124e009283ad27b2bd541b68318dc5262a1e5498d844ea0c7114422686d92635416e7fb8b910ada2e12827d04f22260ba486a504f85ba0b8c87650498b4213acaa7504393c227342e889c6a07b02b46ec83faa06f0f4c1e3502d915a194a814c49116e928e65c88bb30ba22e52188c30b062228e256dc76315b5405e3d88b9ea02345f42a4439ba51a0e6a55acab507320e745c84ab595b20e9455a4ffd8f0a1d547e8c5290a4e009255ccfd115c60e9455c4fd1873a0e645d04fc9884e48424bbc9771f670e7c4d34a97a70a2a5a569cad316ed3ebe1eb835a81cf039c9364faba4da08dc32044cf899e354a7cfc2f909da36427cbc45b1e4d3286368861f051e1b0a4cfc3d30522267a51bc0db146d09be6508665004609bc054824a9a0301b49e1497d8152340215fc2bf12fa26527bec5cd0b962f52556d1ff0f01285e3ac8aac8af315ec2bc8a1681db03b402e49eb843a27aa7b8c04108a53cde8a2959521613bde602856d189d3bce7d78004966f00c406082a701be063459b4da980ca0b7495446e58dca36a273bc2912ad9167607893990b3a15126b3c51702c2359a435c71d2ad9121e2b691e110d6121a6c0cd810c1248f26c0c6850c123eaa64dc3e313c12ed61ed9442975b0e7c72b4b978d4e4ec2598c1611f3d2c7e7cf88ff91fe0daa530c1d50301009e0139418949f560c9fd475d8eba4c4a48bca9d163d21d6068928886d30044ae9405fa0ea43dc12990ac804f0f6c1eb802700be1ed41b4439389da129a1b4c0f31e4650443d78c3f01ea278202fc875004e017c1f0832920220f6c1eb8917176a0e4c1a1883110860da4ade49178f6a009a02fc3d300bd21d601381290b2f1ebc3da8af2872f0584a2843278496497417982ce80bf30ec013c027122e04a460f40278f1a0f4c02f891710ea0c9c3cc83db2022009c2b48f2301e640bc3cb82a3068620c442183970b2e269c5278b948b2f0d0c41c88031062210c8f487a913522e5c900816103ba3604302827d0b92465c2cb85950d8e1cbc5d686ad29c2475c27d8b78864f0c8c1928327255a2a6a527cbb302c246c409494f290eb21d402f91d7004e15a48178f231dfa107c0708db12561245e1eb934491531e4c3c694850c1e11040c8c0e51d11017ea0d83d307ae0f6c80880271152293c2b487990c0a0a8c48b805f030207740948131246a06442bd8af514a22abc66d816101ea3e5a204c709081106460c88bb2949f2e542bd8b5c9153009c45494f8930715ec5b448a9a022508c4548513283522a6a0d88a90b920f6c1eb94510f52475c0b0827b09f616545b38b77114210bc9fa4917934e15ec4cb47fd82c2144c3fe48a985461ea48da47fda3da56f20c8d1b5134e29945ca8b85158205840c887fd261121d648b89368cd7293c4ca80f5166117560268637135d0e5e8da87a916150da63d78a6085972b0c3d48ac0857f25f41b44027825216241e9901107b6017c0c08027057e3ff41eb83a8857f0e441eb83d320220f6c0c08a471ff9017e2c48874804f16241eb8799004e181415f81290276017c52390f680bf16243cc80270c0a04ec09c812907a6017c7d082cb062613e48eb42cb85820f5c179905a857f0f4c91a85890f32009c30285f3202215341ed83d70cd655bc15f82cb0baa1534094813b02723bcc17081c3072e013c06288a9227e099c84548a980c6164426b94c68bab45648ab90e5038a164426b85d511523c4c09c8ede8cd7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x212a5f8cdbf123a2fc49a14a1587ae4a3c50a845f0ea20b4a14ec0bd053923063a988c082e704640b94be98b1637e2574cbe915d11d8e3b18f169a4316cc6904e7b817a39ea08fc203023d36d67978db4a3b3242c96f48cf87a6233a80cc5c32031312e3c58c4a9e5f184c8ec4211878208421c1c3831e5d3c2628e8f08968b2d1436146698dde19a2661c75b198545e603493be853b00d414e4e85838a568a70dc2f31c35334e0e08cd298c3031c630411f802a047a2ecc4db0bb1330674290ca98a31b44b02400f80ce003a516c6cd2a5515e62bc8a2c9443499c6284a15a4ce330208ad1790229283e3da87b1173e29e4507457d8f5215222bcca150af215f451053718dae320a9aed1531dc211dc8a54c758e0612a405a8e1f18e94d464c4804b08a54cfea4291d6a6671d544c4853b2a0940f61ec9516984f02bc81e4bc9984e2f542b78bc8984f15d42bd8c26a6371d6caa294dea6271d4c78488c1865e170446095288a672e342998b7e8643044c79142c385860c8255fc3a5073a2afa836c15b0325310e8fa853318853f7e085812a9e5b0f5c8364593814616b22b5c56b0b2519ee39f867a9e433c8478e8f2d1fbd4c0e3068491239546ce9078d6495a3144c8d943e195a22de41f08b2899df550c509411587b233bc1b081152a5141d683a835ea5fb0e941ce8ac2a5f70584a3f4e3789be38da8c0d48f23014bde3da92f38f522b0a8e5c32923954bbea4084b8a5db17746d75265a4ca0b42480c0f512014b9e089812aa5bf170c08c95972032151428f9192832b056c0ca52d98e06377a967d42b02214b1e36e8a1688f311e476e52bb9aba05fa34ec69d23fd4ade4d89418a56316cc78c525b87b61a8a908c0c90371476621f9608a04b011402481b899cf183c96f841928b91a66a188d2e88cf1a64233869d23b1315e907815897f31b6c8124bf18c2618542e0481f874e207a339c57d0ce5212e1ec92a28a931ed47f791f688cf2e745f886d3124e1a0423385bb28561524425949b022345f408894788a93004c224854924b5212e5ce8bf108ce212c5fc45498d0250ac3ab89270c761d3c3a487430a91212e27c85010da61a04a1589270eea4204a42860f009a483c12380b9025a11a4a2e93a1048a1c7c8be8231242235945e1446797e202045ce884b09f62fe45f886d30d023724a4d8757124e1dd484094850c1e47740268c571bee1064a1a92df27425114958846716fa57b416a8f190f1a339a958cbf10d02420420c871f2741212e5f88b9d10962fe2956c50109f23342425c757124e4204a42804d255a008420e841b242650d44258cc2a55b183c34084fb18ad119e340860f048e1ddc23389270a0204b405c52aba4ba548c361527b8dfe2082513c24b2a46289a937c24b2a464962123c7750e0a091c33b4c578da64bfc62b863ca4cb50f416a5261845e228a92dc9270d02190c31e84491b61495e1138da489ff185408844f789fe13dc05c4bf98f521a745fc40838f0e020a92ac5bb0eb204340fa858b0aa21b541ea93d5139206e2926c7b527c12fb63c38beca47b16cc3cd42358046005c11a468d8d2a1a3263ad39b09d61c0a346c68d18e948e6011829897d31a5434e8be8a46f084c36247038a3616d433acf1901c616ba233c70308ce19d291ac74f0b512fc63d48bf0a4671d643c2851b0ea948be98e8d64a4231d648be951a87e71e5c39343f187e20fcc05c498d8a4e14a425480390b59170608d9210888b170428e917d022211142a545ef8bde07542d7498b931617444c64bf18d3a2fc2916c00326c548aeaf08544a05f3bf42c2844f205d15267448548a35b04348d64df983ea37e290dc1f9049d36562ee8d94a423041c01248f387ae0cacaaa83a711e60d62902c3d32ab5480e8ff94eca403008401c4bcd8b0a40ba492c77312492b2e3d4839d1595173654485cd0ba22f328ffc7a90f6a2da289dc0890b8a06d26d6caa51b592abe08992828573082c5d442298452022415c4a9d8b7a44ea4d6c9ad13551c2638387090171245e48b8a9d155d336e2df81f51d9206ca54ec91719b62bd248bc91707c22a7456551fb865246fe14091bea3db33dc8e65011ab7640428e5c2810d652fa63468be8a37f124428b8161283e16628dbc04d22f906de1ea81b692334adc48c51b382c246128d8c1131241422e1a48b4a977b02a48d942b98b86377c2a2851f2a1508a62e18ddf0a8a152c28f851d089e2ef4023908a836f04342e181f50b1606e44e486d482e70f542e18089036e05cca3682290256088c15c51afa8de1d525decbbd089d46b66d982b8a347509c42342d787b60b5a2a8c5c30aa23684086858b03ea1b543028047099203c4399518782fe32f44fa812a935b26cc2b789aca30703340485159918e22fa5f6c75b17d9020e2df83d5264623c4041513fa92e22c289dc6dd09151f763ee8fe896bf2d5c1c28b5a963f1d6c1ec88f093ab341c2d6462393aa188a539c161163d1ece53987b50f662d7a772c6171dc9276e02389da85af1b7404482d6a0530fd410e830b0fbb1f7445d473586521d9446543af8c1612442898435205250e439a888d075e503a5bac48916e944b600f94b2a1ef1ee45ac50f581ea3eac00250ed87a223c2467c291119e0be2873c0932502010c2a450e581264a0402282e4a14337242d44bef978e) (q (ReplayFast.packedGroup 6 0x3af43568efa9383458477349bda61e3b5a4d1c74f0e8a4602487c90f22552686456888693332fd46014991850228924bac0b725b5247689c90b30c964512487ced508ee44ca47cc433295e4fca46fcbf317fd121e21784868ce72f8c3398bc490731e1448748179ae22f323e3c10d25491f0e28d8ac7083616ba3aecfd70dbb4e4ca8d4533a3f22952051c0a325ed0dd61eb837524ce08ac4ba8359021e3cba21bcf230eb9028e05192d686eb08ac36e835f06ea1d449ec43758456499c1af88df0ea24fb2081d1f526ee03cc2168c448147470ca0e91c30f6a14cc5ce85890146040c1ba843706421d9434e87a92836508c5bc851325fa2da42bd842f0f8d10de2d985dd0aee16cc2ee8605026204eca9c43758b1207d42df810b07b2181469e85dd2a6a552c4c88cda8147470c3da8533173a0dd405181030eca1a7421b88170f52506c5248a6728461524a288b79064a0a0c2898491106e20c444087c309722a4c57048178a662e74081837501462f34940943b0f52508c2a48b791492124448e44378f52292440b4375973a14cc34e87b5010247e43d4837482071ed48eb8533173a162434e89a1086e20e4081822b13461b6caae87a9290a4e945d3824d28362de4a1191ff047a12442bd90c69073475c34e8533173a268421b87a90eca02040518c2f2836299c8fb8da328460c941418513106220e43e1888f15c22a4c29a443791f2475c3d483751e2e1ea4a0d8ba323ee2de4a119453086a144c24888b1117210dc8f48883133251f24d5c57b0c4523e63d48a672bfe2e8a051c5b31a461774051857686eb16240fa85bf0c0a506c5d18b790b9217743e49422820708ac93386db004e16240fa810302160dd46df8fdf294a34f43538cdb0ea61d3404288f926361774a0649a38b6617744d1891b0aed268e2d985dd0aee04d409549a1973a14cc5e691d71b5e4bb436b95cd0b761d640138c83133b4f544cbc3f700b124761d48f6e921f1b6c3ab92f0920b1e1497845338f6a14ca114c3d9045123ae0fa85bf141d23060898a1486eb3c5c36b83d70eb6042c6708cda845316ec08981f506e905ce48581131e12230471783d902e638e40aa82288e6b2c3c2ba8b2a8ca73b4c76c86ad1d6d19464de89c108b626aa313d2771a4e0b62299c5332385111648e94d1088a57da299c7a925fa1ea43138b9d0a663fdc3b2869d0f022e4c47388890eca1a74a0d91df085a42048ff84fb11ce2224a4588eb11862d645b987310ca5189e48285330da62e7448787650b162abc2dd8113142a4e9cacb854b0a1e1d2c28f842d08864a04641862707a2464c0c1875d290a19445038b8f17122db49818afa8ca31cd42ba86508e6b265c5b18af5133a183439a887e8ca30e443b2869d0f0223ac461865102763ca24ceca0316ba2d5c24893c4920b291c299890f0eca1a74482869d173a14cc3d483a90eba03cc5c9858b133a1d943c0914111ce23ac34f883311863cc44d049059fee1e0447388eb1066222446189a3120a2dea4d1d41b23be10b484086510506268681e8a5091bb2374a0d499d8aea47fa3aec5bb0b16152c3ae80d118ad194632889a2920b267452b45338a66203e3d492fc8a67493429987a90eca1a74a0d880f11ce1e0446ec56f1725203e4598a1f23fd14ce2998b9d073a49342c581130eca16ec2a587a9085a1a7439688b711d647243c046279bb22412111c22311bd14ce5238627121e203c52e89a116fe237407a8839111e14ca407c69d28220c9440748dd94ba26841418b7e8c4f291c313475d8b164e9c0ac851f03e204ba313cb9d0b161d9434e91ff0c4e351c2ba878111ce20cc51080f321be237492646278f6216ec2c587651496189c07993a70a96143c21690168c4f292c2dd87590eca4e5c8c48627171a29745cf857527aa1d7458046278c16189ca2f87c2a3131d9445d88b7107623ac8c453978eca20c447291899e621e042ba8a56a1bf0c94a085017a49a38563058e14949716ec3ac832514964f545314a219e62504250aca2124ce08ac50a86fb2b2e1124a94499d8506267246ec60b11662374396850f21bd243e5ce81f50b7e243c507c10b141d243e617890e9e5f10fca944b719e5e464c6da4b618db6122a487c90f16bf02048e14b599112144446e860d16c6522c5b94a5596e225be1ea8550921f2e743b2869d12de14b47fb878111ce22cc444890f09f6478c50f9016921f14b45b0890f16bd25be5ce85bf03ea1a7452a896f141f0f641ba496f8d3a2e7452a876516b2351c4b78ff70aea49548f1496f8eca29545ac878111ce22cc419896f0b16495436a842d0e5a283c52e4b5983ea38e49528ff723122d62952c1f50b7e0f6c0dc80851c7236842c592a50da92d665ac8b7e94ab04340858b7f2bfe29525b8c5bf03ea04341ba4b6196fe2e345b0948b16e12d665b58ab116b14e5604087b6958f146c563939a902f1ea4a08924d102e284a6a3ca57140e205c5c64a4b864a292a68fcd471a3d4e2e10f8df2a70b54a41ac537d91f2190a9a1c2272949351e6a3890b08820452328c23d0ca226a296fc4412a5140f652f860d0ca708f422d86529e2f1e142d98c729d6309748774d1fa07a04646a3804d1a3d37e610f821d13c9292e1948a4a940b1ea45bc496f96fe28144b78a549b7f499c36d863d0ea2524c758484b8eb6) (ReplayFast.packedGroup 6 0xcb41e891d31c62461a4efcb77175612445ca48cb87b20cbc9a143ef811e1ca41f742c3808a0b0a1f7c04507dd2296039849113350fd63b7823d0d0e558c1fa4847861a284241fc51317090c5636b80a9062a0bec52492648f9322948c246e394aa0d2452b46258e9e2f4c320436b86d62b9c5558981159e2b7434381610c4a514a1b5c60b0ee21b8c3e4832906d6232c5d2884715c51f2621a860b16922ccc59e823d0d0e3f6460887c91162153c816436b8652183468e88cb107e22841b58b9515a2269a371cb271372305c5bb8a7318191a260518771158a264c598860d0d122b64555898115de2b3c6b38adc8d1318345a883290dc6232c34489de96633ddc63f46e3847a183468688cb0dc6277e42389de8ee31dc456c876d15cd1dc63b7877118912cbeb038d7105c923fe5d088ff17092bae366824d11be09ba4c9c0a315d62eac4c989dc91ff2cbc508433191fe0cc2597cac1174a2e4458483290ede18249e583f4946712bc0ab8f289457036c28249ff8eb61b345fa8351172d27660598298932728ac5a64331939a26e44e3899313b226044ee94e509221db419848ff93e60c2c59789ff14660ca4515933711fe2cc2519cac9159e2b6456e8aeb085e15b497d4a2b98be29cc63e49ff96922aac59e8b27169a08f42488073213a460c7a749f393e628cc4ff896d14e628aa597cc2915aa30dc5398b2e965751e43a78b2a95cb27d457243318c1a472a043c3d906be1b3c2e283d90eb61d4c3a3875106622e343ca80870942542a6adcc090f5e31de22d8b9091df23bc6024c639e5e19025a8cb090f722d424efc9df16a23edc5778d5b18c5111e36c87512a52111c3204c539cda5062623cc25186e116c5e34c13a3ce506a5f7cbf317dd2d0e3a287470e860d643cb87990c8219d4a35906096633e645a44ae39692276462c8b3115cd274e6098c771686274c5718c53145e47ec6234f9993b2312462c8c17237e28ca7cbc0d903f53e4e21580248e0731d450d87029e4b3c947c9800485a30a3c1684f7d9422269c5608b7717222c245ca91fb17553dde3dc8ba49acf1b8c6b34f6f8eaa4ae478c45c188821702798cef31f593cbe4c493689e431ea43da91c89e3f1ea43da942325ae12445bc45998a2e166278acc2704b13c2647086c288573f4421549b7885e10cc4db49698f8a25a40124ef5824a17c2773c025094a2a9a772d59f23f93b7621a90068b3305842cc4edb8d26480a1d8c0a3079a28445d28bab15822ecc1d88b089dab2f34a0d4ed3a5864b6275fcc8328313af69b68cbd1d6f02cc14d8e309d6b2ff45dc849117b93ab6308821516013a8e58583291585235e21a940b11ad3a7e6be83c69d2743f42978fc2878f0f1c1fe8e31878e074c8e94aa39c022a8c3604e2f9392469c69e4e058eb61e1c1e893729a8f351c9ae4ba39c022e8c57dc02315f5351e6a38edb08fa451a6a3c48308ea3b725e2cbc5122d2e3e7028d47171d38168a38edb08f645226dfc1d927592f162b9856b178a2a7c70283e69ae3112496f4d47890211cc76e4cdb857e245c1f38f970ad531ae15390da97a33a2c5e89032988b438c83d82a91eed3106a048b5496f718243278e310c51264661c8991165d25a64b48b7a977703249ce4afb8c3a2e7a1f3c3e71e3d2a8600b802300de286c7fe8783270d0f9e5dd83e715422bea619cba50f5e3202604c7a9299510ae252842a85a354741684bf3981231046194a0da49a2832594c0a314192b5ea2887af142201cc5bb4ab3879a15ec54f4a018b16280254fcad715660f8c1f28a9e9403044c5f94995932a2ca40398a00988310bc2198c12981310c42198c0698072434140892297ff028c1e64bf58f0a48f25f9ce9306b52f9e1b6945097c723c48eb4bd188ee40d25c6c32d2a5225a45c64bc58ad61a142b94ba388d64b3470080b7246d2e7e3658e9f0d8117de8308e9f0bed2e3e76f8477229d2e363a88b7b2a512e2614c8ae096ff12949584b7b893e32fa1d8c32905021bbc1d84b0d98822c3478a85cb189d283e93b836126620b62503c76b047a19a212dc25b141e49c41398a0696e718dc3524b6d8ee64e4c33f4b63a8663f847004b5d8df608ac3a895f8895f12bc72a4a418ede08f45ae4a1f809a287a4e0ca4122c245944e049fb93f630225aec4910cd12d667938e5508ee3c940028b5903163e625accfa708ee3ea259cc30501712cae353863c961f2c3c225836915fe046480c91b70a892c3e2e185c508950ae637e8eff05723f824dec6fd1dc912be25782571e4126664de914091bf082c32f956c8c93266446f46478c8e192432591388c8f42a432390b296030b948308b3895eb3f84ab686a495cb4e7c5444ae184021b0a549c2fd05312a2636186c500de1f1252bca5725f23a7412e906a94af427c63590568ca7012c22843eba0a63d1c154909084b70fac12d825d0ca50fae1f590d115ca43ea1f5c26107d52956a648a5194a2096c1308ec694a33abc139909e949743cc87884771d7d292626582d494432f446268c390ada2ff250fd4d708a1280e15994888deb1bd45018263140d1bd613c82610dea433c35690c892eb09cc136826120a11c464ba87108b9b17345448f7d17cd0fae1f58ecb0d5a3ad250ac02b00520012507d08f214642724ccd3a31331281e7518eac83d7030c0f54a039dea))) (q (ReplayFast.packedGroup 6 0x4a049998f5d0bee2d0c8b487a91e3e1ed42be8cef1eb519468ff87b528362de4a458b92841f185430983a71242228c07f8aab041e3c5231fc4bd2b3118968d8836a89572f34a0c43e18c7e190436986a686df1c6c8cb8db886d70dac095813512350dae083807b17e21a743d487b525ee475ca0d91ff25fa3a8c3b294850af61e045d388e5047a20f41b7411b8af64dda083d607014501ee03d81070f6a1ea4051924d28a24bdc2be91d728322de4509869d0d9608741908b87086a419c45888b9117622b4441882d278a0abc244827d0d8a3bfc3708dcf174d041e3da87a900f60fdc05192f70afa475ca0c90e52762521446f8ba716d208f47a481070b122acc7a84107822612ac719407b820e0dac03d811b07c115ce36589bc87c31a2456b87af07c2304c5d0452b8b6616aa204d57f10d501ee08383cd07ee0dac03d875123ae1b4ca428641250228f456b87af181230cc63b8f788763301c0398a2486d7041c03d875313c2307451d807306d631ec31283b1187e10d41f0c3f7079a3cf4940907a8763044c5d99479282d0dae083807b065e1d444f08c1d147601cc57983f7079a2ecc3dc8c870da65214320824d19024a0411e8f48820f203c03d8751020e046c1b587a901460ec434082b90d210ec656d920317921e04473924d253a506a1b5c7a915b61a3497e924d28361ed446e852a823701ec3a981130235041e03d810701460b949d88681101e10b43d48adb17921e04473888923fe506c3da91e11725084ea1f9070820f2cbc051407b80f6004c049821307ee0f34328807b0026084c08391d70042007ca428e990c0e184414f83b1079a0fdc049844d0f5e307451d8c3f180a10bc6224213820e01ec07f80a306ba0e44109836b0c2e10221b5c10700f6084c07f835d07ee0f8405187830ae5084e03d80a3020e4774172410780f6041c947851f0f323ec203dc07b06d657ec10983f7079a4cfc328c6510d122b5c79e465193c2307451d862500e63cf2109c70306d601ec08780a32726084c3d480a325fa10268eb86fd1fc23bfc13e820b24062ea4340865084271e0c3ad82e50d9a4ec446f946b26663ab4830865b0812084a381c11306d50fce97e8af886d701ec1af835d07ee0dac99f83f3079a1a242258bef20f51a2631287af159e2842312c62518f50fce1c880a323ae3f841f9827d0d02480c328cadb0f522f243c088e7108a457494e924c87e71bf430b83f31256471a295c62316f111c6ab68db9053202dc410436b80f60dac557941886d70d7c3cb8471267e046c287874523ae0dac4e98f7d28a24b5ca1194410f5e30ec0b08919147511c61af87970146046c3a291d706d726f48d48efe823751e4a0c407b8eb61de403d878506d6046c23893510a560fdc59480a3143a0f3447f941b086a41ec3d78625843a28ea295c75b06d61de403d811b0f0a11c49a891d70a5623fc31283991b6d18961e683f70eb65064736835317de447a295c80f07ee57ec1f0852b0afa3da2295c75b06a6314a238c77900f60dac08d875b07ee11c405183cd0a564e940878b3088e31de403d836b0f0a1d6c308933305c9046e3c2875b023648cc3e2870286d701ec1af835d06d611c41fb87850c4a0f342b9c44b0ae5189603d835f06ba0dac23883f70f0a112c1f085738ef21d6c634920315d21a946a391532296055c239915a87c315cc54f86250f5210d41f046258ae615ac1f383ff153d11c6a0c807b06be0d741b583f70f321e5c3bc875b08e2028c1e6852b274a2cc4126829f002e4f34958862525022d4405183cd07ee19440be93630d1248ec4a6920a8d13434c82e8253212519460aa85691466510a295c31b0e160c44372910288e30fdc1ae87850ef21d6c8728aeb0c220b949d88755131227fc9d28e99173e31a402085a70b4211c438d87250a560f3452b9441241a5144619941b00e642dc77b879f1f0114ae5358a5688e30fdc0aa8cdb17cd0dae3cc87850ef21d6c5578dd32466146c4c48f1915b23dbc25186bf0f6e2bd451583f286631e0c84a407b866201ec3bc875b08e2475c087836b0f061f142954471822601ea198c07b0ef21d6c089847101461a247be86d3274a27ccaae824d066111c63c18b4880f750641ae835f00f6234c5cb847106d7028c594941b158a0dac4c9447187ee1e5c0c187790eb62b8c30e847124062ba4352844b178a351c805915322964acc0a88d35136e1942571c78d0f2e1d54ab286c691a701ec1af878d0f2e1de43ad8b2b11a6318c5a493a50852028c1268f7d066227ca469c35f07ee1e343bc875b28f21d3c46993ab1ada2b8c32f8af5276a028c7be83cd13e6253435dc30b21a501ee1af878d0ef21d6c62491d700f62e5c35d852b8eaa14ac8968a1b173d1aee03d861f0d7655fc568407b80f6561c5684c4986be1e343bc875b16562e5c5a48c37a74a0a7a5cbc35f0f32162c5a8c12f03b2396a595c35f0f1a1e5c3bc875b16561a245a4c6cd0c22318a59ecfd11985083e1078db1015e092a598cdb11ff92c9e05280af063e4642577cb2709222cf2571cae30ea92b9e3ad8afc95c708548be4a1d943a305c60c8b7720522c9a56cd5a71e3205f405a84a895a31a941f94847a0aa3aac1298ec286230c445d78311108d2b3e10e8ba0955703fc087802488e356dc23886c494e710bc22d8f829493) (q (ReplayFast.packedGroup 6 0x504c3da941b1b4610d410f932a901f1ed403d84670f52299c10f87b98f522c2c41e8b6e80f7203c3da8a050f6a4bcc34a807b043e1ee441b88b70c5a20f621891fe80f71ea44d492f30eca299c8eb941916d2028c36586950f0610c403d83d7190626ac5c3407b9276017c7f7807b142604ac973821d2bf6112c79f48398d9602cc17d8f088ca3348c700865087eb18241fa4173918205ca3e1c5b50f85207e2da8ac68447005411147b9872a4e2a3d8c3d717f11d8e2a68762887b147421e479580d647ca3bbc8a921011cd61ec94a48e570bbc71b44ff89fe2b4a068c14501a119a63b38668819b03348bc470788ee383a381c2f91f3e129a366cfe10d491b1621a862c8d1b01ac03785ac8adf0054126436b8e6a15bc588405f86d6017a339c1211b61154610d9064836f06dc2a846558c361e0202fd1d70102017a2ccc3a314bd13fe1d28a5280bf19cc02f4471874a0e8c48843f388b63e32072c7570eaa13fc2a2405fa3ae039402f81291e410396a0c87a908e20fcc072869d0caa1a3430d878111ce227c3628f1f0f6a508c8fb8b930b322c2a362c44118ea4a0a32ac3f30f521a3432a89ba8d1b1b4c320874f0d13162c713465581ca0fcc2dd875727aa1a74238861b0f02239c43e842d0caa3c7c2be84b88cab03941f9844108921b4c3c38c830b76017c42486891b621954012468982f61f0a32ac3330b761f0c91983bf071a0852238c12900bd03968eb941907e6039417284410892581c088828f0caa0a5c64e928281cb0fcc08180e50d9a11c214bc6110d9a1b1c93d956c81cb0fcc172844108924ec45ce960702220a5c0724673820631b232ad3b12ada1c7416746518b66388c6ca43e7a822506c1f391f68c7f1ed41d18a628a6701cc2488de687e7040c02f869d0252186c5358c6d0f02239c44487a90ca10d6614a8f08869741544238e9a867b4b646ef8e0b083631d208bc5c30026045ca854213ac2256d42d5414d8eee4fe2072c71b2ad9017e081805f07e60d6202fc05f07e60cf202fc0e507e6017c29987b680bf028c0a680e507e6040c02f834b0d3a18fc07283f3029a1b6c1ed861105ca2d1455e87b10eca1e044738889108a09f421682132aa231949bb8c3c84272cec9bb8b2c80bf1b6c1ed82e5157a4ec446f83a90426017a31fc14d01ca189e1ed8838829b028c08183f32762237c17283a90636483c57c405f8b7e4c9c1d493b111be0b9418d91dd28d6017c57c8041029a34945dd8b0101520f5414c43f3810203921f3c0f50e564ff43c043598f620e8c1ce8a44850703d4a678282867b1ea457842b5a9024f12072c3f301ca0ad4013933f01464ec43c18757256e1a9a15ac0a327620b94072843f0c220fcc9f684432c0e1d5c19e8a6b05690cf63c184a115160b7c14780251fa235640778ffd0caa1de215ac103148e1a7405182e527620fcc0728adb0f02239c44488df0752110c21686cd0c221d5c07583f7067a448c2c682b50b7a2f8a15ac2e507ce0ad431f433d953e4ddca1140eb87a60a445a240e587e6028c36693b105ca040c07580e5067a237c52383a9004e196c109c3f7041e189c109433d87e6039401380a30d9a19ca072c0eb14d603ac2b480a305ca0fcc32d8103276218443c1875706b2377c8e194850ef248cc072868d06790f9e344821281d7028c17283f30cb6040c9d886110f061d5c1ac80eb0a42009c1f3946b23ba0cf43aa877318a61a9a1f3c3f301d6009c1ac80a30d9a57c2075c3590206028c1f982e50cb60fdc21693b12c0e1a7456d80eb0752291c46f878111ce22241f391230b1a1b14020821287cf2a7c8ef83e68d8b4774a35844d1fa22dfa075c35901460fcc17293b10c22581c9f58441238652143bc923301d60094346c71b19411a2693b8d27059d19ce3c18ebe8cb7314402384ac8c7f41c4852825321dd0fce1b580a305ca4ec48e1863f07e517060f881f911c111c63c183dd1d7d0fce08180a323860b941f993a523ba0d64a0c8a4707520b94b0387571cda16cc1ee847100824ec446f872515f111c677390611fa20efc2d7444782b2072c09743f38206028c17286cd0c22581c3c18757088211241ac94190a36320c97683dd0ef246ba1acc0a323860b941b793b086971ec4339410396be021e043926706b21d4422f8d710696040c21f844686971ea4a7f410386b20cac04392670ea2117c6b891c3014657e43a68757290a1d4c3a387a30db60f5c081834b1eba283c6dc871d0f520fca081d419010e0f5c1b0839123863c5c3d491c3290a0d6419594770d3a1e044738889010e499c3a8845f1ae21b6c1eb86890206508a1acc08707ae0d6432d808707ae0d7c2e087a929fe11c2344c7b5170d11c604383d706b211c432dc3a7014511c623894188b830b9402586db24ce0f5c5f882d10b8111c68e193b105ca18443c1808707ae0d641af94850db61d5c78b8c8313622d147ae925d1b72052c0a7871d14ad0f861d38cdc841f2acc48b40878eae083c1ec8e3d0216041c095835f0146232c1f087530e9a1d1c17293b10d9a021c04087950d4e1e6c2dc84710e0e2082312c08123ad0f861ec87510c26185483a4245848a3834581812524f1083e107836ba90a470a107c36b041e0e9c48d420f86d60e9c49088a301fe083c1f0881f0d4e50741b58cdd0f1a1894195875728d6) (ReplayFast.packedGroup 6 0x38f411a8ad124be2c0c154954d1e310aa63108945047e259435292890dea4b5a11fc2031299085628b832b07220d6c3cb9539006650641c28621042a08fc15480b30e022b4492f82592b050aa6a9c832b06b6085410b82a90e8a51e417ec68528350aa6195866e847f0e441c285171c7a00cca9c832b06b6085435587970c4227d453786a106220c6c7e58c97256600fc7b39559273e1f1457281fd15c2436418180b3220205f42478ff4842b1884101894d23ad00ce28b83850c420e4466e88a307ae00cc4a2820101520854352805d13ad0856120894c8403471c9828ad08067145c1c88dc301fe33741eb8799114646c448d8e3d28320e1431080330e8a080410a823f16fe3c6425184a11556114c1498131024a04dc05c86050d4a2ba45f780db1af20c44884423f8f3208fc0118293055213ec17e85c10dfe3bd43528605238e330217ec797246e2b444bc84a685531a8418d90ca847f25a4abf829905fa2b444be4215872218841c28517283200cc10088a31b8603fc3e28cdd07ae1e643cb891b06562a2436382152b6e4184276802512d210ac77a823f01521c04283423f9712170409b86048403145c45183911b8603fc3e28cdd07ae1e5c8d88e3d28320e14310925d07124aac5448023048208042e086a515d2194c27d95fb17de24ec8748f87208a452c1548403142100ce6e180ff19ba0f5c3cb88a32362246c71e832b0eb60cc4019838f0efe049493c87e1151100ce3e287970be649749558a890d8e008c8968241040212842d085a708a6170447f95fb17de1a9449d91c722d640347c39045047e0704019494594de25124a6d52304960bcc56849458d420c4418d870b0dca4472489c913073e24da28bd41128e625d4a0c851728e60e148eb925529ea302410f88f90252351228bd47312ea0e14a3987af1812087c4a6838528e61ebc10f8c09128a475c36b94191f6618843ac85bb0b16369c58484fb09fe04a476984311a8a534c31685d102c2145c89f4945a8e625144bac697181125168eb83851232087c4a28fb2929b506c13d8433289a18b24a2d4731812506427d8b3709fd24ee5f7844b210523fe3408ae90eea3f8447f8efe92330e7c5084911944a03d44b648ff92124b52002c0051de60aac7e048e591ca25d46948e9491cb099c12a826d1d49238ea66883c893f127ca2b48d38ada52aa342cc3303e6234c3428c0891bb14442b68c1483e707cc5c848d3980a313c64086858d0a23e2465c045139d2306484938d09a122de60e8435187d22b64708726915323bc640477d9816116c60b4385825253a41c247158eba4e4c12247098ebe511a2b9ceff121215ca1ffc70923190e1623383ff18da38f403d82170f521ed4a0d8b79172610d4a57838487ff0ffc3108b9d0b1616ec38a91b1022653642a54715973a0ffc31083910efa1c542dd81f5021a48445f4477d973a0ffc310896f0e2b08cc03d43ff92822e741ff84fb23850ffe1ff846718da0e4467683d719ba04a45ce877d23850ffe636812911e622a48e188390f521ed48ff941b17262e9c38a83fe91532e7463683d7072228022ccc7851679045e1d28598810b021408b48398f063f2477f477d9e2e085c08980f30efa22a43d488389153223445b894525ad20e662183a5170d1ede3ba838f0cfe04949c84715886610c45b546958a0220e495640b5816602d438a44fd816e0c0c5fd42b995d2185c15c4229a83a028c36787b90b8a1e0c31087b704520f6c0448b27119613f4354869525123d148d38e39036a409407187c5149e2274456820b192d08a611485690f6e028c36787830f7222a43ac810d1fca25bc71748a98452478c2bd8b828453028c3dc8783045222a45408fdc91531ee411483db0f6e028c36787830c42230435486951bde4dca114c7b70f72188446e88a923f208a435486952a2922a646e8a810f6e1ee40fa80a30d9e17143c186211f4a478c354869522820ea41ec810b115206cc7178b8d11a61cd472585650abe2b9a46ec7b70f7207d418d85f301461b3c2588783030e188435486950bf6463c1d48233207243e48a19077018e07040f388090fae09a49748ed724ee3dca16bc28f05ad234e09f89c091970b5c74b828d27f523060aa814f1c7122b644e8e97040a353a454c10929851c1e3838e20913f1f0c705487da2a6193485c47b98f72470a435c291078d1ee6a0c84fb03a718840e99418823710cc08d41d383a63b6c8eb80a30d961e0c3dc807b10d6320c1a88357086d21ae97b87650f524bf43da941b1306188a3dcc1d30f6a1a5461787a900f6085c927823301464bdc8eb87b9064a238c6898ba6908f551c7aa40cda6a603340018e6c819b03346288751002e1c0a03dc05f00f64932422c02707b912b62e8815e80f712b403d83a5140901ee3d484ad00f621148d89472908b1ed43d484ad072201ec233947319ba04a4a0d8b9307ae10d41c29521142520f621a85348afb162c19e44ad8afa074e3da8a04819b12b46288dbd1b0e4d4c066801303a605fcaf78f9f0bbe128c91a480f80e64a1a2bec80f00f61ed43d483a707c2228c1eb80930afa284c10e8f3a901f01ec40784670f5221143ac94130f6a475ca0c91f70b764f545098549107a4cbc98694bd01e622e413e888328f24a0c9e2874f28461224591849125ad211603d84670f52)))) (q (q (ReplayFast.packedGroup 6 0x18968cc89c08533081414c92152ae21c0436587268bef1ebc56045c593ae0b0464b43a396fa0e8a2e0c221195d1686086896f25690b360228ce92a960b348d2459d8cba48a22cccbc92535161e0608da88ae7158472545498166029c18f42c5858a0c6a299c0b70f81145e4d88a1b094e39b425443c7878e0bd49dc450d93f60afa27fceb702fe4db222fc6fb04561d4422f44a18eb6422a238cecf121d114e7b68e5d08ee3daa222c04f00a63b42215c4df09ba44d219bcfcf1ce211dc7e640ff89ce1c4a068d0a909b642ba019c0ff01a237640198c27066e581c9338941084f551c036893712be248c486811707c61aea12dc06f00da096c4ad4337925e0e944a940ff81fe034208bcc0312b503fe238891281a304a4068839101fe475c08b820721021a7c19b8787105e57acaba91b2866f03fc3ba81170c1e0344195875b23ae52148408227066e2d2a1c7ccd7113903fe0688e3d0722034408b8207084e10ac3bd845301fe119c1c783f38f521ed48bb8444871f1dec31b8a3d06b31ea43da835881ff03441c881170856114c21380ff040e45dc3bd8385283503fe08b80d1084e089c31c86370722081c1f9822f0856114c07f8db123ae50641ab875b17ea166c079832b071e049475e8db90a0223821c7cac5085a506c2fb838f0569114e1f9811301a1109e1f9839101a2045c103842b2bf6246c0818cdd0f321e5c07991b1021e03fc9318db10d4e19042139177274a3d7474c842d083a0a7c33a8ac5056a11241c7d20d28820e3ca2844499386311c4c883b11eb10ad65b38b8516ee269c5c88a1113be0ad2215c0d1022e0fcc07f8b71283a1a9a1f9c39101a2045c103832b06ba506422484530ef6089c117811106b654e48bb91d708560fcc1d28ff687e70e948ff87a9174e2e4c4d48fef07e510ae08892c90855114e27d86a702422dc2224c11701a20cac1c8835d044e08bca0c835b040e54e42b491d709f61dec8bb842b08ce11241d287a906b30d645d3444981a20cac1c881172832475c27d835d044e08bc08882072a720d6c2b4842b22ee1dec31b83a50f5211165c38ba7172626a45b48fef14e62de2215c79722ee0444a0d842b1b923d943398df725fe483421691dd25622b14298944128a24b5ca118533111910ae3bd8637070b48341c2833118090e16604833183e65104a288c3308b601cc2178f8285172f1c5ac89c2840f0f5c1158cdc822f00cc50640d181a200cc31282fc81a304a4019941905fa0344307833105161b6c3ab84fd070a5214840869f28e6089411684fb022213fc8ee844d09da166c6e4948b286a3bfc44392b10dd247a4a62820681a304a408b83310d1e0e14a0c833109fa0344276811708b613ec24384fe870b12843d5947281a300cca0c82fd0eae0a2c2dd858b088a0e1421593d501a2181427c871b0b3a07646bc85f124b2227a068c385022e45dc068442b88a6526c224811081a316ec0f880d1066213f422d92a128e613f410385d109f236ac2f8910f04e63bb21c2c6db0d4e10aca4d92ce85fb0bf41c24453a936114a27ed53d2a7d13b6a9d94f4840f081c3c444538db618ec3098452822f045c5488ba4894318fc54b448f9e4a3ca42398f2688a71b6c321822d0b0d10ae36d822d08924df21d1c6db0c2a0894320428b98da0a2a103c3a5040d0d663da91ff0a922e4c22d8f8e822316ec2c5811122fa11042a1428b851618941d142b5a91610bc15a428b825250641d1953f12ee0a2c21591d7066213ec27f835929ea10bca45948109750d6627c850109f61b4c3ab85bb0b1618140928d790be24a0c5fa8e0b01e60f7421684411ad20d640ad881e885750641d1953f28e625dc145839103ba475c27d84ff00e610aca7a85110f5e065a215c1f903e213e405c86010bfa180c27d93ab0da61d5c06887f3234e0f7419983f106b237d4215850d160604c4a3c442b929632f4a3c43598da618441ac411f8da6386c9c1811f0495109e30886d3274a3a6432080210bed0e8e0198384832f2d9c508827b134e2ddc2178196871f10340cb43899c8e56dc23684230b510e16546839f17410cc64368a71073e2d9a17ec3a507462972154d1590d610a2e48c89e881cb146c705922b08825464072420384064aaa11fc5c50db24cea019c033070a2102100cdd91246257c66e8937184e0f5c1f18847121900ce094851728320e141c88033040233b41eb88f301e603fc087811319ba008c10b8599158a475c41c84fb042b506c96b88e32881080601987752832145c19583850c420e44100823523ae08545548da5071e0824956877509f908568eb8621042a085c71e879907a20d5cab884fb0ef65364a4f862117de4834a0d81f328a24b5ca2091bd00e622e47ab888f2476522c60442158c4227d411a877506561d6c3c186170eaa0a2c8eb90ed0ae5080628b838507221884a0c803306561d6c66e891b1b8646c445187970f1a03fc38a875d272600942cc8423083a109c3db894f0d8e475c27d8bef040241fc82f89df0f5e48ea100c21d241900ce28b8385072200cc10b8201042a33b2100c033042e145c1c28201042b044c17e42018552188401983910a2e0cac1ad8215070a251411f8201015255cc38d928923c90aa61c886210a2e506401989f52a720cac1ad8215070a251411f8201016e02cc05495710f32) (q (ReplayFast.packedGroup 6 0x2ec2408c210f960f0485784df038222ba1e0c0bb01b603540678f4701b240742b190a71d4e00a42408c210cde1f4440687cd0fae1f3c0279097015602a46c48d8b09ea3fac0c581bd053a39ec03b807503ca33243fc90ab212212c415184051f72137482491f11afa429402490a907821afc35b939f0842473431d44f58f9a1f5c3e58563214e036c84b80d51d4e013c0678f470052018406c901d017613d463090a501d2168c25990ab0b4a563c76481871cf60f0e1e190908b4701e403b82a7030e492c84844f5814e02a405284dd09b242a485592bf0b4a13d48e8456381b6425c17180d51d4e013c0678f470052018406c901d017636246c588512152137443690ad08f630843e5926918c222bc85281c1037a42bc7f5866f0abb035406c815901d202942d1854d0ac6157422e84111d11168e07480d501b2029c05293ad07060e2c5a589890412471433885a3225921b642890a909ba036c84b82e301aa3a9c02780cf1e8e018406c901d017621cc43c934b0fae19bc0268029060e18dc4368235054601e46a484b11f7214fc3f8487981b240740e090af0bf63842439c0d9203a21cc0e08557215d21ce42890a909ba036c84b82e30dc20354753804f019e3d1c03080bb26961f5c06a8ea7019e3d1c06c901d01b6425c05283070cde18dc026886d00422db4352486d889e35dc25892931f7121469c6855b271a346406a8ea701b24074856854d01b6425c171804f019e3d1c03080bb215e17d426f81c115da531c0c3818b0b1e4ffc7f5426f84de45fa423cd171a2a1e6a24fc1d92b11021e8c9808680af015c98e438f9f6a39e412b8fbe85af00cc23842a1984a2ccc25b8a84847f54644c240e3a45e0162044c6db0eae0f6c04488471c7244ec07182d714fa3f7411f874918964924059863b05420e3a16bc49f0c224fb4b03822505ae009224fc43f093d211e0fa9394907306fc45748298a2603d451448218456498c5ae804b25c5117e35280810f6231c46a9845e903723c499c879a8fef030c57647f389f62fba3f8c63708951dbe3b7876715e50d8643a814502a20d821e3c32d078d1c460198aca8cb730a4606842f17b917b62d295a48ad710542598cc5292a01da29cc53908a100160028f3080cb019465544f19b625822230c58f0bcd101e6478461225e193485343f98b223a121b3c91113d10b964f0900515310b7e83c90fb05563dd212fc2331af609261248a43043e27a2124ca43145d04160108023020a13fa0f1c01700461e1c8ce82df03c609244cb88150f0a1d243a087830f0e005c010802309124754830894910a211d43f287250e36359443c867f0fce19342b542498e2e1e143c19347049a57749908249103619143f3805910521384059830100ca12249e992dd10f2252427d80530bda1cac43941e385be005c8ce87830f0e008401182e503c61c2c27887112bb650bc762865d0fce016440d9209118a217c83087f105ee21444148473278e21c43f9840700021fda0f1c2e505be005c8ce87850e921d043c180210046097c98e81e323aa41844a4867f10a211d41b3425f802e467417287871052265c40a87850e921d043c191d50cfe097c1b3c6a70fc90b9600b919d0f0a1e0c0108023268e4c84aee8249103620a41b387e700b202cc05b830125ba12248309209270e21e44a488510fe212c402984dd278e070c98f87f285bf005c8ce878707f2245c3f340eb8db6184455e829105ca03ac16f865a903f08ac08147c59146017238ec71d17a919ee909867b07a23a7a38ec7af16b514f69e9853d11e20aec38d8af48a7b138403795ed051a14f22e3c2b306e21bd403784e1270e1c6c92c94190a0214f609280b887d32d9c5ee8c0514e226cc58e816126490dc6652955e862f0fa420289348567207c41083a906e21bd440f86370f8a020434f8e01148e028c18b9289287a0b541598839122e0afc93a8a4b08e2114c12e84e11afe3a2c0c58e7c85671c74159956c862f0dc405186f5148e207c3e2869f1c020c5c3c1863701021d5c38d944b2516140406c956d240a0aec58285c71072245c15f84710a7a174a1b8c6f5103e0dc405584a7270e329418b83a9148e1c6c945920510830f3441cd0a5105f3ac47664371903e0dc4410d2132abd0dc640f87c50752291c37a9289109e0204a1e86370da61d5c392871b09c214144b2899f2ada49644b183cd1efe4dcc8d2911f1d9a44948188371199a448a40fc6d32aba465c17247c581024ffa16ac3d30da639dc148871d05a90896116822500491f0650a805a8f6f00cc523479784c609e475442659d9a429413291268f1340fc7468265203d1dfea3783ce8e2b0f7474383ce8deb1b4c27086fb0c2232e437a8821283216cc280859b12564e6c94281c92b8d1c4e5e98bc28dd34854393450d9dbe456c13b90fe86270c4c28686e88e031c043898eef04be3aaa389c27704ba430a380d1111d86099484d40ef8eaa4714077959c8df74f3455294548deb184403786f5283224ac6bc46f589c232e441085e129451ba6a9286e904ee099484c46e99d82097c75446d98da64a2c90786408197032ca1e46bb97ee30143778bfc8d63014c03384d525511a866fc8a5d0436282a342d0ff216a097476f46738e9a1e341af466f91ca2be21a0c3412821194ea288073288118fe62c823d15b9) (ReplayFast.packedGroup 6 0x11ec84b90ad05924dca04fc9c9099236246c58867057a0b3484b909101a23c4a014c31b1fd606840cc901d01fa3a9c04f90a70096021c6c48d8b005242b429f9373098e112c31a863913ad00a603580bd030e17cc006802900ee42a423d8f050f9a1f443eb880d03ce56440df90af214a13947298c5d06eb424473d909680ef138c4e580810a0d00a601480bd1b12362c25884c700ee46943ed90af101a564218dc199203a03f47538029017a027c853804b010e16fc0c385f3001a39fc40588090f9e1f5c7828077096204dc8568605090a11ec27290b12152141c8d0869f139506660fa808681fb027c07e90a6819f42cc1719096813f027c05e80bf019e3a9a04fc671013e074c084cfeb010e17cc2408f050fa2203473f8552813f03842168187010e17cc0068d891b1607440cc81a1203a04248548473063612c425990ab250a04cc7538ccd1e0a42bc3e587d1234a1694934880d240e4f4c0f382950d6a027c6ea84070a9a316a18dc0350632074a084c199203a01ac0708035030e021c2f9800d1b12362c18d84b100ee1f6c40681e7038206fc85790a50ac213bc2b9838307160fc408494b119ee03c436e431b833240740358035030e021c2f9800d063601dc3ea87db10aa20340f3809f038206fc85790a509de4afc7298c93215649c466f431b896642aca1991a909c6021c0068d89034239b428343199e0a02f4663431185b602e211bcea71e0a325c4eb92c11e8d058e99689d6822f31c47a34087826e021a08ac34f24d9022635486912161021e04390a7215a0f0475384810f65021e006804b010e42a408a8137215a045c857854f0111045e24f8115826e045204ec6a70d4a1c9404e41158a9a021c85490ad01fa3a9c08a84c9097a3d1c18390aa822b021c854847b02c60034a82841b21560c1cac98f4710ca322c6a9880d203a061cac89527215d03f6025800d00b902de324870b2165022638e847b0879021e0b1808901c2006600c804b135e1064226823716e2021c1ba91990d3e0c4418d90968033012c20c844d135e01b400c80b12c0e424411b846906ea376409480a3022d022649380fd02c6012c4d78419089a36c409b8089016e106408a9053215a15e410d8a68816f106400685d51a4a325c18c80b705ee39ba1e0c00d1969074e0998ea682db119c0e94163801a058c1e090a702da42ac20a8b072a4e04dc85790a90a5a42b42398cfb0aa704c480e416d82c600340b64443a84a16021e0c163001a2c1c854853f215a15040258d891b16528c65385030a0a549c94284e7215e42ac2a783c1160a33a47a38307087b017475343c1a16219e4323869d1865058e0068d891b1604dc21e81632152138c1e0804b0a76131c221938d239e142c50b802715fa017428cc9d709eb1c9433743c19b12362c6c987450ea614645e04163826e10f485683c1214e364c705851902c50f06098901d026e42b429684c9097a3d1c855841702663a9c23d830719f6153424f90ae860f11ec0c8c3ed1e09058e8ca90a908e61c742a785e7215d033e0a2901c81770dfc7f540ab8316163c65e8fea813b18dc33740798ab2154c8f6400d8176036c06780d5212e3d1c7538029078242cc006826900b6414c183871b00f249d431b86a880f30f0485980db212e035475383070e361974353400d878242cc06a8ea701b240740678f4701b6425c05d80ab015202946c48d8b0f961f343e788550fae003404e84f3215a158c7dc84f5215e01e40b190a7090642c438d865d26ae3804387841121561aac25984d70931058e29f91a108324e341c3804b0cda199c8318553032101e6753804f00520184854927501a211f429f804b18c2161c85890a5212201e482992e902c612c40c3818b23ba492c7f540798fe218dc258939f054601e227acea709e642b401485fb09ea42a493a847d009642c438d850309624ba403c905305460a9c31b939f212113d627990ad27821554853859d090642c2279c481090a11ec85390b1070e42a204ec1c109ea42bc856848108f61afc853400d8f9a1f5c3e5926910320f0485980d51d4e033c7a3802901b2407406d9097017636246c586b7001a027404f81c1037e06f485790a51fd613cc6978abb01d2563c1d590910b4642ac88684b320a6429c2ae86bf9a3242a2006c0db212e033c7a380d51d4e0f0485987cd0fae1afc00687d1101a036480e8c9709621c6c28185f30ff3103c0f5400d801a4ba415182a720a6393484846bfa1561fe435f90a88ff31adc85687cb24d20f0485980d51d4e013c0678f4700c2036480e80db212e029c26a95932b8631842a6854f0c8a42948578b530a02562235fd0ab0f9a1f5c1e090b301aa3a9c0678f4701b6425c18383870e36429c35f8b648d6f02ec0678f4701b240741e090b309ea158c09b8fb88ac71f44406818f162513d60e081bf215e42942ab8bea8783035475380cf1e8e00a405d8563078249d402d83c12152137435b90af01b6425c17180d51d4e013c0678f4700c2036480e80bb0f9613d445781bd1fd50f061e090ad0d6e42bc2fd85551c211afe1868d428d6f036c84b82e301aa3a9c02780cf1e8e018406c901d0176137c0e0934b115e1f5c40386b71f72063c6a4830b03c91ade1e08671826e42b21e0c563214e036c84b82e301aa3a9c02780cf1e8e00a403080d9203a))) (q (ReplayFast.packedGroup 6 0xa2214ec00d1961057684b82a3009a085c00c8fb904fa4e7c90a8a03040a259c17886390c660eac852815d215e0a7c07b82ad104e20d46f992c5053a42ca14fc0dd20c21b0414ec1d1014109fe151804d00323ee401882a721224d349cf8205067e54e431c863301ee2a4c14f80dd20c21b02121c41b26c246a20efc1392039070e07784e1097a03046bf901c81df070c20d84e9239e38044848019001a36246c584bd286630b430b80ef0bae1414a428f230895070e25e8909001a38ec8d4410980323ee40c680df0f961f340b487d702ce00647dc818d001a07140e190af214a13ac94f80d706e903469ff8a7b1d91030685484e1001a36246c5810901a23a9cabd85070a0a42bc0608f470076023c9918d3281a3042485484e100323ee400680550186077c3e587d124d220341218187031e3d1c046956f16fa4eac00b85a5214e49d425480d1082611742a681d11a5e392c942829107a63752121c4e1001a14142f985fb03ce070485741df818600647dc802b00aa42a4270800d00b649d423e8507083642c437384f4821342a40ee80191f723fac06f8189037a0424753802b0186077c40588090f9e49cc02d816702da49d20efc1dd2152042475380c300323ee47f581bd03122c4a084cfeb09c20064006957b0a0a42bc2ff81091e8e00ec399808c833300647dc818901be42b40cc8adf1d4e074e0cf90a6835b4a4c7a341a7801a4a1427080191f721fd43ef81a7212e4e2417a8d6a834f00647dc80df037a1fd40b3858f001a4a140d090b3022e429417d81a7215210848ea919b0c2e46620d3c1bd00c6014c26e824283430bdc1819097022e42920cfc41b00824d920ccc0191f72030cac88cc9215e429c68c91972152163c23d837e82db163c8cb4117818e1452060c4db09c217cc03780191f7200340388031022e407430181c9144642b416d854f018202540e390a505f6093c06b80e92122425c153816d00ea061c0be83ab02723a9c23d87c10f9620649348b4f267905b684890ad00321f643ea92a710323c04853841b232e2a9425e8ddf0d5655b472881cd20a50306856806109c201bc00c800d02da02f40608ea7212e02849c480d7216642943d285d9214e106c8cb8aa5097a377cab68f7082db153c26d80532552531c953858f1e02465c853411780c2136c02980191f7200340e080bf031e2bb416d81d12509042600c8fb90062018426d80530be6037c0e2818d01fa42b4301901d017e39fc5ed8aed10120a8c16d927302ce1f7c2c783ab04fe557c91c909081fb00647dc80df09b6153c742858f232e429c070cf0129322b7a043c54f00ef05048564029a87a01ea00cc0772152006409b80871b12362c271802901c216ec5e685430e8a1d4c67f40e181c200648538137215a04cc753848101f900a603b90a909c600648538137215a021c2f987d111320424234854d02663a9c240858300521a748584029803204dc014808700ee42a42348bcd0abe15840708d891b16473408a807b0b7a4eea084c7cd10b21f2c03b90a909c600648538137215a00a40068411084242ac09981311d4e4074027848101860424858811718e2141c9138f470e36425c259829d21660b8c5ab81df1ac1045e00c90a7010e04dc0998ea7005e42b424084b109f610ec31086a88213021c00c8017003a0384340810909f613c40444109826e021c3408019214e42b401480772152108c71381331d4e120421090ab084a138c0068c710a0e3d1c97f87f3096605b45db40fd8052021c0068d8b1e0a3d1c9f880fd18e102ae0178c2080ef021c03b8019026e382c29690a7215a11cc01485f3001a04c49ff901d1fd604cc753802f0186016c3e687d110b220348398e7f0962045a03bc029010e00346c580ab00ee3d1c9f880e101fb2a744a340b7804e469203bc0ab010e006403884fb0b7a04dc85690a708e604cc03b8ea72156134405e84d50d9e34ec32280b6815704dc8568019214e11cc014800d18e23d1c07e90ab096604cc753829d1e0a0c1c3e5854f10aa04c48578e69203a076405540fd801a00a46388f4700ef04dc8568019214e11cc01481331d4e3c143e592691e0242bcac781088033021c00c85b301fa42a403b9197215503f604380190b7a150420c950480ef074c014800d0032133c7a38137215a021c183854f0bf242ba00cc137215a00a404385f3001a0064854805316fa3d1c03080772156135407e81331d4e3c1405e83070f961f442a6854f101a42bc27285fd03b240746df8e7f1fd601ac70f80b907e20b6c41c90a481fb00648548137215a11ec04f4077803242a409b90ad241e3a9c23d920f1d4e106c25e802916fa3d1c00c90a91e0a1f44406889900ee14b4a824077826e42b401480870be615fc2a780e1026242bc9aa8feb1cfe407200cc0e1026e00a404380190a7601dc27d95f7011101de0708029003214ec8d0938d0ee6138c025800d1b16272c2838fe3124e1dda021cb7d1e8d00b60c5856a805300b485380291e8e069c80e819f1fd606f40d680870b7e061c2f9800d1b12362c0998ea7005e030c0f3880b0f9e4dbc02d90b1090249d458290ad09c6141c2669372805b00a47a381a7203a067c7f581bd035a010c0c38087001a132403b802d013f483c753402da15217cc6c48d8b0186079c405880d0f9e027c829802d04d2) (q (ReplayFast.packedGroup 6 0x490485840098f9a490c3e588190f9e030c00c8fb90056013c0ed800d09ca467c84883df012a42ac03489c916fa324c3458c5d0546061c859927105b6425c4748065050e394400481bd15ed026607790af013205c40ccc14124e905c685784e50bf60034282850b096203bc04a90ab013242a420b84d500323ee426284c91e8e4a4c3ea88550932050404a8d891b163a9c23e90b10e4a1c6c582866f24e2013431b82bb273d03be85780191f72003407781711d4e00ac061805b0f9a1f5c27285fb0a0a12c426481ac82e30a9c077c27f01dd059e93b8ea681df025485580992152135420b8557214e17ec07787cd00323ee401b805b01f903be9c780952156003427285050962118424b40998032003404c40c18bde179a04cc55509de17ec28284690bce16dc5eb858c812b059c0778f470132407400c8fb9031e02548538037011e030425881411d4e49d418c4167811e156c4844109809e03f60a08ea681df12fc07740c99a664c8c06440ef81324074047800d018224242c48b06813304f404740958386023e00c80ef1e8e025401d80fd011e429c2618242811f04240c380fd084213a404c8feb011e42bc0e280191f72037c0778f47215a2b7c3f5816902ce163c25f84a6821303bc7a38095007600349b340fd81de3d1c04a803b001a4d9c04790af215a42a404a80191f7202647f580df030e03840e94095811e42bc04c8feb01de3d1c8568489001a36246c58ea7039a03140619097203a138425f8289058642a423d8095030e06ac0d480fd0e46142204ac54f00323ee45be807b214e14bc2218f00811f03bc7a384bf09d600647dc80991fd6037c0778f47215a00340cc90a70212024404780c9030e005c7538adf1992129c3f580950b1e2c62084c0191f720664853803709d602647f580df00c603bc7a390ad001a0a8c084801700760114253948d1d4e414c2c786ab009e12041bf901d054a0b6c146909103fe0a1440e87cf0f7e016c2098289215104260cc90a709d600647dc80991fd6037c0778f47215a0034046818715be1fac0b48109203a06ac0cf93870b1e059c04a87ed02e1042600c8fb9215a02647f580df15be1fbc0ec8108833f0f6c6c494ea833303bc7a3800d1b121ca426095b51aa605d61ed94ea82e304e4753416d81be06249a787de813303bc7a38489001a36246c584e1097e05b48578099030e34cc04693ab1d4e073400b80c5018612a484b901d0da20b1c8d381fa813306642d38d8b1b1200340778f4702da42bc25f90ad013205c40e48d3316fa40747538ccd214d02660cc80191bbe00340778f47097e42b47dc928501322df4a1e90a700f614bc4e140998332362c6c4800d01de3d1c0b690af097e1384856806f0912066c0ba901d03820264254819f1d4e030c0e6419f8d560b6c01d80c9004a0a8c14681fd1942424414291bb034102662fa80191f72104420d8421214e42a429784730a9e02620cccd8b1b1200340778f4702da42bc25f84e1215a00647dc956f10ee46a4253819b214e42a4208901d0a5e11cc67d416d897e16940ea85ed0de655bc01080170c3a068c903808f0da236448d2930081df006403880ef203a067c857816d1fd61694ac78ec907aa34f4972416d81de40740cf90af00323ee40c790ad01be06f40ec81090fde2b7c0cc90a71012465c9398f908213202c0d340efa15a01bc00c8fb902723a9c05e80ef215211ec782829f1fd60634664810902da429a14fc1391d4e42b407790a908f63c143e8889909120a7c85780191f7216948cb8719214e15342978c0081df122409c829f215e3a9c85680ef1fd616942fe85e881df02f400c8fb9031a332407790a6854f0034692429d8e3642ca0cfc489053e00647dc8031215a00346c48d8b017e07040c785f518aa079c258819f1016429c9538f01053a42a214fcea7017a073214ec42109d2473c7008909286646a42838505185a185c9838b6317ea41a42ee85b30eaa0f147878576851309fc80e800d1b12362c25f91a9084213a448493c70a0a4c1c5fa898f004e4eaa13fc0c3017e3a9c11cd2771e8d07360e690aa817700647dc81cb03a202ec80e41cda15a3a9c00684e1039a141400c8fb90056003425884bf097a3d1c85384810632061c0c7818d203a07ec7f541cda15a00647dc8ea7039a12f47f284fb214e120429790f716c907362708ea70032003411c91971bbe07342eb42398be642b400c8fb90056429c240852f00b61f2c3e8926911323c042bf90a90a9a24220e6c41b01124c1c2cd844b0c66275a0ddc0191f7200ac27084e3215642a423d854f02bb0fb402d40899d4e13d402785f300323ee40068d891b16013431b80890e4a13e427d871b0e42425c0ae844b06d2113c57f89cb21661e6c171917d083642a4674854509ba3d1c9b58d7f0bf6407485781c1031e1fda044c6370111059682982ab212e01c41f5800d05e249aa005c00b013d057626285050b76112a005c0191f7200c400683191e0a236c25887cb0f9a0a8c426926902d2490c13f909700163fac06f934101ee14b419f8f07047232c431c80191f72037c006829f242a280c17883ab0d824a140dd81648017425c151804d124e00647dc815d053a42cc14f89cb21520a24208800b26b2073214fd0b30d0218ccab68aa521560a7c854841909c651ec8d0429f882e) (ReplayFast.packedGroup 6 0x1ac04b858f03a203a49ff8ec90daa0f5404d847308fe42a485884e3017202ec653895713ee034205dd0ad0012429c04a90ab00323ee400380871fd6019c26b81c1001e019475380970b1e4ffc76483d503ba49dc69e409b800e42b42fa85c903ba2efcaf78604812f42b404d889500323ee404a90ab000e002485380871fd6019c26b81c1001e0194753852f0bea10540068d891b1602ec669857f114e11cc9c78096817707442e480951b12362c2a6854f1c9642a4271919508de108c7eb94350d321ae204dc0952156019c00490a7000e135c0e0800f00ca3a9c20a800d1b12362c93488551e02025e24b90a9096212cc2718b070a0e03247a3408781be06242c88adf00874d24665400f801a003c2a680431d4e01dc7ce90a880ef021c003404380aa003c2a68009214e02540068d891b1601dc24192752162138c23780430cba141c33090b303c233fc17782e9214a084484840778012003c2a682db214e001c00680972152138c8ca801d00ee02e204bc09705b6025485584d708ae34ec32280cf212e026c38f80fe813742cc32386eb2162010c5b24077812a42ac0e8959b0175003e04b80191f7200248538037012a42ac0078ea700ee026c854927502b9026e16d800d09c6156c8ca846f0e3a00742418cd12162429432e82ef216501de0ee801902b1003e067909705b6002485380070b92025400c8fb9001e037c7f5806b03a205c44088ec91a5e42a4a33871d08e601da007c0cf212e240c829809b012e002485380070382025485580191f720034070909105ce0ba40ff90a52166003c3f0831d101a01ac03485f31e3a079a070c0cf212e0b6c00490a7000e00647dc806d01de42cc17790a503ae2044854816301c201da0b1c0191f72061c0c794371e8d03be04a90ab000e135c00c8fb901420c740e885f31fd606241fc40cf801a0b8416e82e3214a4244859806d0fc1010e392871b019d00260218009012a42ac00384d70382019c9078ea7009e030c0778feb00d6074407e90b102d242b466a81632152163c20b8ec902e21fdc35885cb254e118c322809c82e301ac00682db0172139c85982ef05d20f0c85241698186013c04a90ab000e135c0e08067001a17d40dd83110fed058e021920f1d4e03f485880ef1fd6030c0278009012a42ac00384d70382019c66a90a902d2116c0b187f726964c5c2f985cf271e22ac73484b10a061c5c38d86f9216505a6021920f1d4e03f485880ef1fd6058c04a90ab082e010c9078ea701fa42c4061804f0012001c26b81c100ce1fdc358934b0fd217cc953938f10a6118c734849d0bb612c4377829d0a05058e0e8806b001a0b6c05c84e721660b8c66b909681fb121423e90ad19aa42a2077cea7018600647dc802b009e002404a90ab000e135c0e080670b22332c93f81690fb6125440382db03ca0c2484b8cd7238e058c15180751e8d010e0048043215a03bc7f5806b03a203f40b2c0952156001c26b81c100323ee4006804f0056030c02d87cb0fa249a442a816b101a0b6c0f380b909ce138c85990a9082e564cae185cb0de21272077c043215a001c04a90ab00323ee42c8809f86fe03f204cc54d2719010e0048007038200647dc85f5013e00ac61092eb26e9002600c8fb9030e063c0214007a15e026404a90ab000e135485484d92166002485680191f723464853852f03b215848ca859d0042151c8588bc708ce04ba005c1711e8d00268568d19214e11fc0054007800e42cc04c90ad001213cc75380ef241e429a077c007216602648568009215e11cc23f90a9001742c42b0859c8013001c8598009214a06fc04c90ad215e0254855806700323ee400680ef1d4e00ac0618c2102ca1f343e882e105ce1f5c40690971a02002c0ea8f471fd60adc0c48cc91392429a077c0072166002485290af001a067c0d080ef05ce076468041a1813242bc02990a90ac242b400c8fb91a32465485385470a5e24f20cfd0af017e031c7a3909700d2076405040ef800e42cc00490a5037e02548558067001a4d2c45787d7100e002c9298f46801706fc00c8fb9031e352408b82a31e16425a003c009214a06fc04a90ab00ce00647dc82ef000e429c0778f47006202fc005809f02cb013c0cf400b800e429c04c90ad215e05940058ea682cb03bc7a380191f7202fc00390a70012429417781bf215e025485580671a3242a4029934b0fae4a2c0b28d48833f48c461040ef800e429c857800d1b12362c27289c916fa13241ed8663234a1412003c009214a0bbc0df8099215a0254855806700323ee429780651d4e03bc003823902e312cc59240ef812a42ac0338099215a002485281bf05de019475380191f7249dc7a380bf096602ae63c934a80cb013c24080c3246202aa004c09903ba00640ac80191f7202648568009214e14bc85780952156003403290b3167e324c7a3806b09662c9406f8fea80cb00647dc8009214e00dc85781db001a13948cf909103ba025485582e900ca317403580691fd606bc2e98f4711fa12cc33e4065812a42ac84886ad214e00647dc800d1b12362c84b928b20a607fc7288b1510463d1c0f4820d0962141406485068013027c8578099215a0024005c47b0d7d002606180191f7200ac85781db001a13948cf909118421f343eb80091e8e063c03a8e7b05460fac84b800b05ea))))) (q (q (q (ReplayFast.packedGroup 6 0x4c404b403b810e00ec1288095013201940858a51057e027c757826d20ae4b047a88d2f03163fb204fc25506ca098454d8e9d242a3aec1d68d2f1d05026601d80870722026452a814502910266998803b010e2a0404a810b0806025c438809f1d5e09b413c90570132433204fc87104aa098c1308e9d1df202661ab8cd70e4a2ef416291a6812f408c1308e90812b42d41308ede80cb00ec1c893b91236019406d849a811733dc2b34065872254e4043813314a900ee043839117020fdc01d891b00ca4a2452a408995e60e645d9406587a2126c1e3403b81122e0438682fb05ea017401d803f059e3d04045839f00c9022e4f2839513dd0226043870d05ea2942043c391148e021c98c932105e6005400d8023270a0f5c8e3408784160e445238087277202249d9809504da099c045408984160e44523808727720224045826704ea0254911928b012e0c0476f8ef915ea2ffa04aca47072241f404a83cd02062ae204bc20b0722291c04393b924464a2c1808edf079a028c55f9603061a100204ad4fd20fa1ee41e6408b84160e44523808727723b1c87f928b079a53f408187b9157102261058391148e021c9dc827304da09e488c90d721fe41ac32f8659079a488c88d83a525fa0e7405180af015202cc3d28a9b11be0ffc3649603222e0eb411a85ed1fe5021e1fb9225123501de248916e80cb00cc1cc89e28087003c6194029926234b401480431df609a4846404384ee09ac7504029a23a3b2c138906e8033006c1188dd902520fdc0838426801f565448e400dabbe449a005cf29057d002605482f71715001e0058ea70012003c8538029000e12042ad90ac800f00a4004855b0052003c8538009000e407404a90ab00323ee400690ad1b9a14bc02184b109663d1c58384b103ea2f1c065807a808700a400c800f1f72429c856852f0016048c09380952156010c85784d7082a3a9c0158007203a10e442b885d10aa1f4c24b8cc51e0a163c7f593791e8d010e0148561001100a6003901d0052010c85781cf0bfa5622014c009005211a4211800f214e002c7538007203a006424090ad0c062f2c9bd858c808700240148469002e00647dc800b1d4e001c80e800d1b12362c03295491e0a03147a3909711a2010c4c78973036208da032c0952156135c0328009005211a4010800f214e1054003901d0f96215424b8cc50b1e3fac0e4817f03ea1732032c009005211a400b800f214e0254855800d1b12362c25884b3010e3d1a014c4e30011003e00480990052002c004800d09c6003c58380890a0d003e6c58d89001a00240328f47271a138c04a90ab00520e1c85984d9000e407400c8fb9098a131c68c8cd50abe42bc00785a90baa01dc28585f3234e022c7f5819d27fd022e06f818d07f101de005851880cb13240238086805300248d084e32162249c20c800b1d4e001c80e81cb1a3203f401480650142325a032d0a5215e42cca3d87a50c2e09640518c048053002427189270016001c80e80d7192d003e98a8f23130d002e00381de8013001c80e8139000e40748548ea7001211ec09e90ac801300647dc802b0016061c0048095215642a420b8053000e40740338d891b160644ac988611e8e21a4921819b0fa63facaa480df018a1ef407b90970432263c82980450591002e0048007203a025485590a9082e00647dc800d02723a9c09e802b215a0c1c23d8f472b2621845be886510b2429c44c958d0a5e12c401485808013001c80e81cb2152153400490ad0a9e42bcac490a9001242b42a790af000e17f480e4009800e04f480e400780ca003c00490a7000e025485580191f72002c7a380bf09664a4c3ea810902d5002e0328009001642a40cc80768017002c045806480ef003c00c8fb90012429c01b800703820254855827f0d624a9c3e7805b2b2601dc753408b812a00346c48d8b0ab6465421180170042138c021808709961e6c0d18d0f1b4e022a043c4e300862c1c0468ce92545010e26686631bf5002e0058065012a42ac00490a7082a001c00c8fb91fd6164466587fb03d23314217809e801700647dc8009214e00dc00380952156002c7f580df0312164402180f88017019400490a7000e070404a90ab00323ee46c48d8b001617cc04d8f47012e030c0638ea7212e00ec1649373058e021a04bc00b00ca050404b409b8966406a04bc0650bfe17cc00780191f7200248538037012a42ac00384d7038217240338ea7009e1fdc95481870f9e4ffc02d8d230b5249d4293919480170194007809521560024853841500323ee401b800709ae0704033800d0016140c28584b109c642a4029827f2552216c0cc843880170744005408783464aca005c065001e00647dc8009214e00dc04a90ab000e135c0e08067012e002c04d8f470156021c753804f25521f3c02d92750ab61632055c0c302cd026e032800f0012429c04a90ab000e135c0e0806700323ee405f84b3021202aa005d0a7012a42ac00c8fb9001a374c4a5817f26f6004c06e808d0015025e0358087030e019400780191f7200248538037012a42ac00384d70382019c0068ea7009e030c0b292a9090649d43f790b10ab62c1c07d8725232a515c19f92130cdd021e0a08065801e02548558009214e001c26b81c103ba019c00c8fb9001a36246c590ad0a5e019475380871fd6) (q (ReplayFast.packedGroup 6 0x13ec0f881f512ca03846338bb3190a30744f084910c1a03ac3b78af3105230fc6d78e0281d700cc0949177115204ec89840e1a66a17f4619860d0dde1ebc5ca89df011e1abc09488c9158236bc41f94a6811f2eac5ca8b91095a2dda022c7570da62fd427d84f90c02206a01fd0fb20f209a476c400b89f604243ab81231cda002c0478fa30da6184407080ff009a18ec0408203007e0124022822f01d63c4423796070be6140438d956d0772480c08385fb02860f743db83bf17a249d4222927d08a62d6480482ed0856018405f8aec820f16cc30285e1020d048e369861101c203fc026863b002e3c4425395988217270c4e389b9010e121a084c6d30c22038407f804d0c7608bc0758f112c0e1e0c3ab80810a021c6c30185fd0c02469cab68e5b020f02e414a83dc81ff038430886d30c82011c0258041011e3e8c02f8c33002a4aac31e80eb0026002c788846f0eae1c6c1b7956d1cda03fc04080f981f212bc1df89d902f903fe3ab86110da6190431e836f1cda1c6cab6850101c2012c07580131e22581c2fe8081020e00e407f87530a55041e14a81f1017103fe1ee813b06b903ae07f808f01c208b430886d30c82011c167828d00be0b645da87990f621edc020842d27d63e8c61980eb002a49bc0058f1108de581c28080b903e218142b482a12406116c1a540ff811e038411686110da6190402382cf051a18f4b038d790bc20dba070d19d01c103765dc8a19136601cc5e386d301ba43d453840e181c2480a077d1ff07d1038607785ff01de17ec07040f9810e0d2a070c0e10e361d5c47880ef01c2023c7d1800b0c223c4423786d32ada36e4280925d19d2180c07c808101fe0dbc253954f0c82008415d921306a238141a6835729f6060c5ac8779006611140038bd124fa114c525882f2012045c215806118c2201a07fc611011e3c44ab68fa301c2002c237960701fe18dc1028f931fa203a429540ff81de1844431858b1d3103e63698e5307721904ab0841b27361132077c6111e22581c077860101f203fc7d0929f049e55b207fc0ef01c203e47d0871b1b7203fc0f8928481ff023c7d180e10e3655b492e8db90eae23c4077800b0c223c4423786d3052a496407f836f094e553c1b886410a862e3c1a882d7021503fe92c956d052a11bc43192a1089a041a07cc5fd01df038407c86050e3603fc0ed80ee81ff023c7d180e101f21c6cab68db90a021d5c478860500161844788846f2c0e1b4c07f84a50bc202e492c8293020e044422641078c22581c320934d06a21c4c23880330ef103fe38d8db92ada1d5c47886110f061b4c1b784a70be2190405982bb12c602a465240f981c2023c7d1800b0c223c4423787830eae1e642df85b30b7603e4ab68db90a024974ab0956f094e04245c780ff020e0a5408580330656145c1c0847082171de410786e315410426b0386110d29041e36995610c8255bc92e850101fe117c8f893ff275d03fe36995610c821d5c909853d056503e638d80e081df1844788956d0a02467a070c08f0da6581c28086110c7610b49d88fa300163c4423780e10f3216fc2d985bb0bfe18042679561089a03e41c8928927fe03f434a80ff020e0f24191833301de0db428689ad012b0254242847b22a503be06b859901de3954793847b181103be4d6905b07ca03bc4c041078c2224ac9d88fa3243e1b4c393960711c23c44092831281ff1ec49d78afa81fb0d5408e40f98da6023c28087272c0e2384092808f0da6184431d80e10b7e17fc2dd844d0c024ec47d1800b0f061d5c3bc88f518ad03be2ba897e81c31b4c30893b10f061d5c47886f50d8e381ca0282bb015208c204ac4791dc1023e39286f50e3e36e2005c7570da6023c670800b0c223c4404a850101c2129c00b8ca5280e023416a40e18c22581c36987571cda41a40bc83bf1e110256047800b0c2236e417c809481bb004c0108d5d1d31025638d8a2c811f002c30886d301ba020404786410406025432880e12ada36e47888501025a467c2e340e18da6023c308871b0c75025630886d3011e190406e82030c7602040058757108a0fdc73682b32b31023e30886d3011e18f41b7808100161d5c4228e6c811f184431b808f0bba34842908094811f18dc07086ff0c2224ac06e86d31546020400596070f061d5c14b8299051e48544b1926f057a4dcc6418501241e469408e8dc901724a440eb8312801703e494586d30f06212c07780f904561dec30896071a9603741018eeb17460fdc37a8637044e10242c48f11179a1d5c047835506a239b447884a70042060c30080fd041e002a07ec685171e0db44da941b16ce28641858e92811f0fdc52a820f171e023c3888b6707322b22047c82f011d03e630886d30c8218f4077878310963e541b740ef8da61e0c30880a90b6603bc31e836f0c8103be3c19607065a18446a583d101de4ebc0eb8e1881df1e0c36980a90b66212c9ff40e18d961ba4ab640ddab023e8a06bd45128222404a0d4001a24e400481c90e121f200047b940d18c8e3cda067c3f11835032e102809e819327ac518821b151d02ee1208a2681571dcc35240a98eb64bd204fc29b28d24f7a04cc10b29fa0f640fa85bf204a346a04bc0330bee2bca04ac5b30b521b4c97f84bd1bed021e4e3845b13650196b038c27084d00ee04382510076) (ReplayFast.packedGroup 6 0x520c90789a48113140427d892700ae02042f285fb0016527405285e3001a1b4c3ab863d01964a2407191a501621c9c0b58ccf1c86010c1a8808881631b4c31e92bd011202b61a8835702b102962f185e50da61a7c30787731af21c14004872680af14042f185e51b56020427d86d30eae17e40754019817202b405885f1017202c405680a500221b8427d800b0da61d5c04080570e4e1a7c2fc816301d6006402f4057814a004402e801d0b921b4c3ab8057016e551a0b1c95512be1bbc4ad411f85e6047a05cc6e1017205ac0b8875709f214042fc87250e4631740ec9389163636ac8f7804308aa1b8405c816b02e21c942fc87570e4631740ec84f90a024e2458d8dab23de010c27d80812306002ca4e800d0da605041a8835314c25214a4186bb186631040848d271e661a3c25789df193621f2021c4fb010217e4005949d0da6010c0a08a610ac219e46198f3313be058c1cc809682c7191c08840438da61edc0b18007290a0424021417189f6002ca4e8c5d00b105ae27d800b293a017c0b5890301c505ae27d805f0da61d5c0b582c1234905ae4bc9363001634dc05141678e92016436c922e829b26e44ee89c70cae27320a2cc4101c205143778c1918be277451a816100e6086c78d414598ce278451d923b02c230c2070ca950dde2a6205cc1d90dc21b4c27d872701c213e4005949d0be202e402f80a30c624a2c0718d4a81731b843698d790e4e038427c85f10a0213ec2fc80810d3e117c0a085fb001652743ab8c330d7605740b3814505fe149440d80b9029a01743e2856e829b1a7c0a683531b8a4e940b4c129049905363ab8471029218bc1e6832b029902e694580b882cf1a7c369889b0212038c05c8fe2828b002c27d86e10da61c9c070869f0a0230cc0ae86bb0bf605940a2415d82ba025a0b2c5f91af213e42f881290da61c9c34f84fb0a02117c0a084f900161d5c1fb881b060a0c841a88c3681c31b8436987270d3e002c07080a318660ea43db85f90bf613e428084fb0eae020435d81d90be235e40758147028a0bfc8bd824d1036005400f8023108a05fc3bf41458dc2001c32690f3028a4a241298cfc828f04249099198828b027423840ffa43e092c1d182ce81d717c4013881b233e4992070c4f91f3602cc69b406596aa30fc25b8a98801b13ec300800c80732c745fe8a1914e218346ff400d801a03fc43a869f00161b4c27c85010e4a1c6c01c83910066291c9d980a303e208ac0a0825b2ae20fdc59c403981c2003430180ff10ea18dc34f86d30eae019401c80e301d6338405492132332480c23883a9028e04a42a583f3025b4834198941a81d71d5c369800d01fe21d4032803901c6469c301800b03ea02e639286370c621a7c3ab83dd06a20d34901847122ee466494693b301460fdc42040398bfa13e407f800b0da61d5c0378965279a56145fa8bd30a5600841ec8141007101963ab93d501720192070c0ff0102512a05cc0ff0456002c4b293cd0c4e480407540658eae03fc43a86d301c6469c9918027001a1a7c8bb875727aa03fc11585fd0c0621d431b8681001607c44ea806508e2051c2a580e1042e186c05c87a9166a16645568a868173085c2ba865511ce20cc44487a90aea2a0c621948b0cd64c4453b406581fe085c077400d8c060032022c46706b100362fe800b0da613ec37d8045001a01944938dba80cb1b4c27d800b0df6011400680ff0a021c9c1608cce808b1b4c3ab91a7008a0c3c8b98726801b003409d81f103ea1b4c00584fb0f3204b427c850101fe4a24032808905821c9c49380b917c202ec2e24111902644f45778b4c811704a40198467102644f48a0914320020dac2c8891f02210226065816280cb03fc28087992512003409d8129006607c40fa86d3001613ec09689f90dea08ac1178357028255c4683812100ca119c4098f7322863f4c8008995031a262a032c03309f214043698065017236c412380bb186645dc0038c970e3e003a006c1f103ea04ec369800b09f61e6409686f500b203fc05181450e4e280c48193190582551c0b18227045e0d341ab814102223724006802123ba420431294ec801b028c1e687572326111c30c808b1866159400687970112025a0b1d2bb0e29051607f850102761c7c369928904de325a096cdf5024503fe0a2803301fe0e4448d83f703ea040c04b9485186607c400586d309f617f43008045025a0f5c4ea806502ba18f43a886130c2a2aac1ae415d8d0202260198089073208f45d589df0cd1051630086030da603fc0a081f1290a002c27d84f9025a04240a2926707ae2d846d583612b1504268cc91a10211051609d80ff02060194a4294ed028a07e4369815d00ba349401e8df082bb13e40fc81f1017211c40a4921b1e060bfc04e87268293448c890847b1d99051607f81030da618040a083cd074e04c46e141418f0e02a209cc60d0552193a084c4250c81041e3b3876d189d03fe369800b09f604b40fa805f0c0217f430181f103ba1d5c07f815b020e37d40848d070b521ebc9ea850f032e2e12096d3cd154a184c32041238df64282084ca99176630744f08c0505ca30fc3ff80f5085e20d444593ef068600cc579410783ea4ffc07fc00b09f6017ca4281f501d60386070941081d718042fe84f909f6164c4c6852a81c330cc30085fd0c06))) (q (ReplayFast.packedGroup 6 0x3ca1185690d3a195447388892a81003e3ab80130e821b4c3a1863d0076162c27d863b28d6010c118932300020ea43a38dc91ef60e442268419085a085c6fb85890ad2002c619941100ee225ca0d40018076004c04380810e821d1c27d86d30b1637247bd80330e8618f431d91dd28d600340058757144e003c96580b51aa605fc0228f2d24da174c5a092d32bb6510c04f869d1fc60b0400040458076004c043858b09f61b4c3a1863b0e821d1c6e48f7b001651ac513800f259600e46588c96801f021c01980070076004c04087410e8e13ec369858b1b923dec2c487430c7a18ec021844d08321d5c39385ff001e0b0c3cd8c3305820112043c6d300261d0c31d84fb0076162c021844d083251ac2c480870e4e4c8433c8778810f00ec2c584fb0016162436980130e8618f431d91dd00861134051841928d61d1c01c800d04de021c3828081011a208433d82b507ee0f343c4840d04c90236118926d27fe04bc67a92d1014e510c1e68d5306d9021e01d85890ef2004e36980130c7613ec01d858b0086113400e91dd28d618f4043808d014a491c25040a58076162436980130c7618f4043808d06f2339c27d858b0086113420c8df71b9200e400c8081014a1f9442f93d711aa205434e864b18b102963ab875506e60ea2046c08707221b4c009863b09f600ec2c58043089a00748ee946b085a37dc31e8dc90ad21d5c02c87550942020419180d6810f1b4c009863b09f600ec2c5804323ba51ac6fb863d1b9200343ab808700b21d54040811527fe023411887b7013e3f8c3f182c10576174c000869d1769027e2ff803a811b1b4c31e8757069a4dca043c6d3002613ec01d858b1bee37242c480390eae038c1c18754802700ec2c584fb0da61d2430a801324c6021c2df925b109608c2043c08d27fe021a04ac35126e5023609b803a810f00ec2c584fb0da6004c93187490eae1d444fe860f0b121a0c00584290c2a184c3038039001a249c0128121014630cc3b8808d012a512c5ac828b13ba27344dc8087092210bc8af4095978e29c44108093070902360468bc717ba26cc5b3882915910236a258b59051626e44c089c7085e0c94469408b80d224fc5ac89068027002c01d87510c2a004c04586d30c8608bc1168749002202049ff809f0b121d5c04683dd26e502361e784f90a02033c67a408b810200ec30784fb009a017c61980470c26162ca8285890d06002c21486150072003436993ff144e12bc03bc9dd139a26e44d980870d1e01da020d2d728821244a11403b8da600ec0218019002e183c8cc9401001a18143cc80410b7616fc01c84fb0016022c02f9483085a2df4a82815907524ffc1be84af20860532045c6d30076010c00c80170c1e46643a8800d0c0a1e640208013002a16fc0058039042e08b4024804d09fe05644e0839101dd010eabb863c8083005c0088015045e2aac496863c807713ec3698019001a18142dd8dc90b7e1e643c5800b0df600e43ab80410c7651ac22680a500762084051809f06560e9c0928755020a06041c5808a807753b436984fb0032003430285bb0eae00e4280878b0b7e498c020863b014a2084226841923ba51ac046879900161bec056803b01fa0d2408283f7079a060c021403b82b20d3c75e83f7079a052404a803a815b1b4c00c800d0c0a16ec27d80410c7651ac005875700721e2c2df80a51042027c226801d23ba37243cc86fb00660cac1d38cc3024a1d540828c3303021a3c1c58110814b113408e815907520e041bb898880870db404a89dd139a26e424891568083003401c80190c0a16ec27d86d324c6184c30a860f233218cc4e094010e3a181c00586fb144e47fc6198bdd17fa2ee42488f330dc234c40af91150a9e1c0201cc01909f6003436987570072010c31e94830e921d443a1804113fa02262dd95c6807300e4021c501251100e600c800d233a1b6401e875100720d7c1ae879902ae181201cc0190db21d0c04086d30d3e04243a79403241e467401e8eb30ea2004c00a872509f6017c61992770d02003400580430722055c302879905b213fc0c181450072015e247810a80871edc27d805f00161b4caae800d00860b643cc83d3176a343c2e94043a8220ad4906830b0aa100fe7a18f5304ae399a014d04d080a455200cc01903b24e0200cc4fb001652744938057014a006400686d30eae17ec040802902ce4694021803f0c6e480c056871b0da61edc0a3845524f900fe00c892700ae020401480430e361c9404484fb0016249c02b80a500be30cc00c80810052010c38d872502ba00fc36985f901621904005892709f6527405280290eae1c6c3928167234a17942fd835302ca3714a358168816313ec005949d124e015c052805f18660064040802900861d5c38d872502ce17943a787430112057401f816506fa1e8a044c7b708aa00fa021c7250e36140427d8091001a4a248ce86d9027e017c01e875127fe0d743db85d305be25b2014c501124e02042fd800b014a178c00c86d30eae02243a486130c2a46942358a2727fe010c39392bd12d6211401492891a4a520a014c6130e861d243a780290c660d4411789c1047e028ca7640298eae00a2021c6d30eae02243a491a501024ffc005892700ae029430a8a27013e1d442f28d790a02006417b816b199e010c1e7884506a2) (q (ReplayFast.packedGroup 6 0x4c34f93ab001e00042d9851b0bf61a3429087530f0a1d5c3a28bc10e9e18dc5e9812d01b9004e00086d309f6004c0178d230032392cb08402f8da6501c0164019800216cc36984fb002602043ab800b00324f5437d81212561006636984fb0002004c3ab8bf50f0a0064a428f7b069a3a1a00cc6d309f600040098081001e16cc3c2800b0df616a4b0885fb02b600643a1863d008618ec216802f01e6377c22691dd242602a478c402fa41a51046b4945080331b4c00085b309f6004c52c800b0df616a42fd878501ca13ec369808100164eac00085b300262964007875717ea1e1400684f90a021bec0918d232c2217842fd8d79017600640548d2e803330cc3c2875707ba0fc4199946302f64ef43aa8b310c2604fc09a94ed0d1e1894085804d007e0e3c0c78e588027146c6e4400f81021a743ab86d300022fd40078013103e009c3db87a917920f9a009c4fb00be00643188013001e002c34e80010b660034051802f0d1a18142b4803300be1dec840878507ce352c1f9402f89f6000402f877b0026420400785dd07e500b627d800b2799006627d805f001600042d986d3002618ecad380190ef6184c840800f279a348c1f940198eae4f546974013802613ec02f8633009a18dc007800b0eae1b4c00085b323ba51ac6e48df70426343c9ea8230802713ec02f86330c6e003c36980010b661e1405491dd1b9237dc958400f8002146c34480010016205c27d805f1ae6146c424869d0eae1b4c5fa85b30f0a18dc3e18441001e177c009846927aa0ef40bd80a321ce1d741ac40138002003c27d800b0bf60cf2007c001001636b2000c0810002003c02286810026006463683e68033002c00780a3025213ec007805f04560004040869f008a18dc9d583f28027003c022800b01461ea40948598801f0114000869f09f6002c619800f010200644ee89b91366270c4e68013085e5164466888328c100660058001001e13ec340869f008a30cc016801925ae00bc6148a4115a900be017865b085e12445038ac8805f00bc31f86690f5e277a017c6ef0c1a1244a2c8d6f006a23340c693d08033002c000869f0032003c27d802e806b12440fb91b928b100be619802f17fa116c0948c4c805f30cc30686ef0f5e04a4047402d801e13eca78400f89f630740058c85180a011427d80010016006434f8039010230fc63389e1085e124401685010e4a003c22f847b275628ec03989651cc500b60008045187e319c289808113c2006434f88a91532544c141812915e500a63b386ef0271006600c80010d3e38040228039001a1b4c3ab84f922ee04248cc86310042148c04080e3005204a401685650eaa0d241d4402d82b204540f64029a6e601e4013834d24250066000801909f6002c01484d3270e1c6c01d402980021c6c000869f005e006427d800d001617cc4b28725005a00a4885910f20563ad404d803524ba426c82a82610c6e025201ac0672226443c027904f21aa1fdc356818718be16449ff8ff0805300b4027800d0072000439280350016259434f80190e2e00a4823904b209a019c04d82e304d2097498b9015204222ac910925d2076409c3d286f6805300b40058965005e000434f801909f600a48b6826904ba421c860922122a210144ef4029805a003401c80010e4a00d4005896509f600bc34f85f3013600a4024825d217d012692e90eb1e2620340f58269080a4214910914c8053013c2f9826904ba012484490c5244200a44ef404985c6358440387f8805b003401c80010e4a00d40058965005e217c022869f003213ec36987570be63a3c7768ef11dd23b0c04d82e300ce01243568eb924ba0d2c7558637010e0144771937315da061c016404980ce3bb44ac8c5f15da16440c38076806b016c74780c71d8500be0008019001a00d4024871b0e4a00ec017805b818a030c815403b8076135c26f9170807745b426c9174805f1d5c27d803910be017c024806100021c9401a804f0d3e006400685f3005e00ec82590c1221e48848a881bf080a318440381ea805f1d5c27d803910be017c0248061006a17cc0068019000218dc38d8725011a00bc005805b0136412c8878273037e44d48a8837b01450186030806700c63e2c807944b2a9606943f1405b84ba016c1769112813700343698757038207140e38fe7207603a4ab38ce127fd016e02788af04ba1f2c130805b012b43cc0a18d38807717cc00684fb0032017c0008637006a012438d8725011a00e434f809524ba4ecc82780330102512c1be803a812b013c85f90212136431403381c105c635843fb8807030e07aca25830b1a7e3d32046c04f22be458c882904122ce031c0e082e31ac2201c0f584050816451c894837904ba42ea024c00b12c900d6005896500021c9401c8ec309f6017c01c8ee9001a3a3c063808700323bb400086371dc6217c02286d30eae17cc9b98081005b0704a258e61006a026c0168e751d0201241ab93da810f003401c8e8f00323bb400086371dc613ec30285010b7e50f47308035005a01de9ff8e80808b0064006808880773db48988445206a44d486e90f32252135c0e091aa802727744e684911371003e2898531111a2d1c96b40018da61d5c01d80130e821d0c31e8001012a00ec00987410b1613ec36987430c7600041c8842d0e8e37242c483a91ef6) (ReplayFast.packedGroup 6 0x3e04d8097073a0e645d08b670d2e1edc3ad8b850152003c01f91070a22017c3c294151cda26c45d58c1116ed017e01f809b012e0e741cc8ba108661a5c04a8a3926ee027c46e888718662eac8f48eff09123392007c7b70136025c1ce839917422d9c5c280a908661a5c3ad803307220264a0c8f17012a144c02f832d2a72003c07993f71755017e5c285130dae2e845b3843317661dac1fb83cd16120ca470a8bab0f0626c49918b770896269c6c0914b0ffa30cc055805b0b92018477f820b00be500a04cc7b70136025c1ce839917422d9c5c280a91422539c45888b91086200ca0c809707320e7450887b71766026c1c88099134e0294584832d2a72246c5f680f3021e4e7c5bb91d300e60652052c0a5012d02a634b8097073a0e645d983d907ae0f444d38a1116120874a7388f911622e44a0c8843014b4c240ad816120d2025204fce2b13424fca04dc0012831025e04b87a9006e025a04ac033012a2adc3d79420812b0e741cc8b9481230b4c8be408f8742340a046c74f1645022ea5d8fe8810f4a243e24085810a1ed404287a91271021649a87af12b901160de81c11ffd00963a7851f0a36147403b8703008a0092040c02723f216145e68f231dfa020429b8441010a0404b0386db044a0b4401240858b76020401381290b0a14dc5e68817287608ec351408181022f3425e81290102009c11d92c6810302042558541252e50648eb8129004e1d644ce937081033c8ca0c407988ca1a9203bc0230da2187c03b406780da019a03bc28f00cd01ae90e884e80cf1b0c1c986c680cb340c682879a80c753043b18c4e808f112c22880471c39018630b865d23521b0202fc617185a1af433f405b8d9a1aa202bd141026a3f6a028c1bf022d012620e8538808b0f6c042404387de024201fc0331569002e015800a80771d8408340398b86061201bc03325f900d600d8222806300cc60f402f8ea60912016ce3d11d500a61fb80198f061e140f194a880270ae4348400f8f0e004c99193d507a6003c18a8d8680270a4439f8bcf001f0f4c435400d9c5211dc70b400b806200dc72f40058b7a37b2000c0010b66003400285dd09250016009800f0d3e30cc002800b1ab623ba005c01309f60204007800b00021b4c340869f186651442d983890f0a00640168f1701524eaca20802f00524b5a017ca3b24762ecc0398f590616561c7b140298c1a041c37780290c9e264445f8889291607ca016c0130d3e003c619801909f6020400580010eae1a04a2885b30f6e00bc9ea9441020e00b4a0d842f03e6522c2b6888d17320192017c7b72882506ca08842f241a086c0f9856d112d00b661c8a21152a3d7c5a64005800a006600794ec800b003c009869f1866001422d81f2800b00042d980810eae13ec0058019001e004c00284fb183a0004040869f28a216cc1c493ab147601cc009800f17660c2c3928f62800b002c96b80010b6602043ab84fb0016001400cd3d50af90016009869f001e30cc083860d0d021bbc32788c311f622fc4638833104a00042d98389000a02043ab86d317ea13ec00693ab28b212242d485c90f4e1ebc00c8675250500661d583d1236a29943db94410ca624cc10d8df3091a0ac418b8f34800b004c34f800f18661a04040800109f6148428d8005021626ca002c00500261a7c0078c330002148400c86d30e9e1904907802f0a4e146c27d8e99008e012c9d2802d0ea600342d987850eae1d145e0852901022fd42578d2b09f21c6c39280f9006a341c3ca83bb060900d6000852100261a7c0078c330ea600342d987850eae1d145e080050e9e149c28d84fb00323a643698641008e002c907802f17ea14a49d2804b010212bc695872501f218142b4842d0a1e05e42248531111a220490684bb288100be3a780010a4e146c27d8e990da61904023804b274a00342d980130eae14a4040800f17ea002c9ea8bb5095e05f4059935b05d50066000851b01021d5c3698bf50b661e1427d802f00321f8c3bd402f86ae039a00cc4fb0002003c0408013005e18dc293802d0ea61e143ab85210e8a2f0428d85290d3e30cc3408019006a01ac1128bd30e361c94945810b007200fc1b3803b1f063e243268f4a807f3f14739825d1f7500e601c803f1f8e3ef412e8e74807f0d9c01d8f631e9a0974730403b876201cc53a4039988e10bc3be40358b6617ec2d6402f8a36149c294874f127e08945e980dc8033004c31b8753001a00042d987850eae14843a28bc10a36149c294874f0d3e003c6198681010213ec3028d2b2516022c1128bd301ba2d6408540058ea6003400085b30f0a004c3ab85210e8a2f0428d85270a521d3c34f800f18661a0404084fb0da6140427c80190c0a178469592af015e00bc9d580050c6e2f4c7d5805701b900163a786d30c820004293851b09f63a6402580130d3e4e9412680810a52047c27c85010b66003400c86050bc24abc057802f2756003c92e852118661a04002402f8da608949d2832716fa190200cc4fb00261a7c000851b023e4974293802d0a5202042d987570bf616b400c93d527ba03fa00cc00109f6004c34f851b023e1b4c290874f24ba149c0078c330d02020400693ab00324e9474c824d000a012c32040059242483406e8005021609ec185802f04365042017d013031e3ce200cc4fb0102)))) (q (q (ReplayFast.packedGroup 6 0x6c023804f005e01564bd825d1b3100be00691d70042480c028801b008e1c6c003804d09c600bc3ab8078809f013c901402fa4061c5c2358645005e013e240804b026a3422017c0c5009e1d6c722802f1bfa0dec1d4404780da01a200dc00d00421d5c3ac91a10832279c00d400d80a2480c01091d700061d5c3c987591ba211ec24280111b96375c22584190baa274427d80470019006e13b8269003619946bd40518286001a026c007009a050c71f404da40600843ac848108f612147098e251c92138c2ea85eb0035001e02b804d1a8237ac0018dc10042475c3ab87592406014402a84fb0896378423b84831bc637bc2ad897b04ba001a02ad2030382000c6e080c5009e1e443ab87930eb21e3c2c681370ab6049c4a880651bc611dc6f0844b097a12c402f84f71bca4a4c16d92510fa90146901804d00ae00843ab87591bd2120423d8de11bc601440ac404d8042015c0018759027a37a4901848108f612146f08de30012138c2ea85eb0cdd012e3ac804a804300843c88759028604ec09a8cb30c0a3234025c3a10a9a15c2010ccb70f221d6c651804b196600842a683a1191a04c464886050bea296a010c04b194600cc65b87910042323462d8e5b011d00860258cb3194600cc07983a1088e153c01091951959012e651803300061e443ab87930eb21d6c09b813d191a4f3c17e804b1c9606cc3dc827a80971d6c3ab82fd0eb213b400193cf191a1e443c9858924062e74219827b1952308c0dc401b8036012c64a825d1aad012e1348c988037000c64f8d5f04ae3612008c003193e12046e3400da4061d6402689be8013138c3c887930f1e480c0368d550d36153402583a1108d000e001801100d60282001c009240601d43ab875b00061a945748cbb1c9e034c693805d1c2e005400b937f08da367c714864d08e630cc7208c6d02ae37ba001c08700121d5c39d87370eb619dc442800d19761a4434e80030466092464a400d81a6017400b80ec8013003403a873b0e6e036c043917709c6002428380030e3e28dc33b40098eae003403a808712121d64901938d00da01a42c684fb0d221e443c788c11e1a1cec36380db002200243ad8c6d028637ba006c055240601d43c887570f261d643c78087001a112c264800f0962006c04a8e291bde11ec720858d0bf6180c2f9814f1c92354451f8846812b021c3ab869115d21c7c442405f9bc2132466c400d80aa017c006406d890a120470b40699c1e120c720405f80be4d7c656405f88ea11f4654401b99e2338c23e8c88802301a4008806d003616c4aa340598f5200da004c06b0e761cdc02f8003063e14cc17b800900b1023e3ad808f14b5024e5ce8b0c811f1d6c27e85cf28e5021e3ab8c2a810b10cc9014075825201d400191d680eb01ac3ad83a90f6e1d5c1198d630d4227c48c580c907ca3772035d22d0a91017e3ab875b04bd01663728e4e803b1534099855b0039015e3ad87b680a3012c4d7404d8af62ec2023c9e7008d011610e8c7a807f119c01981290f6a1c247908780805f0214395402b810a318200ec08f1bd1002e00594ed23fe002e1d380330056007401f802f1c7a0114005804d2aaa0cdc4658453031a063c02b8f9717a1002e0158033003a00fc2388137005600cc00e803f08e2002c09e8bd0801700fc0158033003a0cdc0178e3d2aaa232c00584532a72011419f8d2f024a014494987d90fde03dc06f80579ff63fe423b8e7c80a302fc19f84b100ae329c3f791c723e20fec3ec880b149601d40288c6a808b38f40158033003a00fc238802f067e17cc30185fb17a20134aaa83372a7234bc02288cb08a6002c2e9901b00ae02fc922405781f603dc21780df1ff101360158033003a00fc09b847080931a9400086a6805f00fc0158033003a11c409b8dc280570074195875b00660e9c017802b114624841f091b1026604dc3c68bd90eea1a94035402b805e0e9c00e832b0eb600cc026928b109e00ac0798113026e2f643ba86a515d2015a015c033074e00bc945884f009a38f43ad95552a72556450f939f1a5e08242968059027a012419a8b410d4a2ba476b8fd32072204c800802b02d9016600d83a706560d6ca9c802f010e5554019884f024a04a400e875b02b23b944ed80d916061f8492f89ed00be325a017d20f074e00741958033109e00bc049835b07c203cc09b8b7300b2015e89b8ed708f6015a049c3a7040e498471e8095087e024c1958033109e1d6c4c4838d083e10745a0841b005e007422281210f320f44687809716e60d5c70395710132119c89e91371dae40048938f731fa6438426a80bd031a33ca04ccc3301a255cc64b4097865600cc1d3884f0eb602544c4838d005e0274ad4409580660e9c427802f040e04840948e3d012e24848d881032a0a08045be8db52a1e017a017c3a702420cac3ad87750c1e3dec4c4809507a2025c4908103005e08045554097924e464a04ac3e1124e495a043c32b06fa0d747d7804d0dd901aead48ae91331017e1d380330d4a1a9c5b98103000246c42cf858d0ae255e202cc4670d1e30ca00ec75b00be109400b832b003a008c210806b00b20e6c0108423010d01ae02f84250846005c010801d00460cac3ad8033074e01ac1cd80878eba45da02fc129232900fe06a8086801f475c3db800f022650640198391086d) (q (ReplayFast.packedGroup 6 0x2834110800d2379020603680b8805f1e1c1ea8081005d01b6036941881b3000450640d780ae03d401f40d58f4e1ab4157408983e20222069c60b0172087405988a528a1021e03b808680e301c450640d181e6009403b8544819f01747b085c0819b116490140cb8b1e481a064c5ab284503162d7942281871294a1140c18bbe508a057c5e1284502ae0bb9422810316e4a1140778b6a508a02fc5b3284501563c29422809f476402f404b801e3e12024c8ff0d2100f603086ab050224a41db83b5064602b4027800b018202fa018c45b2405009e8eb8013804e00c400992d7237a22e4441803d28465074061403d8026506427d94191a461224018802725ae46f445c8883096a02ca009c0312832004c6ed80b30b12348c24486cb00aa177425190690b66480c7d086051e1e288c6979299052a3f8405f4031a832480c21684331da9004e01394192406004ca0d803109f6012a018d419117620b427d9419010202e43c186cb19063bf45e686210166465c81795bb06d22bec55383d1007a09f4a088acd28a1004ea1186cb004e506490180132822012407a9451006213ec01e804b117620ec98880619876028a025ce350c5a02fc3408924809351340fb80418c5622443988344802714b436594190c42002c0098041017e1a94b0084fb089642f411e80c480831bf477f86171fc2082ca1684fb2351009ea0c92030c42085c020878323ae1b2c10e80b9004e02040018055009601dc057844b019a087ca08800b002602b41fb914b0156012402d86fd00c2185c1468a7e8083475c10b821d01720104038c21f2821010636b9419004e0154a1180812836144c901843325ae1a5c9fb80f30ce60d7c095804b065e02cc0208c3500e225c2062c59705950116022941881875184059404583ae1b5c1e9803d00720c541fe83331411007600e8044808300740204063803a018a060c01d01c102fe00e8c32817b007488340bb803a22da05cc01d241902de00e8214816b00740f940b3803a5102058c01d1ded02be00e8bf2815b00741e640a9803a09ea052c01d29c9028e00e8b08814300745cd409f803a2eba04ec01d16ed026600e8a4c812f00745084095803a2eca048c01d1839023e00e8b5480f700746274079803a31ba033c01d15e5015e00e8a9880a300744d3403f803a2782012c51b2845008602391d6803b506400e80012385007692694e9011e0074233803f11ce22cc010809700f50086033802100a201e402b86d729d200940b74067803a00fc47388b3011e2ac4901405780f200843a58cf900a1009628d851d0e9e1b440338024804301e4048802100a253a404c807b021a015c04a805129d2026403d803f11ce22cc23395e5085a1cb410f8a9480af0144a74809900f6170c02b8078812b023c233803f11ce22cc04a4099811e119c01f88e71166025e10b8095801a18b2049cdd32845014603c80510123028c5ce80030f7101468e1941b08ce00fc47388b300a2085c362808f8f6a53a45024051807e239c444920300a2023ca11405180f253a403d83db00a1023e08d941a810f16a4a114083a736508a03cc0792432007471e8083003a00cc2338a7928250076310801c81071884473803f003901e603c808304424862041c021282501e601087b9007e239c41988b308ce00cc3148731068101d6217920280db16fc01c91d680d7468cabe40698f5e51ca01ac56d2405008e011803480cb007c808405f961e3caa028c6d700a10016002941880bb08841a34059a52a2e42010c00b0041000e0018be480af000c0ba405580062fd2028c0031209013e001875c809b000c041404b800626c2023c00311e100f60018ce08073000c9ea403780062c12017c0030f3500863d4801d0136470200ec7b5249a2e743dc801d11260164901924d27ca15ec01086930452188c50240218ebe1d94561401da40649343499423003a4f942bd811b111e23b43d4803715861d943c0401da49a2e743dc85a100721f1c4e4401b8ea60242009c6810025004604d91d6801b10c4901400580060012004c6972405001e00183d10f0e00045fa884b1491000e001813f000d000e02b92030006001c0048de308e6483c6f04009800e138c004886f08d1002600e80068007001c06a928b000e000c3c887570f261e3c3ad927700ba0b6401e801102ae05440048d7519d600346a640118eb61edc3c780030f260b6400387910eae1d6c6f48d6300ca33640a98d41001b06e44b04009800e055c0a58d10800f001c901801b00421204242800d0012158468c897b002209746c7400d805e00848eb84fb001900be00d80072406008423d804b0eb215c43ad85611a1604d45368de28043006c8eb87590eb6008427d804b191a04d45368ca28043006c90180070eae1d642258ca908e62fcc65685611e41006e00d802f1965006e010800700061d6400d8dd10aaa17ec2c6401b800e008400d856123ae001c27d879109de1cf448480c08037001c01080470ac2006a023c4ef0f221cf4afe85550bf60302010d4e9001b480c3ab875908960084006402f8eb2008600385fb0aae1632003d1d70f221d5c39b87590e7a0084901804d00a2001c2b3800d089612f427d85a901250036383848108f63822003c051000e1e44732800c80371d5c3ac844b24060154023400d801a014490180070042) (ReplayFast.packedGroup 6 0x27404b805100e64d1411091d7001a009c13e8acd104e20ac45a88830b8246f401084b8804f53a404e9419012e4d1402880730f6e008e000858b141a475c006822129d2008c96b80d301a23672011c001001a08847f080bf0c12033c4cd80f309120234a3c401b836e0002001d4190036000c19f800f141a303c01d400380060054030401ba82200bc05c800300020054016800b07ee006c0b985030002009c716401b8006000448581190046006c6d0402f802600bc05f8031016900be0008003282204641518d1f07b2242c2e184570016005c989873513ea00bc3a589a3006e1aa2017c217141a0a8c00080150b8636cc9948bdf29c646b49cf9393085a39ac6c69249197e056c96b91bd1162210c45e803c802f000468f8013036e04641ec890b002a170c02781551b1a06e402180a71c2201f4a8080652652032c57f9061000d000e007801723ae000c1eb800128324dc43a5950c802f000c00294e9141a504400b809d005e028a00bd41129d2283400b803b816600be0068a0d005701c40048b6e802f000c0028c3a8007475c05c945129d202cc506800d002e00ec0df80730082014c5068013016a08743d787ad0f3a1e8401780cd0006122477f92d70c164f9c063802b1b3500ee039804129d228340008013283202d410e803b0b7600940178489018a056c0c987ff100222d439c862b237a0abc30392d704fa2c8a020d4e90081005ea7491d7002e010601f9217012201cc000801300f602545069419043a16ec006803b004a010496b860b237a266c9f388b90912103c401906d01890106506800d043a01cc04a8039017e182418593e6807301cc01c403b941a003410e807301a64b5c01880bf00733bfc7f0848904fa365c9e24017a3ae53a45068013017202d4a28821d0166003400b80d325ae00c405f8eff091250a46c193c4802f01cc3b4800d002e00bc244803525ae3bfc01880be806b46f445888bb11ee20b406a402f801a4f1443f88b512ea18b200bc001004a01cca0c800d0b761ebc2e4879f0106001c0ad8489100a4f144cd89c510fe21ec39892d7002e210c1d986cb268a0504051402d815a002c02b934507c60262013c74d0fce0b4c8ce401da4aa000200bc077004a52fa001ca0d017e2ba40014007804a021a001c03116f500068eb8017000e000ca08941928361ebc013800128e62244506883b003a30ec00280150172035c02e401da83200045d68a0c802f001c00193e5012a4d1400b80a3007602d4a0c85110ed200045068027110e224442195691076182430580bf25ae3f8413e8b17003a02b2013c03b016a00d48ef401d8002283400b80a300064d140198e56802f4f94002801300b2144404b8003268a001ca0c8001141a005411080a9289a010429a4007a836506400080851419000e003800528365074059801d0f5e30ec00192d728320004506941d016600ec05a8511006a00246084003a8320004506803b07ae001402380270006005ca288eff02c202c45ba401d800e506ca0e80b328320004506803b016a0f5c00280950146007496b8047004e000c00b94511dfe058405e8b74803b1da40008a0d0dae00b4245801d00a900b63b4805f003b00d41d74007a83a00e400e809b141a4f8c022809d012e014410e803b016a144401783d1065a001c05b80f3025654e446c923f1c95001e01c809b141a00749f18045013a025c0288435007602d4a0c802f0a22087403986cb005a001c05f827d29763f62017c511043a01cc21a80a3009a4b5c01680bf1fb222e4441802e809b0a04045402d9dfe1224977802c808b1ebc00ec039242e00fc04880732616025418587bb00f20004506801d0176203c9f388270e5e00ec05a888b006a14c201cd50307b200e40228091012a485c985808f0616026c506801d163e1f7496b40458136506c5069503008a0f6401c836320b202e43d780b3043a2c7c051843525ae0ca403540458f5e38f416540398f0e3f8c00a402780be011a008c05f015e0322002d1d7000a506402f8038800b018c0ad806725ae475c0228011141a0f4c3c3804d277209f400280b30c162454a0c8027119a4dc405287c8809b018c0ad8011141a019c96b91d700da01d4026800500760294a0d80b3107a47ac8c24075a3ae0f4c3c38074809b02a43d7804c80c7475c02283d3079609f41e4832325a60044506806725ae182c3c39419004e00149b88063014a02cc24886b280cf475c022806d07a60a441e581d1240a1bfcb0588e11b56019c4cf4075a6e25062033c291206e0cec1e983cb119e029c03f95cb018651ba026c0d72615007e1e8832d11b2007c75b95ca8077009c06c9418805f10d425d401f803e0ce48ed82051c62572a009c01123ae004c506402da7ca02f403a8530804302fc2448eff25ad005ea8180bf00c2005c0168021086a144c30487990d0e3f6446b88b128a2009c05a80f323d2058401d85951dba1744191832906b60e9c033402da83216f40594021a83216eca0d401780be506200ad419002e16fc1ea94e90042005200bca0d23ae01b402681b7004e166200ac5bf00da0f5401680ab005e1b7c00a875301920314a4680171bf6250a00ac0ab0b7e0f541e491d326da0bec00a8dfb036a07bc504402d816600b45068027016900b696b849101021534a1488a1116a036c016941081b7))) (q (q (ReplayFast.packedGroup 3 0x14740788b212006044c9d587af1faa3de40c6803e801f54340004005a3ae00042dd94e9000a005400783d125ce011ca6c89f5003e044c049400fa822001c0348a0d001e001400a94e928a202cc039800d004609f400494bc801f001405c4007a3ae000404a94e9000e00143d680a10b761b5c007800b0052122a007c00f268a53a404e8a0d001a001c002802b0145001ea0c801b012e2834a74809d0002004c02c80950ed201440398021043a003401392d70c1646f4069899b117612244168007055e172413e8281006a52840514027941a53a404e80950f56027c006821d000600e405f83f500160b2a010ca0d29d2) (ReplayFast.packedGroup 2 0x1c50680710012504400792e1175a012c0ad883125ae020c00880c51086011c36580c100de2c5c1ee8dab04fa016c28088ac801f30ec003400b8f6e001c038941118760e5c9704003800600042dd800b0026162c0448e02800753a48eb80010b76001400583f7003231cc00b8013067e00b40038003001e)) (q (ReplayFast.packedGroup 1 0x30ea001c005000202b4019802d0006001ca748a0d00260124038800f07c64c440488837001a53ba000d1d7003a00048eb80050006002c01287b70b76) (ReplayFast.packedGroup 0 0x475c04d941900064b5c0028001005a001c50680090096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41656 : (runProg 6 (evenMask 217) (s41656,get4 s41656 0) p41656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h75 h76 h84 h96 h100 h104 h124 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s41656 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3455,Z7360,(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R Z5234 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1611,(R (R Z5705 u100 100) u124 124),Z1611,Z1611⟩,⟨(R u104 Z2495 104),Z6592,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨Z287,Z3675,Z7543,Z287⟩,⟨Z1032,(R Z5380 u124 124),Z1032,Z1032⟩,⟨Z1833,(R (R Z5868 u124 124) u127 127),Z1833,Z1833⟩,⟨Z2666,Z6772,Z2666,Z2666⟩⟩,⟨⟨(R u76 Z470 76),Z4064,Z7703,(R u76 Z470 76)⟩,⟨(R u71 Z1174 71),(R Z5515 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z2076 104),Z6128,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2855,Z6887,Z2855,Z2855⟩⟩,⟨⟨Z649,(R Z4964 u124 124),Z649,Z649⟩,⟨(R u75 Z1377 75),(R Z5613 u96 96),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R Z2266 u12 12),Z6400,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3095 u58 58),Z7008,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,Z7416,(R u65 Z32 65)⟩,⟨Z882,Z5270,Z882,Z882⟩,⟨(R u65 Z1698 65),Z5755,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z6638,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z316 7),Z3737,Z7586,(R u7 Z316 7)⟩,⟨Z1075,Z5422,Z1075,Z1075⟩,⟨Z1905,Z5988,Z1905,Z1905⟩,⟨(R (R Z2714 u84 84) u124 124),Z6805,(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩⟩,⟨⟨(R u76 (R u75 Z522 75) 76),Z4408,Z7734,(R u76 (R u75 Z522 75) 76)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5534,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u121 Z2121 121),Z6244,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u104 Z2916 104),Z6922,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨Z684,(R Z4985 u96 96),Z684,Z684⟩,⟨Z1407,(R (R Z5641 u96 96) u124 124),Z1407,Z1407⟩,⟨Z2332,Z6444,Z2332,Z2332⟩,⟨(R u64 Z3220 64),Z7069,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,Z7461,(R u65 Z65 65)⟩,⟨Z954,Z5319,Z954,Z954⟩,⟨Z1746,(R Z5794 u124 124),Z1746,Z1746⟩,⟨Z2611,Z6694,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z337 7),Z3787,Z7615,(R u7 Z337 7)⟩,⟨Z1113,(R (R Z5441 u96 96) u124 124),Z1113,Z1113⟩,⟨Z1955,Z6030,Z1955,Z1955⟩,⟨Z2766,Z6830,Z2766,Z2766⟩⟩,⟨⟨(R u76 (R u75 Z581 75) 76),(R Z4548 u124 124),Z7764,(R u76 (R u75 Z581 75) 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5571 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2180,Z6310,Z2180,Z2180⟩,⟨(R u121 Z2954 121),Z6955,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z714 7),Z5016,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1484,(R Z5666 u100 100),Z1484,Z1484⟩,⟨(R u126 Z2391 126),Z6494,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3322,Z7107,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3644,Z7508,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z978 20),(R Z5348 u96 96),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1790,(R Z5834 u127 127),Z1790,Z1790⟩,⟨Z2647,Z6724,Z2647,Z2647⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z3840,Z7650,(R u75 (R u65 Z415 65) 75)⟩,⟨(R u7 Z1137 7),(R Z5492 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6072,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2825,Z6854,Z2825,Z2825⟩⟩,⟨⟨Z609,Z4921,Z7799,Z609⟩,⟨Z1340,(R (R Z5592 u96 96) u100 100),Z1340,Z1340⟩,⟨(R u75 Z2233 75),Z6360,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u57 Z3020 57),Z6983,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z773,(R (R Z5056 u124 124) u127 127),Z773,Z773⟩,⟨Z1554,(R Z5687 u100 100),Z1554,Z1554⟩,⟨Z2431,Z6538,Z2431,Z2431⟩,⟨Z3384,Z7297,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3470,Z7367,(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z5239 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u64 Z1616 64),(R Z5716 u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u57 Z2509 57),Z6602,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z293,Z3708,Z7551,Z293⟩,⟨Z1049,(R Z5395 u124 124),Z1049,Z1049⟩,⟨Z1871,Z5954,Z1871,Z1871⟩,⟨(R u20 Z2673 20),Z6782,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u76 Z477 76),Z4200,Z7710,(R u76 Z477 76)⟩,⟨(R u20 Z1187 20),(R (R Z5519 u96 96) u124 124),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u104 Z2080 104),Z6138,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2864,Z6891,Z2864,Z2864⟩⟩,⟨⟨Z653,Z4968,Z653,Z653⟩,⟨Z1385,(R Z5617 u96 96),Z1385,Z1385⟩,⟨(R u76 Z2275 76),Z6410,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3197 126),Z7015,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3531,Z7430,(R u1 Z36 1)⟩,⟨Z907,Z5287,Z907,Z907⟩,⟨(R u65 Z1704 65),(R Z5766 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6646,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z3754,Z7590,(R u71 Z321 71)⟩,⟨Z1082,Z5427,Z1082,Z1082⟩,⟨Z1920,Z5998,Z1920,Z1920⟩,⟨(R (R (R Z2718 u84 84) u100 100) u124 124),Z6809,(R (R (R Z2718 u84 84) u100 100) u124 124),(R (R (R Z2718 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u76 (R u75 Z529 75) 76),(R Z4432 u96 96),Z7741,(R u76 (R u75 Z529 75) 76)⟩,⟨(R u57 Z1248 57),(R Z5541 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z6264,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2939 57),Z6928,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z692,(R (R Z4990 u96 96) u127 127),Z692,Z692⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R Z5647 u96 96),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨Z2342,Z6454,Z2342,Z2342⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7075,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3594,Z7470,(R u65 Z69 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5326 u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1758,(R Z5809 u124 124),Z1758,Z1758⟩,⟨Z2620,Z6702,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z361 71),Z3805,Z7621,(R u71 Z361 71)⟩,⟨Z1118,(R (R Z5452 u100 100) u124 124),Z1118,Z1118⟩,⟨(R u104 Z1963 104),Z6042,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2771,Z6837,Z2771,Z2771⟩⟩,⟨⟨(R u76 Z585 76),Z4633,Z7772,(R u76 Z585 76)⟩,⟨Z1316,(R Z5579 u124 124),Z1316,Z1316⟩,⟨Z2187,Z6324,Z2187,Z2187⟩,⟨(R u121 Z2958 121),Z6962,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z733 71),Z5031,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1496,(R (R Z5671 u100 100) u127 127),Z1496,Z1496⟩,⟨Z2401,Z6504,Z2401,Z2401⟩,⟨Z3341,Z7124,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3651,Z7515,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z982 20),(R Z5353 u100 100),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z5841 u124 124),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2652,Z6732,Z2652,Z2652⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z3861,Z7665,(R u75 (R u65 Z424 65) 75)⟩,⟨(R u7 Z1145 7),(R Z5502 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z6080,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2830,Z6863,Z2830,Z2830⟩⟩,⟨⟨Z623,Z4931,Z7813,Z623⟩,⟨Z1359,(R (R (R Z5597 u96 96) u100 100) u127 127),Z1359,Z1359⟩,⟨Z2242,Z6368,Z2242,Z2242⟩,⟨(R u57 Z3030 57),Z6992,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z782,(R Z5206 u124 124),Z782,Z782⟩,⟨Z1574,(R Z5693 u100 100),Z1574,Z1574⟩,⟨Z2449,Z6554,Z2449,Z2449⟩,⟨Z3390,Z7303,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,Z7398,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R Z5245 u96 96) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,Z5739,Z1659,Z1659⟩,⟨(R u121 Z2538 121),Z6616,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z297,Z3715,Z7568,Z297⟩,⟨Z1058,(R Z5410 u124 124),Z1058,Z1058⟩,⟨Z1879,Z5970,Z1879,Z1879⟩,⟨(R u20 Z2679 20),Z6789,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4264 u96 96),Z7716,(R u76 Z481 76)⟩,⟨(R u20 Z1200 20),(R Z5523 u100 100),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u57 Z2086 57),Z6154,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2875 u127 127),Z6895,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4976,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1394,(R (R Z5623 u96 96) u124 124),Z1394,Z1394⟩,⟨Z2310,Z6420,Z2310,Z2310⟩,⟨(R u126 Z3205 126),Z7054,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,Z7444,(R u1 Z40 1)⟩,⟨(R Z911 u84 84),(R Z5302 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1724,(R Z5773 u127 127),Z1724,Z1724⟩,⟨Z2590,Z6660,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z326 71),Z3775,Z7595,(R u71 Z326 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5432 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1924,Z6008,Z1924,Z1924⟩,⟨(R (R Z2741 u54 54) u61 61),Z6816,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u76 (R u75 Z573 75) 76),(R Z4456 u96 96),Z7748,(R u76 (R u75 Z573 75) 76)⟩,⟨(R u121 Z1271 121),(R Z5550 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6284,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2946 57),Z6937,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z700,(R Z4996 u100 100),Z700,Z700⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5651 u96 96) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2347,Z6464,Z2347,Z2347⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7087,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3611,Z7490,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z969 u67 67),(R (R Z5340 u96 96) u100 100),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1762 u100 100),(R Z5821 u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2635,Z6712,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z365 71),Z3818,Z7633,(R u71 Z365 71)⟩,⟨Z1124,(R Z5463 u127 127),Z1124,Z1124⟩,⟨Z1975,Z6052,Z1975,Z1975⟩,⟨(R u126 Z2807 126),Z6841,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4668 u124 124),Z7779,(R u76 Z589 76)⟩,⟨Z1325,(R Z5584 u124 124),Z1325,Z1325⟩,⟨Z2210,Z6342,Z2210,Z2210⟩,⟨(R u121 Z2962 121),Z6967,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z5036,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u126 Z1533 126),(R Z5676 u100 100),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2413,Z6518,Z2413,Z2413⟩,⟨Z3355,Z7133,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z247,Z3663,Z7522,Z247⟩,⟨(R u20 Z986 20),(R (R Z5361 u100 100) u124 124),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1817 u67 67),Z5854,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2658,Z6738,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z431 65),Z3866,Z7689,(R u65 Z431 65)⟩,⟨(R u71 Z1158 71),(R Z5507 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z6094,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2838,Z6868,Z2838,Z2838⟩⟩,⟨⟨Z629,(R Z4939 u96 96),Z7822,Z629⟩,⟨(R Z1367 u11 11),(R Z5602 u96 96),(R Z1367 u11 11),(R Z1367 u11 11)⟩,⟨Z2247,Z6378,Z2247,Z2247⟩,⟨(R u57 Z3034 57),Z6997,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z791 76),Z5216,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1590,(R (R Z5697 u100 100) u127 127),Z1590,Z1590⟩,⟨(R Z2453 u127 127),Z6564,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3441,Z7346,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3517,Z7409,(R u65 Z28 65)⟩,⟨(R u20 Z866 20),(R (R Z5256 u100 100) u124 124),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u65 Z1689 65),(R Z5748 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z6624,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3729,Z7579,(R u7 Z306 7)⟩,⟨Z1070,(R (R Z5417 u124 124) u127 127),Z1070,Z1070⟩,⟨Z1894,Z5978,Z1894,Z1894⟩,⟨(R u20 Z2684 20),Z6796,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z485,(R Z4368 u127 127),Z7728,Z485⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5528 u100 100),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2112 121),Z6168,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 Z2887 64),Z6900,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z679,(R Z4980 u96 96),Z679,Z679⟩,⟨(R u20 Z1399 20),(R Z5635 u96 96),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6434,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 Z3209 126),Z7060,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3569,Z7451,(R u1 Z45 1)⟩,⟨Z915,(R Z5310 u124 124),Z915,Z915⟩,⟨Z1734,(R Z5784 u124 124),Z1734,Z1734⟩,⟨Z2605,Z6668,Z2605,Z2605⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3782,Z7603,(R u71 (R Z333 u67 67) 71)⟩,⟨Z1106,(R Z5437 u96 96),Z1106,Z1106⟩,⟨(R (R Z1949 u46 46) u54 54),Z6020,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2757,Z6822,Z2757,Z2757⟩⟩,⟨⟨(R u76 (R u75 Z577 75) 76),(R (R Z4467 u96 96) u127 127),Z7753,(R u76 (R u75 Z577 75) 76)⟩,⟨(R u121 Z1279 121),Z5562,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2164,Z6296,Z2164,Z2164⟩,⟨(R u121 Z2950 121),Z6948,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z704,(R Z5010 u124 124),Z704,Z704⟩,⟨Z1475,(R (R Z5661 u100 100) u124 124),Z1475,Z1475⟩,⟨(R u126 Z2384 126),Z6484,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7097,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3633,Z7499,(R u20 Z160 20)⟩,⟨(R u20 Z974 20),(R Z5344 u96 96),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1770,(R Z5830 u124 124),Z1770,Z1770⟩,⟨Z2643,Z6718,Z2643,Z2643⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z3830,Z7641,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1128,(R Z5479 u124 124),Z1128,Z1128⟩,⟨(R u7 Z1993 7),Z6062,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2815 126),Z6847,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4713 u124 124),Z7791,(R u76 Z598 76)⟩,⟨Z1336,(R (R Z5588 u96 96) u100 100),Z1336,Z1336⟩,⟨Z2223,Z6352,Z2223,Z2223⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6975,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z5049 u124 124),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u126 Z1545 126),(R Z5682 u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2426,Z6528,Z2426,Z2426⟩,⟨Z3375,Z7143,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z270,Z3670,Z7530,Z270⟩,⟨(R u20 Z990 20),Z5373,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1826,(R Z5860 u124 124),Z1826,Z1826⟩,⟨Z2662,Z6746,Z2662,Z2662⟩⟩,⟨⟨(R Z462 u12 12),Z3881,Z7695,(R Z462 u12 12)⟩,⟨(R u71 Z1167 71),(R Z5511 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2064 104),Z6108,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2850,Z6879,Z2850,Z2850⟩⟩,⟨⟨Z641,(R Z4951 u127 127),Z641,Z641⟩,⟨Z1372,(R (R Z5607 u96 96) u127 127),Z1372,Z1372⟩,⟨Z2254,Z6392,Z2254,Z2254⟩,⟨(R (R Z3069 u124 124) u127 127),Z7002,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z802 76),(R Z5223 u100 100),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5701 u100 100) u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u104 Z2482 104),Z6576,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3447,Z7354,Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3456,Z7363,(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R (R Z5235 u96 96) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1612,(R (R Z5706 u100 100) u127 127),Z1612,Z1612⟩,⟨(R u104 Z2498 104),Z6594,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z288,Z3677,Z7544,Z288⟩,⟨Z1044,(R Z5381 u127 127),Z1044,Z1044⟩,⟨Z1834,(R Z5869 u124 124),Z1834,Z1834⟩,⟨Z2668,Z6775,Z2668,Z2668⟩⟩,⟨⟨Z472,(R Z4069 u96 96),Z7704,Z472⟩,⟨(R u71 Z1175 71),(R Z5516 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 (R Z2077 u100 100) 104),Z6130,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z2857,Z6888,Z2857,Z2857⟩⟩,⟨⟨Z650,(R Z4965 u127 127),Z650,Z650⟩,⟨(R u75 Z1379 75),(R Z5614 u96 96),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R Z2267 u12 12),Z6404,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7009,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3525,Z7419,(R u65 Z33 65)⟩,⟨Z895,Z5274,Z895,Z895⟩,⟨(R u65 Z1700 65),Z5757,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2563,Z6640,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z317 7),Z3738,Z7587,(R u7 Z317 7)⟩,⟨Z1076,Z5423,Z1076,Z1076⟩,⟨Z1911,Z5990,Z1911,Z1911⟩,⟨(R (R Z2715 u84 84) u100 100),Z6806,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u76 (R u75 Z523 75) 76),(R Z4416 u124 124),Z7737,(R u76 (R u75 Z523 75) 76)⟩,⟨Z1235,Z5537,Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z6248,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u104 Z2920 104),Z6923,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z686,(R Z4986 u96 96),Z686,Z686⟩,⟨(R u20 Z1409 20),(R (R Z5642 u96 96) u127 127),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2334,Z6446,Z2334,Z2334⟩,⟨(R u64 Z3221 64),Z7072,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,Z7464,(R u65 Z66 65)⟩,⟨Z956,Z5321,Z956,Z956⟩,⟨Z1755,(R Z5795 u127 127),Z1755,Z1755⟩,⟨Z2612,Z6696,Z2612,Z2612⟩⟩,⟨⟨(R u7 Z339 7),Z3789,Z7616,(R u7 Z339 7)⟩,⟨Z1114,(R (R Z5442 u96 96) u127 127),Z1114,Z1114⟩,⟨Z1957,Z6032,Z1957,Z1957⟩,⟨Z2767,Z6832,Z2767,Z2767⟩⟩,⟨⟨(R u76 (R u75 Z582 75) 76),(R Z4584 u124 124),Z7766,(R u76 (R u75 Z582 75) 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5575 u124 124),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2183,Z6316,Z2183,Z2183⟩,⟨(R u121 Z2955 121),Z6957,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z5019 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1487,(R Z5668 u100 100),Z1487,Z1487⟩,⟨(R u126 Z2393 126),Z6496,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3323,Z7119,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3645,Z7510,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z979 20),(R Z5349 u96 96),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1791,(R Z5835 u124 124),Z1791,Z1791⟩,⟨Z2648,Z6725,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z418 65),Z3854,Z7652,(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),(R Z5497 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6074,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2826,Z6856,Z2826,Z2826⟩⟩,⟨⟨Z615,Z4923,Z7800,Z615⟩,⟨Z1341,(R (R Z5593 u96 96) u100 100),Z1341,Z1341⟩,⟨(R u75 Z2234 75),Z6362,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u57 Z3021 57),Z6985,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z774,Z5193,Z774,Z774⟩,⟨Z1557,(R Z5690 u100 100),Z1557,Z1557⟩,⟨Z2432,Z6542,Z2432,Z2432⟩,⟨Z3385,Z7298,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3471,Z7368,(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z5241 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1623,(R Z5723 u124 124),Z1623,Z1623⟩,⟨(R u57 Z2512 57),Z6604,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z294,Z3710,Z7561,Z294⟩,⟨Z1050,(R Z5401 u124 124),Z1050,Z1050⟩,⟨Z1873,Z5956,Z1873,Z1873⟩,⟨Z2674,Z6783,Z2674,Z2674⟩⟩,⟨⟨(R u76 Z478 76),(R Z4204 u96 96),Z7712,(R u76 Z478 76)⟩,⟨(R u20 Z1193 20),(R (R Z5520 u96 96) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6142,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R Z2872 u127 127),Z6892,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z654,Z4970,Z654,Z654⟩,⟨(R u75 Z1386 75),(R Z5618 u96 96),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u76 Z2281 76),Z6412,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3198 126),Z7016,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3533,Z7437,(R u1 Z37 1)⟩,⟨Z908,(R Z5290 u124 124),Z908,Z908⟩,⟨Z1706,Z5768,Z1706,Z1706⟩,⟨(R (R Z2585 u54 54) u58 58),Z6648,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z3756,Z7591,(R u71 Z322 71)⟩,⟨Z1088,(R Z5429 u124 124),Z1088,Z1088⟩,⟨Z1921,Z6000,Z1921,Z1921⟩,⟨Z2719,Z6811,Z2719,Z2719⟩⟩,⟨⟨(R u75 Z531 75),(R Z4440 u96 96),Z7744,(R u75 Z531 75)⟩,⟨(R u121 Z1265 121),Z5542,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2131,Z6268,Z2131,Z2131⟩,⟨(R u57 Z2940 57),Z6932,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z693,(R Z4992 u100 100),Z693,Z693⟩,⟨Z1447,(R (R Z5648 u96 96) u124 124),Z1447,Z1447⟩,⟨Z2344,Z6456,Z2344,Z2344⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7078,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,Z7471,(R u65 Z70 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5327 u96 96),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1759 u100 100),(R Z5810 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2623,Z6704,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z362 71),Z3806,Z7622,(R u71 Z362 71)⟩,⟨Z1119,(R (R Z5453 u100 100) u127 127),Z1119,Z1119⟩,⟨(R u104 Z1965 104),Z6044,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z2800 126),Z6838,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4636,Z7774,(R u76 Z586 76)⟩,⟨Z1317,(R Z5580 u127 127),Z1317,Z1317⟩,⟨Z2188,Z6328,Z2188,Z2188⟩,⟨(R u121 Z2959 121),Z6963,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z5032,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1497,(R Z5672 u100 100),Z1497,Z1497⟩,⟨Z2402,Z6506,Z2402,Z2402⟩,⟨Z3351,Z7126,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3653,Z7518,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z983 20),(R Z5354 u100 100),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5850 u124 124),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2655,Z6733,Z2655,Z2655⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z3862,Z7667,(R u75 (R u65 Z427 65) 75)⟩,⟨(R u7 Z1146 7),(R Z5504 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z6086,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2832,Z6865,Z2832,Z2832⟩⟩,⟨⟨Z625,Z4933,Z7815,Z625⟩,⟨Z1363,(R Z5598 u96 96),Z1363,Z1363⟩,⟨Z2243,Z6370,Z2243,Z2243⟩,⟨(R u57 Z3031 57),Z6993,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z783 u12 12),(R Z5207 u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1577,(R Z5694 u100 100),Z1577,Z1577⟩,⟨(R Z2450 u127 127),Z6558,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3412,Z7322,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,Z7400,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R (R Z5246 u96 96) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),(R Z5741 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6618,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z298,Z3716,Z7569,Z298⟩,⟨Z1062,(R Z5413 u124 124),Z1062,Z1062⟩,⟨Z1885,Z5972,Z1885,Z1885⟩,⟨Z2680,Z6791,Z2680,Z2680⟩⟩,⟨⟨(R u76 Z482 76),(R Z4308 u124 124),Z7717,(R u76 Z482 76)⟩,⟨Z1206,(R Z5524 u100 100),Z1206,Z1206⟩,⟨(R u57 Z2089 57),Z6160,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2876 u127 127),Z6897,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4977 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1395,(R (R Z5624 u96 96) u127 127),Z1395,Z1395⟩,⟨(R (R Z2316 u46 46) u61 61),Z6422,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3206 126),Z7055,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,Z7445,(R u1 Z41 1)⟩,⟨(R Z912 u84 84),(R Z5305 u124 124),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1726,(R Z5777 u124 124),Z1726,Z1726⟩,⟨Z2596,Z6662,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z330 71),Z3776,Z7596,(R u71 Z330 71)⟩,⟨Z1103,(R Z5433 u96 96),Z1103,Z1103⟩,⟨Z1931,Z6014,Z1931,Z1931⟩,⟨(R (R Z2744 u54 54) u61 61),Z6817,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u76 (R u75 Z574 75) 76),(R (R Z4461 u96 96) u124 124),Z7750,(R u76 (R u75 Z574 75) 76)⟩,⟨(R u121 Z1274 121),(R Z5557 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6288,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2947 57),Z6938,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z701,(R (R Z5000 u100 100) u124 124),Z701,Z701⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5652 u96 96) u124 124) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),Z6468,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7091,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3613,Z7491,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z971 20),(R Z5341 u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1763,(R Z5826 u124 124),Z1763,Z1763⟩,⟨Z2637,Z6713,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z366 71),Z3822,Z7634,(R u71 Z366 71)⟩,⟨Z1125,Z5466,Z1125,Z1125⟩,⟨Z1977,Z6054,Z1977,Z1977⟩,⟨(R u126 Z2809 126),Z6842,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4688 u124 124),Z7780,(R u76 Z590 76)⟩,⟨Z1326,(R Z5585 u127 127),Z1326,Z1326⟩,⟨Z2217,Z6344,Z2217,Z2217⟩,⟨(R u121 Z2963 121),Z6969,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z745 71),(R Z5045 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1535 126),(R (R Z5678 u100 100) u124 124),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2417,Z6520,Z2417,Z2417⟩,⟨Z3359,Z7135,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z267,Z3665,Z7524,Z267⟩,⟨(R u20 Z987 20),Z5363,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1820,(R Z5855 u124 124),Z1820,Z1820⟩,⟨Z2659,Z6740,Z2659,Z2659⟩⟩,⟨⟨Z440,Z3868,Z7690,Z440⟩,⟨(R u71 Z1161 71),(R (R Z5508 u124 124) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z6096,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2839,Z6870,Z2839,Z2839⟩⟩,⟨⟨Z631,Z4942,Z7828,Z631⟩,⟨Z1368,(R Z5603 u96 96),Z1368,Z1368⟩,⟨Z2248,Z6380,Z2248,Z2248⟩,⟨(R u121 Z3058 121),Z6999,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z795 76),(R Z5220 u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1591,(R Z5698 u100 100),Z1591,Z1591⟩,⟨Z2454,Z6568,Z2454,Z2454⟩,⟨Z3443,Z7349,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3519,Z7412,(R u65 Z29 65)⟩,⟨(R u20 Z875 20),Z5261,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u65 Z1692 65),(R Z5749 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6626,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z312 7),Z3732,Z7581,(R u7 Z312 7)⟩,⟨Z1072,(R Z5418 u96 96),Z1072,Z1072⟩,⟨Z1895,Z5980,Z1895,Z1895⟩,⟨(R u20 Z2685 20),Z6799,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z486,(R Z4369 u96 96),Z7729,Z486⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5529 u100 100),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u121 Z2115 121),Z6236,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u104 Z2910 104),Z6918,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨Z680,(R Z4981 u96 96),Z680,Z680⟩,⟨Z1401,(R (R Z5636 u96 96) u124 124),Z1401,Z1401⟩,⟨Z2323,Z6436,Z2323,Z2323⟩,⟨(R (R u126 Z3210 126) u128 128),Z7061,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3570,Z7454,(R u65 Z62 65)⟩,⟨(R Z916 u84 84),(R (R Z5312 u124 124) u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1735,(R Z5785 u127 127),Z1735,Z1735⟩,⟨Z2607,Z6670,Z2607,Z2607⟩⟩,⟨⟨Z334,Z3783,Z7605,Z334⟩,⟨Z1107,(R Z5438 u96 96),Z1107,Z1107⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6022,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2758,Z6825,Z2758,Z2758⟩⟩,⟨⟨(R u76 (R u75 Z578 75) 76),(R (R Z4468 u96 96) u127 127),Z7755,(R u76 (R u75 Z578 75) 76)⟩,⟨(R u121 Z1280 121),Z5563,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,Z6300,Z2171,Z2171⟩,⟨(R u121 Z2951 121),Z6949,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z705,(R Z5011 u127 127),Z705,Z705⟩,⟨Z1476,(R (R Z5662 u100 100) u127 127),Z1476,Z1476⟩,⟨(R u126 Z2386 126),Z6486,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7099,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3635,Z7500,(R Z163 u12 12)⟩,⟨(R u20 Z975 20),(R Z5345 u96 96),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1773,(R Z5831 u127 127),Z1773,Z1773⟩,⟨Z2644,Z6720,Z2644,Z2644⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z3833,Z7643,(R u104 (R u71 Z370 71) 104)⟩,⟨Z1129,(R Z5480 u127 127),Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z6066,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2816 126),Z6848,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z599,(R Z4716 u124 124),Z7792,Z599⟩,⟨Z1337,(R (R Z5589 u96 96) u100 100),Z1337,Z1337⟩,⟨(R u75 Z2224 75),Z6354,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6976,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5050 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1546 126),(R Z5683 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2427,Z6532,Z2427,Z2427⟩,⟨Z3376,Z7168,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z271,Z3671,Z7531,Z271⟩,⟨(R u20 Z996 20),Z5375,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1827,(R (R Z5862 u124 124) u127 127),Z1827,Z1827⟩,⟨Z2663,Z6764,Z2663,Z2663⟩⟩,⟨⟨(R Z466 u12 12),Z3884,Z7696,(R Z466 u12 12)⟩,⟨(R u71 Z1169 71),(R Z5512 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2070 104),Z6110,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2851,Z6883,Z2851,Z2851⟩⟩,⟨⟨Z644,Z4952,Z644,Z644⟩,⟨(R u75 Z1373 75),(R Z5608 u96 96),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2256,Z6394,Z2256,Z2256⟩,⟨(R u64 Z3088 64),Z7003,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R Z808 u96 96),Z5227,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5702 u100 100),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u104 Z2485 104),Z6580,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3449,Z7355,Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3458,Z7364,(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z5237 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1614,(R (R (R Z5707 u100 100) u124 124) u127 127),Z1614,Z1614⟩,⟨(R Z2503 u128 128),Z6596,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z290,Z3679,Z7546,Z290⟩,⟨Z1046,(R Z5388 u124 124),Z1046,Z1046⟩,⟨Z1838,(R (R Z5871 u124 124) u127 127),Z1838,Z1838⟩,⟨Z2669,Z6779,Z2669,Z2669⟩⟩,⟨⟨Z473,(R Z4072 u96 96),Z7705,Z473⟩,⟨Z1177,(R Z5517 u96 96),Z1177,Z1177⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6132,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z2858,Z6889,Z2858,Z2858⟩⟩,⟨⟨Z651,(R Z4966 u96 96),Z651,Z651⟩,⟨(R u75 Z1381 75),(R (R Z5615 u96 96) u124 124),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2269,Z6406,Z2269,Z2269⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7013,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3528,Z7421,(R (R u65 Z34 65) u67 67)⟩,⟨Z897,(R Z5275 u124 124),Z897,Z897⟩,⟨(R u65 Z1701 65),(R Z5759 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,Z6642,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z318 71),Z3739,Z7588,(R u71 Z318 71)⟩,⟨Z1077,Z5425,Z1077,Z1077⟩,⟨Z1914,Z5992,Z1914,Z1914⟩,⟨(R (R (R Z2716 u84 84) u100 100) u124 124),Z6807,(R (R (R Z2716 u84 84) u100 100) u124 124),(R (R (R Z2716 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u76 (R u75 Z525 75) 76),(R Z4420 u127 127),Z7738,(R u76 (R u75 Z525 75) 76)⟩,⟨(R u57 Z1239 57),Z5538,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),Z6252,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u104 Z2923 104),Z6924,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨Z687,(R Z4987 u96 96),Z687,Z687⟩,⟨(R u20 Z1412 20),(R (R Z5645 u96 96) u124 124),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2336,Z6448,Z2336,Z2336⟩,⟨Z3231,Z7073,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,Z7466,(R u65 Z67 65)⟩,⟨Z958,Z5324,Z958,Z958⟩,⟨Z1756,(R Z5800 u124 124),Z1756,Z1756⟩,⟨Z2613,Z6698,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z340 7),Z3801,Z7617,(R u7 Z340 7)⟩,⟨Z1115,(R Z5444 u100 100),Z1115,Z1115⟩,⟨(R u104 Z1961 104),Z6038,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2769,Z6833,Z2769,Z2769⟩⟩,⟨⟨(R u76 Z583 76),Z4624,Z7768,(R u76 Z583 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5576 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2185,Z6318,Z2185,Z2185⟩,⟨(R u121 Z2956 121),Z6960,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5020 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1490,(R Z5669 u100 100),Z1490,Z1490⟩,⟨(R u126 Z2394 126),Z6500,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3326,Z7120,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3647,Z7512,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z980 20),(R (R Z5350 u96 96) u124 124),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1805,(R Z5836 u127 127),Z1805,Z1805⟩,⟨Z2649,Z6727,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z421 65),Z3858,Z7656,(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),(R Z5498 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6076,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2827,Z6859,Z2827,Z2827⟩⟩,⟨⟨Z620,(R Z4924 u96 96),Z7801,Z620⟩,⟨Z1346,(R (R Z5595 u96 96) u100 100),Z1346,Z1346⟩,⟨(R u75 Z2235 75),Z6364,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u57 Z3022 57),Z6988,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z779 u12 12),(R Z5195 u96 96),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1560,(R (R Z5691 u100 100) u124 124),Z1560,Z1560⟩,⟨Z2434,Z6546,Z2434,Z2434⟩,⟨Z3386,Z7299,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3472,Z7375,(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z5243 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u64 Z1625 64),(R Z5730 u124 124),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u57 Z2518 57),Z6606,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z295,Z3712,Z7566,Z295⟩,⟨Z1053,(R Z5406 u124 124),Z1053,Z1053⟩,⟨Z1874,Z5958,Z1874,Z1874⟩,⟨(R u20 Z2675 20),Z6784,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4248 u124 124),Z7714,(R u76 Z479 76)⟩,⟨(R u20 Z1195 20),(R Z5521 u100 100),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u104 (R Z2082 u100 100) 104),Z6144,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R Z2873 u127 127),Z6893,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z657,Z4971,Z657,Z657⟩,⟨(R u75 Z1387 75),(R Z5619 u96 96),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6416,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u126 Z3199 126),Z7018,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3534,Z7440,(R u1 Z38 1)⟩,⟨Z909,(R Z5296 u124 124),Z909,Z909⟩,⟨Z1712,Z5771,Z1712,Z1712⟩,⟨(R (R Z2586 u54 54) u58 58),Z6650,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z324 71),Z3757,Z7593,(R u71 Z324 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5430 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1922,Z6002,Z1922,Z1922⟩,⟨Z2735,Z6812,Z2735,Z2735⟩⟩,⟨⟨(R u75 Z538 75),(R Z4444 u96 96),Z7746,(R u75 Z538 75)⟩,⟨(R u121 Z1268 121),Z5548,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2136,Z6272,Z2136,Z2136⟩,⟨(R u57 Z2941 57),Z6933,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z695,(R Z4993 u100 100),Z695,Z695⟩,⟨Z1461,(R (R Z5649 u96 96) u127 127),Z1461,Z1461⟩,⟨Z2345,Z6460,Z2345,Z2345⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7083,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3606,Z7473,(R u65 Z71 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5338 u124 124),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1760 u100 100),(R Z5812 u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2632,Z6708,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z363 71),Z3808,Z7628,(R u71 Z363 71)⟩,⟨Z1121,Z5457,Z1121,Z1121⟩,⟨(R u104 Z1966 104),Z6046,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z2803 126),Z6839,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4644 u124 124),Z7776,(R u76 Z587 76)⟩,⟨Z1319,(R Z5582 u124 124),Z1319,Z1319⟩,⟨Z2189,Z6334,Z2189,Z2189⟩,⟨(R u121 Z2960 121),Z6964,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z739 71),(R Z5034 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1498,(R Z5673 u100 100),Z1498,Z1498⟩,⟨Z2404,Z6508,Z2404,Z2404⟩,⟨Z3352,Z7129,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3656,Z7520,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z984 20),(R Z5356 u100 100),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5851 u127 127),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2656,Z6735,Z2656,Z2656⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z3863,Z7672,(R u75 (R u65 Z428 65) 75)⟩,⟨(R u7 Z1148 7),(R Z5505 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z6090,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2833,Z6866,Z2833,Z2833⟩⟩,⟨⟨Z626,(R Z4935 u124 124),Z7820,Z626⟩,⟨(R Z1364 u11 11),(R Z5599 u96 96),(R Z1364 u11 11),(R Z1364 u11 11)⟩,⟨Z2244,Z6374,Z2244,Z2244⟩,⟨(R u57 Z3032 57),Z6994,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z785 76),Z5208,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1578,(R Z5695 u100 100),Z1578,Z1578⟩,⟨(R Z2451 u127 127),Z6560,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3413,Z7328,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,Z7404,(R u65 Z22 65)⟩,⟨Z859,(R Z5248 u100 100),Z859,Z859⟩,⟨(R u1 Z1666 1),(R Z5742 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6620,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3725,Z7576,(R u7 Z304 7)⟩,⟨Z1064,(R Z5414 u127 127),Z1064,Z1064⟩,⟨Z1888,Z5974,Z1888,Z1888⟩,⟨(R u20 Z2681 20),Z6793,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z483,(R Z4320 u96 96),Z7719,Z483⟩,⟨Z1212,(R Z5525 u100 100),Z1212,Z1212⟩,⟨(R u57 Z2093 57),Z6162,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2877 u127 127),Z6898,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4978 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u20 Z1396 20),(R (R Z5630 u96 96) u124 124),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6424,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z3207 126),Z7058,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,Z7446,(R u1 Z42 1)⟩,⟨(R Z913 u84 84),(R Z5308 u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1729,(R Z5778 u127 127),Z1729,Z1729⟩,⟨Z2598,Z6664,Z2598,Z2598⟩⟩,⟨⟨(R u71 Z331 71),Z3778,Z7601,(R u71 Z331 71)⟩,⟨Z1104,(R Z5434 u96 96),Z1104,Z1104⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6016,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2748,Z6818,Z2748,Z2748⟩⟩,⟨⟨(R u76 (R u75 Z575 75) 76),(R (R Z4463 u96 96) u124 124),Z7751,(R u76 (R u75 Z575 75) 76)⟩,⟨(R u121 Z1276 121),(R Z5558 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6292,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6939,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z702,(R (R Z5001 u100 100) u127 127),Z702,Z702⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5656 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z6472,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7093,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨Z141,Z3620,Z7494,Z141⟩,⟨(R u20 Z972 20),(R Z5342 u96 96),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z1764 u100 100),Z5828,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2640,Z6715,Z2640,Z2640⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3823,Z7636,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1126,(R Z5471 u124 124),Z1126,Z1126⟩,⟨(R u7 Z1990 7),Z6056,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2812 126),Z6844,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4704 u124 124),Z7781,(R u76 Z591 76)⟩,⟨Z1328,(R (R Z5586 u124 124) u127 127),Z1328,Z1328⟩,⟨Z2220,Z6348,Z2220,Z2220⟩,⟨(R u121 Z2964 121),Z6973,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z746 71),(R Z5046 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1536 126),(R (R Z5679 u100 100) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2423,Z6524,Z2423,Z2423⟩,⟨Z3372,Z7138,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z268,Z3666,Z7527,Z268⟩,⟨(R u20 Z988 20),(R Z5371 u124 124),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1821,(R Z5856 u127 127),Z1821,Z1821⟩,⟨Z2660,Z6741,Z2660,Z2660⟩⟩,⟨⟨Z459,Z3875,Z7691,Z459⟩,⟨(R u71 Z1163 71),(R (R Z5509 u96 96) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2058 104),Z6098,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2848,Z6872,Z2848,Z2848⟩⟩,⟨⟨Z632,Z4946,Z7831,Z632⟩,⟨Z1369,(R Z5604 u96 96),Z1369,Z1369⟩,⟨Z2250,Z6386,Z2250,Z2250⟩,⟨(R u121 Z3059 121),Z7000,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z797 76),(R Z5221 u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1600 u96 96),(R Z5699 u100 100),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2461,Z6570,Z2461,Z2461⟩,⟨Z3445,Z7351,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3521,Z7413,(R u65 Z30 65)⟩,⟨(R u20 Z877 20),(R Z5266 u124 124),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u65 Z1694 65),(R (R Z5752 u124 124) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),Z6628,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3733,Z7582,(R u7 Z314 7)⟩,⟨Z1073,(R Z5419 u100 100),Z1073,Z1073⟩,⟨Z1897,Z5984,Z1897,Z1897⟩,⟨(R u20 Z2686 20),Z6802,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z491,(R Z4372 u96 96),Z7732,Z491⟩,⟨(R Z1231 u84 84),(R (R Z5530 u100 100) u124 124),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2117 121),Z6238,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2911,Z6919,Z2911,Z2911⟩⟩,⟨⟨Z681,(R Z4982 u96 96),Z681,Z681⟩,⟨(R u20 Z1403 20),(R (R Z5637 u96 96) u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2325,Z6440,Z2325,Z2325⟩,⟨(R u64 Z3218 64),Z7064,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,Z7457,(R u65 Z63 65)⟩,⟨(R u20 Z926 20),(R Z5314 u96 96),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1743,(R Z5787 u127 127),Z1743,Z1743⟩,⟨Z2608,Z6672,Z2608,Z2608⟩⟩,⟨⟨(R u7 Z335 7),Z3784,Z7610,(R u7 Z335 7)⟩,⟨Z1108,(R Z5439 u96 96),Z1108,Z1108⟩,⟨(R u104 Z1951 104),Z6024,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2761,Z6827,Z2761,Z2761⟩⟩,⟨⟨(R u76 (R u75 Z579 75) 76),(R Z4473 u100 100),Z7757,(R u76 (R u75 Z579 75) 76)⟩,⟨Z1282,(R Z5564 u124 124),Z1282,Z1282⟩,⟨Z2175,Z6304,Z2175,Z2175⟩,⟨(R u121 Z2952 121),Z6950,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z707 7),Z5012,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1479,(R Z5663 u100 100),Z1479,Z1479⟩,⟨(R u126 Z2388 126),Z6488,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3319,Z7100,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z3641,Z7503,(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨(R u20 Z976 20),(R Z5346 u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1787,Z5832,Z1787,Z1787⟩,⟨Z2645,Z6721,Z2645,Z2645⟩⟩,⟨⟨Z387,Z3835,Z7645,Z387⟩,⟨(R u7 Z1132 7),(R Z5486 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z6068,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2818 126),Z6849,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z603,(R (R Z4731 u124 124) u127 127),Z7795,Z603⟩,⟨Z1338,(R (R Z5590 u96 96) u100 100),Z1338,Z1338⟩,⟨(R u75 Z2228 75),Z6356,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3018,Z6978,Z3018,Z3018⟩⟩,⟨⟨Z758,(R Z5052 u124 124),Z758,Z758⟩,⟨(R Z1547 u96 96),(R (R Z5685 u100 100) u124 124),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2428,Z6534,Z2428,Z2428⟩,⟨Z3378,Z7293,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z284,Z3672,Z7535,Z284⟩,⟨Z1023,Z5376,Z1023,Z1023⟩,⟨Z1828,(R Z5864 u124 124),Z1828,Z1828⟩,⟨Z2664,Z6769,Z2664,Z2664⟩⟩,⟨⟨(R u76 Z467 76),Z3898,Z7697,(R u76 Z467 76)⟩,⟨(R u71 Z1171 71),(R Z5513 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2071 104),Z6112,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2852,Z6885,Z2852,Z2852⟩⟩,⟨⟨Z646,(R Z4953 u96 96),Z646,Z646⟩,⟨(R u75 Z1375 75),(R Z5610 u96 96),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2259,Z6396,Z2259,Z2259⟩,⟨(R u64 Z3090 64),Z7005,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z811,Z5231,Z811,Z811⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5703 u100 100) u124 124),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u104 Z2489 104),Z6586,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3451,Z7358,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3469,Z7366,(R u1 Z9 1)⟩,⟨(R u65 Z845 65),(R Z5238 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 Z1615 64),(R Z5715 u124 124),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2507,Z6600,Z2507,Z2507⟩⟩,⟨⟨Z291,Z3707,Z7549,Z291⟩,⟨Z1047,(R Z5389 u127 127),Z1047,Z1047⟩,⟨(R Z1839 u40 40),(R (R Z5872 u124 124) u127 127),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u20 Z2670 20),Z6780,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z476,(R Z4116 u124 124),Z7708,Z476⟩,⟨Z1182,(R Z5518 u96 96),Z1182,Z1182⟩,⟨(R u104 (R Z2079 u100 100) 104),Z6136,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z2863,Z6890,Z2863,Z2863⟩⟩,⟨⟨Z652,(R Z4967 u100 100),Z652,Z652⟩,⟨(R u75 Z1384 75),(R (R Z5616 u96 96) u127 127),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u76 Z2272 76),Z6408,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7014,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3530,Z7427,Z35⟩,⟨Z899,(R Z5276 u127 127),Z899,Z899⟩,⟨(R u65 Z1703 65),(R Z5760 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6644,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z3752,Z7589,(R u71 Z320 71)⟩,⟨Z1079,Z5426,Z1079,Z1079⟩,⟨Z1919,Z5996,Z1919,Z1919⟩,⟨(R (R (R Z2717 u84 84) u100 100) u124 124),Z6808,(R (R (R Z2717 u84 84) u100 100) u124 124),(R (R (R Z2717 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u76 (R u75 Z526 75) 76),(R Z4428 u96 96),Z7739,(R u76 (R u75 Z526 75) 76)⟩,⟨(R u57 Z1242 57),(R Z5540 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z6260,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2926 u128 128),Z6925,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z689,(R (R Z4989 u96 96) u124 124),Z689,Z689⟩,⟨(R u76 Z1423 76),(R (R Z5646 u96 96) u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2339,Z6452,Z2339,Z2339⟩,⟨(R Z3237 u61 61),Z7074,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,Z7468,(R u65 Z68 65)⟩,⟨Z961,(R Z5325 u124 124),Z961,Z961⟩,⟨Z1757,(R Z5805 u124 124),Z1757,Z1757⟩,⟨Z2619,Z6700,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z342 7),Z3803,Z7619,(R u7 Z342 7)⟩,⟨Z1116,(R Z5447 u100 100),Z1116,Z1116⟩,⟨(R u104 Z1962 104),Z6040,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2770,Z6835,Z2770,Z2770⟩⟩,⟨⟨(R u76 Z584 76),Z4632,Z7769,(R u76 Z584 76)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5577,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2186,Z6320,Z2186,Z2186⟩,⟨(R u121 Z2957 121),Z6961,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5027 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1495,(R (R Z5670 u100 100) u124 124),Z1495,Z1495⟩,⟨Z2396,Z6502,Z2396,Z2396⟩,⟨Z3337,Z7121,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3649,Z7513,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z981 20),(R (R Z5351 u96 96) u127 127),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1808,(R (R Z5837 u124 124) u127 127),Z1808,Z1808⟩,⟨Z2651,Z6729,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z422 65),Z3859,Z7658,(R u65 Z422 65)⟩,⟨(R u7 Z1143 7),(R Z5501 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6078,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2828,Z6861,Z2828,Z2828⟩⟩,⟨⟨Z621,(R Z4925 u100 100),Z7802,Z621⟩,⟨Z1352,(R (R (R Z5596 u96 96) u100 100) u124 124),Z1352,Z1352⟩,⟨Z2236,Z6366,Z2236,Z2236⟩,⟨(R u57 Z3029 57),Z6990,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z780 u12 12),Z5198,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1566,(R (R Z5692 u100 100) u127 127),Z1566,Z1566⟩,⟨(R Z2448 u127 127),Z6548,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3388,Z7300,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,Z7377,(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R Z5244 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u64 Z1626 64),Z5732,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 Z2535 121),Z6614,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z296,Z3713,Z7567,Z296⟩,⟨Z1056,(R Z5407 u127 127),Z1056,Z1056⟩,⟨Z1876,Z5968,Z1876,Z1876⟩,⟨(R u20 Z2676 20),Z6786,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u76 Z480 76),Z4256,Z7715,(R u76 Z480 76)⟩,⟨Z1197,(R Z5522 u100 100),Z1197,Z1197⟩,⟨Z2083,Z6146,Z2083,Z2083⟩,⟨Z2874,Z6894,Z2874,Z2874⟩⟩,⟨⟨Z663,Z4975,Z663,Z663⟩,⟨Z1389,(R Z5620 u96 96),Z1389,Z1389⟩,⟨Z2295,Z6418,Z2295,Z2295⟩,⟨(R u126 Z3204 126),Z7020,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,Z7442,(R u1 Z39 1)⟩,⟨Z910,(R Z5301 u124 124),Z910,Z910⟩,⟨Z1723,(R Z5772 u124 124),Z1723,Z1723⟩,⟨Z2589,Z6652,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z325 71),Z3763,Z7594,(R u71 Z325 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5431 u96 96) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1923,Z6004,Z1923,Z1923⟩,⟨(R (R Z2740 u54 54) u61 61),Z6814,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R Z4448 u96 96),Z7747,(R u75 (R Z545 u67 67) 75)⟩,⟨(R u121 Z1270 121),(R Z5549 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,Z6280,Z2151,Z2151⟩,⟨(R u57 Z2945 57),Z6936,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z699,(R Z4994 u100 100),Z699,Z699⟩,⟨Z1464,(R (R Z5650 u96 96) u124 124),Z1464,Z1464⟩,⟨Z2346,Z6462,Z2346,Z2346⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7084,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3610,Z7475,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5339 u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1761 u100 100),(R (R Z5816 u124 124) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2634,Z6710,Z2634,Z2634⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3809,Z7632,(R u104 (R u71 Z364 71) 104)⟩,⟨Z1123,(R Z5462 u124 124),Z1123,Z1123⟩,⟨Z1968,Z6048,Z1968,Z1968⟩,⟨(R u126 Z2806 126),Z6840,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4648 u127 127),Z7778,(R u76 Z588 76)⟩,⟨Z1322,(R Z5583 u127 127),Z1322,Z1322⟩,⟨Z2194,Z6340,Z2194,Z2194⟩,⟨(R u121 Z2961 121),Z6965,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z740 71),(R Z5035 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1499,(R Z5674 u100 100),Z1499,Z1499⟩,⟨Z2407,Z6512,Z2407,Z2407⟩,⟨Z3353,Z7130,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3661,Z7521,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z985 20),(R Z5357 u100 100),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R (R Z1816 u67 67) u100 100),(R (R Z5852 u124 124) u127 127),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2657,Z6737,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z430 65),Z3864,Z7688,(R u65 Z430 65)⟩,⟨(R u7 Z1149 7),(R Z5506 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),Z6092,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2836,Z6867,Z2836,Z2836⟩⟩,⟨⟨Z628,(R Z4936 u127 127),Z7821,Z628⟩,⟨(R Z1365 u11 11),(R Z5600 u96 96),(R Z1365 u11 11),(R Z1365 u11 11)⟩,⟨Z2245,Z6376,Z2245,Z2245⟩,⟨(R u57 Z3033 57),Z6995,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z788,(R Z5209 u96 96),Z788,Z788⟩,⟨Z1579,(R (R Z5696 u100 100) u124 124),Z1579,Z1579⟩,⟨(R Z2452 u127 127),Z6562,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3415,Z7334,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3509,Z7407,(R u65 Z23 65)⟩,⟨Z864,(R Z5251 u100 100),Z864,Z864⟩,⟨(R u1 Z1672 1),(R Z5745 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),Z6622,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3727,Z7578,(R u7 Z305 7)⟩,⟨Z1067,(R Z5415 u124 124),Z1067,Z1067⟩,⟨Z1893,Z5976,Z1893,Z1893⟩,⟨(R u20 Z2682 20),Z6795,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z484,(R Z4364 u124 124),Z7727,Z484⟩,⟨Z1224,(R Z5527 u100 100),Z1224,Z1224⟩,⟨(R u57 Z2095 57),Z6164,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,Z6899,Z2878,Z2878⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4979 u96 96) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1398,(R (R Z5631 u96 96) u127 127),Z1398,Z1398⟩,⟨(R (R Z2319 u46 46) u61 61),Z6428,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u126 Z3208 126),Z7059,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3568,Z7449,(R u1 Z44 1)⟩,⟨(R Z914 u84 84),(R Z5309 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1730,(R Z5781 u124 124),Z1730,Z1730⟩,⟨Z2602,Z6666,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z332 71),Z3780,Z7602,(R u71 Z332 71)⟩,⟨Z1105,(R Z5435 u96 96),Z1105,Z1105⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6018,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2755,Z6819,Z2755,Z2755⟩⟩,⟨⟨(R u76 (R u75 Z576 75) 76),(R (R Z4464 u96 96) u124 124),Z7752,(R u76 (R u75 Z576 75) 76)⟩,⟨(R u121 Z1277 121),Z5561,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6294,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2949 121),Z6942,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z703,Z5006,Z703,Z703⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5657 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z6480,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7096,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3632,Z7497,(R u20 Z157 20)⟩,⟨(R u20 Z973 20),(R Z5343 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1765,Z5829,Z1765,Z1765⟩,⟨Z2642,Z6716,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z368 71),Z3824,Z7639,(R u71 Z368 71)⟩,⟨Z1127,(R Z5472 u127 127),Z1127,Z1127⟩,⟨(R u7 Z1992 7),Z6060,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2813 126),Z6846,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4707 u127 127),Z7783,(R u76 Z592 76)⟩,⟨Z1331,(R (R Z5587 u96 96) u100 100),Z1331,Z1331⟩,⟨(R u75 Z2222 75),Z6350,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6974,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5047,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u126 Z1544 126),(R Z5680 u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2425,Z6526,Z2425,Z2425⟩,⟨Z3373,Z7139,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z269,Z3668,Z7529,Z269⟩,⟨(R u20 Z989 20),(R Z5372 u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1822,(R Z5858 u124 124),Z1822,Z1822⟩,⟨Z2661,Z6744,Z2661,Z2661⟩⟩,⟨⟨(R Z461 u12 12),Z3880,Z7693,(R Z461 u12 12)⟩,⟨(R u71 Z1165 71),(R Z5510 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2059 104),Z6100,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2849,Z6878,Z2849,Z2849⟩⟩,⟨⟨Z635,(R Z4950 u124 124),Z7842,Z635⟩,⟨(R u75 Z1370 75),(R (R Z5606 u96 96) u124 124),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2253,Z6390,Z2253,Z2253⟩,⟨(R u121 Z3060 121),Z7001,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z799,(R Z5222 u96 96),Z799,Z799⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5700 u100 100) u124 124),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u64 Z2464 64),Z6572,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3446,Z7353,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3522,Z7414,(R u65 Z31 65)⟩,⟨(R u20 Z879 20),(R Z5267 u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u65 Z1695 65),Z5754,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),Z6632,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3735,Z7584,(R u7 Z315 7)⟩,⟨Z1074,Z5421,Z1074,Z1074⟩,⟨Z1903,Z5986,Z1903,Z1903⟩,⟨Z2693,Z6804,Z2693,Z2693⟩⟩,⟨⟨(R u76 (R u75 Z520 75) 76),Z4392,Z7733,(R u76 (R u75 Z520 75) 76)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5531 u100 100) u127 127),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u121 Z2119 121),Z6240,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u104 Z2914 104),Z6920,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z683,(R Z4983 u96 96),Z683,Z683⟩,⟨(R u20 Z1405 20),(R Z5640 u96 96),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2330,Z6442,Z2330,Z2330⟩,⟨(R u64 Z3219 64),Z7068,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,Z7459,(R u65 Z64 65)⟩,⟨Z943,Z5317,Z943,Z943⟩,⟨Z1744,(R (R Z5788 u124 124) u127 127),Z1744,Z1744⟩,⟨Z2610,Z6690,Z2610,Z2610⟩⟩,⟨⟨(R u7 Z336 7),Z3786,Z7612,(R u7 Z336 7)⟩,⟨Z1110,(R Z5440 u96 96),Z1110,Z1110⟩,⟨(R u104 Z1954 104),Z6028,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2764,Z6829,Z2764,Z2764⟩⟩,⟨⟨(R u76 (R u75 Z580 75) 76),(R (R Z4508 u100 100) u124 124),Z7763,(R u76 (R u75 Z580 75) 76)⟩,⟨Z1288,(R Z5565 u127 127),Z1288,Z1288⟩,⟨Z2177,Z6308,Z2177,Z2177⟩,⟨(R u121 Z2953 121),Z6951,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z713 7),Z5015,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1481,(R Z5665 u100 100),Z1481,Z1481⟩,⟨(R u126 Z2390 126),Z6492,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3321,Z7105,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z194,Z3642,Z7504,Z194⟩,⟨(R u20 Z977 20),(R Z5347 u96 96),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1788,(R Z5833 u124 124),Z1788,Z1788⟩,⟨Z2646,Z6723,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z392 1),Z3837,Z7646,(R u1 Z392 1)⟩,⟨(R u7 Z1135 7),(R Z5487 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z6070,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2821,Z6852,Z2821,Z2821⟩⟩,⟨⟨Z606,(R (R Z4732 u124 124) u127 127),Z7797,Z606⟩,⟨Z1339,(R (R Z5591 u96 96) u100 100),Z1339,Z1339⟩,⟨(R u75 Z2230 75),Z6358,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u57 Z3019 57),Z6980,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z761,(R Z5054 u124 124),Z761,Z761⟩,⟨Z1553,(R (R Z5686 u100 100) u127 127),Z1553,Z1553⟩,⟨Z2429,Z6536,Z2429,Z2429⟩,⟨Z3382,Z7294,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z285,Z3674,Z7540,Z285⟩,⟨Z1025,Z5378,Z1025,Z1025⟩,⟨Z1832,(R Z5866 u124 124),Z1832,Z1832⟩,⟨Z2665,Z6770,Z2665,Z2665⟩⟩,⟨⟨(R u76 Z469 76),(R Z3922 u96 96),Z7701,(R u76 Z469 76)⟩,⟨(R u71 Z1172 71),(R Z5514 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2072 104),Z6118,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2854,Z6886,Z2854,Z2854⟩⟩,⟨⟨Z647,Z4957,Z647,Z647⟩,⟨Z1376,(R Z5611 u96 96),Z1376,Z1376⟩,⟨(R Z2264 u12 12),Z6398,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3091,Z7007,Z3091,Z3091⟩⟩,⟨⟨(R u1 Z817 1),(R Z5233 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1605 u127 127),(R (R Z5704 u100 100) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u104 Z2491 104),Z6588,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3454,Z7359,Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41656 ok41656)
