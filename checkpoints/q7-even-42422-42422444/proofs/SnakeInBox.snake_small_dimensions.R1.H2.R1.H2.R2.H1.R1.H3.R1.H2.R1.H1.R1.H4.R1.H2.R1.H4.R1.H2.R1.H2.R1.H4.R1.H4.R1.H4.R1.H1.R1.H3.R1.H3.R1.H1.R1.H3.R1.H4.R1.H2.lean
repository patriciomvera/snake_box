import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s20652 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 837764092986343468) (lf 286739) (lf 286739)) (node (lf 103915728511117) (lf 9150621006130030886998) (lf 103915728511117) (lf 103915728511117)) (node (lf 16711852233) (lf 7453313359374526644262) (lf 16711852233) (lf 16711852233)) (lf 3227927)) (node (node (lf 10805715085) (lf 8412724202890844700724) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925142) (lf 1103503963892465676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 57731139264581) (lf 3506535)) (node (node (lf 981886983751221386) (lf 918836583665762362) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15235375299) (lf 1103489672254357546) (lf 15235375299) (lf 15235375299)) (lf 132506789404873) (lf 918820090991345692)) (node (node (lf 125906229436579) (lf 1117018059967332416) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336231399437) (lf 7453313345080875483148) (lf 42336231399437) (lf 42336231399437)) (lf 9224480056518695862450) (lf 100064014286888))) (node (node (node (lf 4630585349) (lf 918828889097732140) (lf 4630585349) (lf 4630585349)) (node (lf 16107577516) (lf 1080987063388291168) (lf 16107577516) (lf 16107577516)) (node (lf 122610245001371) (lf 8560145035292481929272) (lf 122610245001371) (lf 122610245001371)) (lf 3424565)) (node (node (lf 14161240211) (lf 1116991672091082804) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 1130491477466808342) (lf 12416639157) (lf 12416639157)) (lf 9003074085041038983332) (lf 3408249)) (node (node (lf 103914386137229) (lf 1035930177333149754) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907840311429) (lf 1103492972534120516) (lf 125907840311429) (lf 125907840311429)) (lf 16175177957) (lf 9150539909450900865052)) (node (node (lf 15436406946) (lf 954873080621727816) (lf 15436406946) (lf 15436406946)) (node (lf 6510190665) (lf 5903651740395191353366) (lf 6510190665) (lf 6510190665)) (lf 16712130743) (lf 918844280247222312))) (node (node (node (lf 145138219294724) (lf 8412535051706494795828) (lf 145138219294724) (lf 145138219294724)) (node (lf 1482805) (lf 1117019159881777254) (lf 1482805) (lf 1482805)) (lf 8265136760400524181660) (lf 3440973)) (node (node (lf 1252047979033059346) (lf 1008906378532094006) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 9224227824150620029082) (lf 1130504671874973722) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15504007335) (lf 125353654517824)) (node (node (lf 778303) (lf 1026932871938015296) (lf 778303) (lf 778303)) (node (lf 126458200178882) (lf 8560036922513145774088) (lf 126458200178882) (lf 126458200178882)) (lf 1974385) (lf 1116978477951549468)) (node (node (lf 57728185999397) (lf 954875279644983372) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430134467) (lf 6125057707475405668378) (lf 14430134467) (lf 14430134467)) (lf 2007277) (lf 1117009263874179112))) (node (node (node (lf 112709673787525) (lf 8265042163909842763828) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339772698647) (lf 1103489669972656136) (lf 31339772698647) (lf 31339772698647)) (lf 6510338081) (lf 3490135)) (node (node (lf 12416458889) (lf 9150548930943806783542) (lf 12416458889) (lf 12416458889)) (node (lf 12819316918) (lf 1130507971080994852) (lf 12819316918) (lf 12819316918)) (lf 57731273269289) (lf 774704902110019612)) (node (node (lf 15235063971) (lf 1080981565829988416) (lf 15235063971) (lf 15235063971)) (node (lf 15638012041) (lf 6051252709085342334988) (lf 15638012041) (lf 15638012041)) (lf 1666396739890462770) (lf 1026919677798285352)) (node (node (lf 1417261) (lf 8412724220483030745172) (lf 1417261) (lf 1417261)) (node (lf 1827031) (lf 7231889378995314442276) (lf 1827031) (lf 1827031)) (lf 925793) (lf 1080990361923141672)))) (node (node (node (node (lf 1597573) (lf 981879282807078956) (lf 1597573) (lf 1597573)) (node (lf 8707655931444491223180) (lf 1008926171754922074) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1843401) (lf 8560145025396877279270) (lf 1843401) (lf 1843401)) (lf 3522845)) (node (node (lf 11879587985) (lf 9150593965840568942644) (lf 11879587985) (lf 11879587985)) (node (lf 1515577) (lf 1103469879568367636) (lf 1515577) (lf 1515577)) (lf 13134550210374361710628) (lf 3441003)) (node (node (lf 15944730714125) (lf 1008908577555349562) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 1103486374658949176) (lf 55531042054213) (lf 55531042054213)) (lf 136904835899593) (lf 1026906483658850332)) (node (node (lf 125906229436549) (lf 1117019159478976576) (lf 125906229436549) (lf 125906229436549)) (node (lf 1062970472097464516) (lf 6789095454835348815892) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2007221) (lf 109955995140136))) (node (node (node (lf 2483200005) (lf 954857687458938924) (lf 2483200005) (lf 2483200005)) (node (lf 3959857203) (lf 1080987064327864416) (lf 3959857203) (lf 3959857203)) (node (lf 9224362949183415074970) (lf 8560172056890246201400) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3359031)) (node (node (lf 10182836931262867980292) (lf 7896044233139708969014) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136351858475188) (lf 1103483073842315286) (lf 136351858475188) (lf 136351858475188)) (lf 13208400238713586335782) (lf 3187075)) (node (node (lf 8117414157133615939724) (lf 918844280247222336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8412634141899923931268) (lf 1130531063375659082) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906676909) (lf 8486511165991677591580)) (node (node (lf 31338833174565) (lf 8486529204579442917448) (lf 31338833174565) (lf 31338833174565)) (node (lf 184725470281800) (lf 6789140491931134230550) (lf 184725470281800) (lf 184725470281800)) (lf 1117028512710705334) (lf 1035937872303685672))) (node (node (node (lf 145140367032329) (lf 918833285130879028) (lf 145140367032329) (lf 145140367032329)) (node (lf 11363446580124630417428) (lf 1117024657439916144) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6510338139) (lf 3211601)) (node (node (lf 10805764245) (lf 1080963973643763766) (lf 10805764245) (lf 10805764245)) (node (lf 12685107381) (lf 1103473178908606496) (lf 12685107381) (lf 12685107381)) (lf 16577781927) (lf 1117015862219309152)) (node (node (lf 15100813469) (lf 112158642372672) (lf 15100813469) (lf 15100813469)) (node (lf 57729259970569) (lf 7231952413996934955016) (lf 57729259970569) (lf 57729259970569)) (lf 132507192074417) (lf 1008900880973791272)) (node (node (lf 57727649128457) (lf 1008918475173527628) (lf 57727649128457) (lf 57727649128457)) (node (lf 8043744303020015894674) (lf 7231952423892539605018) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1941693) (lf 117656200593448))) (node (node (node (lf 112711552835717) (lf 918833288486420532) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091763) (lf 1130534357481406472) (lf 105015777091763) (lf 105015777091763)) (lf 123709958095008) (lf 3473755)) (node (node (lf 828750302433935496) (lf 8412724203990356328502) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35738356228129) (lf 1103512761596231716) (lf 35738356228129) (lf 35738356228129)) (lf 66527500738633) (lf 9150395794262824747036)) (node (node (lf 12013887651) (lf 1080983764853276736) (lf 12013887651) (lf 12013887651)) (node (lf 1486246156249423938) (lf 6789140486433576091660) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 2007251) (lf 1116991671687872552)) (node (node (lf 26941055082509) (lf 9150611997831264501844) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134423) (lf 8560081973902582349860) (lf 14430134423) (lf 14430134423)) (lf 3178761) (lf 8456585256)))) (node (node (node (node (lf 1335443) (lf 94565114052652) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 119855224012890) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 8560118005998136262698) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 10134659219) (lf 1026919679543509044) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 1103486372243030036) (lf 35737953558569) (lf 35737953558569)) (lf 128108474425509) (lf 3285391)) (node (node (lf 1279039888305586188) (lf 1080966172667019322) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907571876035) (lf 1130514569493037112) (lf 125907571876035) (lf 125907571876035)) (lf 1117020816129425608) (lf 1116978477548437532)) (node (node (lf 1026919682161262724) (lf 8456585280) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707854107422429315212) (lf 7010483405318030360596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121147447) (lf 119852807749672))) (node (node (node (lf 13221568645) (lf 9150611975841031946284) (lf 13221568645) (lf 13221568645)) (node (lf 12148170915) (lf 1117018059967381604) (lf 12148170915) (lf 12148170915)) (node (lf 14832853197) (lf 8781695115361749106744) (lf 14832853197) (lf 14832853197)) (lf 3440955)) (node (node (lf 12147990677) (lf 8486340043499488362550) (lf 12147990677) (lf 12147990677)) (node (lf 1414164371814629402) (lf 1130514567211335702) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 135805726957799) (lf 98965375057960)) (node (node (lf 270359) (lf 1026930672914726976) (lf 270359) (lf 270359)) (node (lf 15503843529) (lf 6789095448238279049224) (lf 15503843529) (lf 15503843529)) (lf 62129856929895) (lf 8855464061865049227292)) (node (node (lf 26940786663433) (lf 1026930674659786824) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839167571) (lf 8560081966206000955414) (lf 5839167571) (lf 5839167571)) (lf 16712130793) (lf 954875276826345512))) (node (node (node (lf 1269899) (lf 1008905279020466228) (lf 1269899) (lf 1269899)) (node (lf 9002857885867424759972) (lf 1103469878763061256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123710025195727) (lf 3391829)) (node (node (lf 12416376969) (lf 8265060179407863906358) (lf 12416376969) (lf 12416376969)) (node (lf 12685058205) (lf 1103489671583268896) (lf 12685058205) (lf 12685058205)) (lf 66527500755045) (lf 136348771008632)) (node (node (lf 2617548835) (lf 1035944469373550656) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 6051198665889813790732) (lf 15638012101) (lf 15638012101)) (lf 132507124957360) (lf 819754091852234792)) (node (node (lf 58827831877675) (lf 8855473095452583051340) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531270608053633044) (lf 8560081971703559094304) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 69826438225983) (lf 1035951066443415592))) (node (node (node (lf 7527046280383705464964) (lf 9150539922645040398388) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802505339063) (lf 1103472078054785036) (lf 135802505339063) (lf 135802505339063)) (lf 7181492323) (lf 3375461)) (node (node (lf 102814874558611) (lf 1008906380545622070) (lf 102814874558611) (lf 102814874558611)) (node (lf 1614019) (lf 1130507971215212582) (lf 1614019) (lf 1614019)) (lf 66528037642281) (lf 7896026204447548293148)) (node (node (lf 29140078370853) (lf 1035951066443415616) (lf 29140078370853) (lf 29140078370853)) (node (lf 120410416439491) (lf 7231871351402665394188) (lf 120410416439491) (lf 120410416439491)) (lf 2023635) (lf 918834384642424872)) (node (node (lf 97318390292645) (lf 1080980467258097748) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101255881) (lf 7453367401470543560740) (lf 15101255881) (lf 15101255881)) (lf 3293449) (lf 810742495222071340)))) (node (node (node (node (lf 1089541) (lf 7822338316140471222316) (lf 1089541) (lf 1089541)) (node (lf 62126769446953) (lf 8855464099248444571744) (lf 62126769446953) (lf 62126769446953)) (node (lf 1558295504352788506) (lf 8560118009296671146032) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3522861)) (node (node (lf 10403111059) (lf 1116991671688314932) (lf 10403111059) (lf 10403111059)) (node (lf 66524816023605) (lf 1103503964429336596) (lf 66524816023605) (lf 66524816023605)) (lf 9003074085041039229124) (lf 3424627)) (node (node (lf 103914386186381) (lf 963872583295090746) (lf 103914386186381) (lf 103914386186381)) (node (lf 112713432342661) (lf 1130514569895690302) (lf 112713432342661) (lf 112713432342661)) (lf 1630363545429098570) (lf 9150485866255372320796)) (node (node (lf 1324087979945549858) (lf 7896125307828606435400) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 16040714443) (lf 6789149498030877360148) (lf 16040714443) (lf 16040714443)) (lf 7986798679) (lf 7114063912))) (node (node (node (lf 11074183301) (lf 9150666019036560490540) (lf 11074183301) (lf 11074183301)) (node (lf 12282388627) (lf 1117018060370149476) (lf 12282388627) (lf 12282388627)) (lf 15101304989) (lf 3457353)) (node (node (lf 117110136348821) (lf 918834384642506806) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916399583387) (lf 1103469879971020826) (lf 103916399583387) (lf 103916399583387)) (lf 135805324288167) (lf 1116987274916986924)) (node (node (lf 516123) (lf 109959619084352) (lf 516123) (lf 516123)) (node (lf 117661570236610) (lf 6789140484234552836104) (lf 117661570236610) (lf 117661570236610)) (lf 132507192058063) (lf 1035913684658733084)) (node (node (lf 57727112241161) (lf 9150666034429723279432) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698586323) (lf 8781695096670051434518) (lf 14698586323) (lf 14698586323)) (lf 2056379) (lf 1117004865827602472))) (node (node (node (lf 42334217805837) (lf 1080962874132135988) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424645268) (lf 1103483072902791176) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 123160269373646) (lf 3539285)) (node (node (lf 12416458901) (lf 8412670160794827784246) (lf 12416458901) (lf 12416458901)) (node (lf 35738356244535) (lf 1103475378200330276) (lf 35738356244535) (lf 35738356244535)) (lf 62129454243913) (lf 954848888546983964)) (node (node (lf 2886000675) (lf 116556688949312) (lf 2886000675) (lf 2886000675)) (node (lf 15638012041) (lf 8559964867118130970636) (lf 15638012041) (lf 15638012041)) (lf 974899) (lf 954862082686615592)) (node (node (lf 94569476931722) (lf 1117004866230616140) (lf 94569476931722) (lf 94569476931722)) (node (lf 1761367) (lf 6494001601647080685604) (lf 1761367) (lf 1761367)) (lf 1040449) (lf 1035953265466703912))) (node (node (node (lf 1695889) (lf 9150548929844295155764) (lf 1695889) (lf 1695889)) (node (lf 105015642742935) (lf 1103483073171226636) (lf 105015642742935) (lf 105015642742935)) (lf 15504007363) (lf 3506533)) (node (node (lf 837755303000948874) (lf 1116992771199942710) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1663171) (lf 1103503965637296166) (lf 1663171) (lf 1663171)) (lf 132506789404901) (lf 9150404801462079504412)) (node (node (lf 88253503491431971867082756) (lf 123153758814272) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 981897982089117834) (lf 6789194529629104635916) (lf 981897982089117834) (lf 981897982089117834)) (lf 2056371) (lf 1008906378532012072)) (node (node (lf 130303739125925) (lf 8412724221582542372950) (lf 130303739125925) (lf 130303739125925)) (node (lf 1761481) (lf 6789194543922755797030) (lf 1761481) (lf 1761481)) (lf 3244301) (lf 810742499382820908))))) (node (node (node (node (node (lf 1138821) (lf 837764097147093036) (lf 1138821) (lf 1138821)) (node (lf 103915460010125) (lf 1035945570495938646) (lf 103915460010125) (lf 103915460010125)) (node (lf 1745097) (lf 8191183122324250886182) (lf 1745097) (lf 1745097)) (lf 3277083)) (node (node (lf 11879456909) (lf 8486511179185817124916) (lf 11879456909) (lf 11879456909)) (node (lf 9076626847213796245654) (lf 1103509461450686476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 57731139018789) (lf 3309929)) (node (node (lf 1286173) (lf 954865381221597242) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1130514568553513002) (lf 1613893) (lf 1613893)) (lf 136904835915977) (lf 954848888547180572)) (node (node (lf 99517413499013) (lf 125352782102592) (lf 99517413499013) (lf 99517413499013)) (node (lf 5167947789) (lf 8560117989505461846028) (lf 5167947789) (lf 5167947789)) (lf 2040053) (lf 102258876825640))) (node (node (node (lf 1409392645) (lf 8855355984270085161004) (lf 1409392645) (lf 1409392645)) (node (lf 16107577488) (lf 1117015860944126048) (lf 16107577488) (lf 16107577488)) (node (lf 9224371956933029675210) (lf 8781505964177399201848) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3473717)) (node (node (lf 1220629) (lf 837769590544482358) (lf 1220629) (lf 1220629)) (node (lf 136901614297269) (lf 1103473178237517846) (lf 136901614297269) (lf 136901614297269)) (lf 1892455) (lf 3449251)) (node (node (lf 6936696433977169445004) (lf 102263037968442) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125908377182341) (lf 1103509465208782916) (lf 125908377182341) (lf 125908377182341)) (lf 16175177933) (lf 954848891365916700)) (node (node (lf 126456052375714) (lf 963880279876485192) (lf 126456052375714) (lf 126456052375714)) (node (lf 7583932489) (lf 7010456384819777716246) (lf 7583932489) (lf 7583932489)) (lf 16577781975) (lf 954873077803057192))) (node (node (node (lf 145140366778372) (lf 8855256909476329340980) (lf 145140366778372) (lf 145140366778372)) (node (lf 31339638464533) (lf 1117024657037197418) (lf 31339638464533) (lf 31339638464533)) (lf 1826911) (lf 3457357)) (node (node (lf 12282159251) (lf 1026920777310011446) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 1130507970409906202) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16577847527) (lf 9329000512)) (node (node (lf 1318945) (lf 1035940071326974016) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 6789194527430081380360) (lf 1646665) (lf 1646665)) (lf 7584211049) (lf 94562295316520)) (node (node (lf 57727112224777) (lf 8265105227498765598796) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430134419) (lf 6789140494130157486106) (lf 14430134419) (lf 14430134419)) (lf 2007261) (lf 116556688949288))) (node (node (node (lf 112710479126669) (lf 9150485879449511854132) (lf 112710479126669) (lf 112710479126669)) (node (lf 30239992635415) (lf 1130514566271811592) (lf 30239992635415) (lf 30239992635415)) (lf 794657) (lf 3359067)) (node (node (lf 1319049) (lf 963870384271835190) (lf 1319049) (lf 1319049)) (node (lf 1564858) (lf 1103489671851704356) (lf 1564858) (lf 1564858)) (lf 66528037642341) (lf 774704906270769180)) (node (node (lf 11476983971) (lf 1117010363385823296) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 6789122472035066576908) (lf 1663051) (lf 1663051)) (lf 2023669) (lf 1035926877187244072)) (node (node (lf 26941055131685) (lf 9150593983432754987092) (lf 26941055131685) (lf 26941055131685)) (node (lf 14967038103) (lf 8560054952304818077732) (lf 14967038103) (lf 14967038103)) (lf 925761) (lf 1117019159478976552)))) (node (node (node (node (lf 1204363) (lf 1008900880973955116) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486540) (lf 1026940570264436826) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 2040033) (lf 6789194546121779052586) (lf 2040033) (lf 2040033)) (lf 3195173)) (node (node (lf 792721505079361672) (lf 1008905281033994292) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 35737953558581) (lf 1103472078591655956) (lf 35737953558581) (lf 35737953558581)) (lf 1603336999258325028) (lf 3457387)) (node (node (lf 18143888187405) (lf 1026922976333267002) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 1130507972423172152) (lf 55531042086981) (lf 55531042086981)) (lf 136905372803273) (lf 1035913683047809052)) (node (node (lf 810742502000967812) (lf 126452293746752) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 990904631520952460) (lf 7010456383720266088468) (lf 990904631520952460) (lf 990904631520952460)) (lf 8523817079) (lf 112155286831144))) (node (node (node (lf 9463472261) (lf 8412724198492798189612) (lf 9463472261) (lf 9463472261)) (node (lf 3959873587) (lf 1117015861346893920) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956382669815962) (lf 8781532985775163473976) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277113)) (node (node (lf 10182981059645083369476) (lf 8043618185729653817398) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1531963) (lf 1130504671606538262) (lf 1531963) (lf 1531963)) (lf 131407277777123) (lf 3219847)) (node (node (lf 8117414155484147122316) (lf 954873077803057216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412670170696942895236) (lf 1103509466953613406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906480301) (lf 8855446047466539712540)) (node (node (lf 22542605918217) (lf 1026930673317609544) (lf 22542605918217) (lf 22542605918217)) (node (lf 184725470445644) (lf 8560027923010472411158) (lf 184725470445644) (lf 184725470445644)) (lf 2039929) (lf 1080973869248479272))) (node (node (node (lf 13490069641) (lf 954862082686713908) (lf 13490069641) (lf 13490069641)) (node (lf 1387137825643986964) (lf 1103464381204840456) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 69825498701911) (lf 3244369)) (node (node (lf 10134659209) (lf 1116992771199598646) (lf 10134659209) (lf 10134659209)) (node (lf 12685107373) (lf 1103483074513403936) (lf 12685107373) (lf 12685107373)) (lf 9076870068535266394278) (lf 123154631475296)) (node (node (lf 123705863938193) (lf 963886874261880896) (lf 123705863938193) (lf 123705863938193)) (node (lf 7047028745) (lf 7453313342881852227592) (lf 7047028745) (lf 7047028745)) (lf 132507057856689) (lf 1026915279751708712)) (node (node (lf 57728185999369) (lf 1026932872340865100) (lf 57728185999369) (lf 57728185999369)) (node (lf 1744981) (lf 6789140497428692369440) (lf 1744981) (lf 1744981)) (lf 1810621) (lf 1117012562409111592))) (node (node (node (lf 112711552966797) (lf 8265096207105371308084) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957927) (lf 1103463281961631756) (lf 101717107957927) (lf 101717107957927)) (lf 1859683) (lf 3490139)) (node (node (lf 1269787) (lf 8486511180285328752694) (lf 1269787) (lf 1269787)) (node (lf 4362543137) (lf 1130496976098770982) (lf 4362543137) (lf 4362543137)) (lf 66527500738601) (lf 810733703289798684)) (node (node (lf 15235113123) (lf 1117012562409111616) (lf 15235113123) (lf 15235113123)) (node (lf 113813212455107) (lf 7231862344203410636812) (lf 113813212455107) (lf 113813212455107)) (lf 2007219) (lf 98964502642728)) (node (node (lf 1351106279510458404) (lf 1026937271729553492) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14967038103) (lf 7010591500505180471332) (lf 14967038103) (lf 14967038103)) (lf 3211529) (lf 1117024657037197352)))) (node (node (node (node (lf 1597587) (lf 1116987273641459756) (lf 1597587) (lf 1597587)) (node (lf 35737416605737) (lf 1080983765792981082) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232909840411) (lf 8560172049193664806954) (lf 52232909840411) (lf 52232909840411)) (lf 3375405)) (node (node (lf 10403094675) (lf 8855473082258443518004) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023607) (lf 1130507970007253012) (lf 66524816023607) (lf 66524816023607)) (lf 125909316706469) (lf 3482023)) (node (node (lf 88521223397525) (lf 1116994970222854202) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840311491) (lf 1103503966845255736) (lf 125907840311491) (lf 125907840311491)) (lf 1117024664621465800) (lf 85770363207708)) (node (node (lf 1026919682631049348) (lf 1117024657037197376) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1062970472097415308) (lf 8560009907512451268628) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8523800679) (lf 123151745286184))) (node (node (node (lf 10000375941) (lf 1026915281496997932) (lf 10000375941) (lf 10000375941)) (node (lf 12148170899) (lf 125352782151780) (lf 12148170899) (lf 12148170899)) (node (lf 14832853149) (lf 8560199085085080240196) (lf 14832853149) (lf 14832853149)) (lf 3350935)) (node (node (lf 14295474325) (lf 837769593363054646) (lf 14295474325) (lf 14295474325)) (node (lf 1414162721943142426) (lf 1130525562327777302) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 16040927463) (lf 9328656424)) (node (node (lf 516129) (lf 1035937872303685696) (lf 516129) (lf 516129)) (node (lf 15503909065) (lf 6789122469836043321352) (lf 15503909065) (lf 15503909065)) (lf 69826572574827) (lf 9150611967044938924060)) (node (node (lf 57727649128487) (lf 8855473093253559795784) (lf 57727649128487) (lf 57727649128487)) (node (lf 6107603027) (lf 8560117995003019984918) (lf 6107603027) (lf 6107603027)) (lf 16712016057) (lf 1008918473160097832))) (node (node (node (lf 1400971) (lf 1026919677798383668) (lf 1400971) (lf 1400971)) (node (lf 9002857885867424759956) (lf 1130491476527284232) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 122610245099727) (lf 3424597)) (node (node (lf 1237129) (lf 8855355989767643299894) (lf 1237129) (lf 1237129)) (node (lf 12684992669) (lf 1103492970118201376) (lf 12684992669) (lf 12684992669)) (lf 57731273498697) (lf 810733698323644444)) (node (node (lf 2885984291) (lf 116555346772032) (lf 2885984291) (lf 2885984291)) (node (lf 13490495625) (lf 6789068428839538032652) (lf 13490495625) (lf 13490495625)) (lf 132506990739632) (lf 98960341893160)) (node (node (lf 1342130966025822242) (lf 1117004865827848268) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 186922681532436) (lf 7231952427191074488352) (lf 186922681532436) (lf 186922681532436)) (lf 1040505) (lf 1080987063388209192))) (node (node (node (lf 7527046286980976582794) (lf 954862085505450036) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015642841255) (lf 1130493675819008012) (lf 105015642841255) (lf 105015642841255)) (lf 15504023779) (lf 3391845)) (node (node (lf 120407060603027) (lf 8486529194683838267446) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 1103489671985922086) (lf 13624713411) (lf 13624713411)) (lf 62129453998121) (lf 8264961085922410414108)) (node (node (lf 55528357437477) (lf 123152416636992) (lf 55528357437477) (lf 55528357437477)) (node (lf 8043708269824413548682) (lf 6789167508031340363788) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023603) (lf 954863182198259752)) (node (node (lf 103915728511147) (lf 1117009264277127252) (lf 103915728511147) (lf 103915728511147)) (node (lf 16711950551) (lf 8191264186018032074788) (lf 16711950551) (lf 16711950551)) (lf 3326217) (lf 7822230229749414133804)))) (node (node (node (node (lf 872488965) (lf 7896125292435443646508) (lf 872488965) (lf 872488965)) (node (lf 1369155862660481064) (lf 1026943868799320160) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 121510733439179) (lf 8560199074089963962416) (lf 121510733439179) (lf 121510733439179)) (lf 3211569)) (node (node (lf 12013723795) (lf 98964503085108) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 1103466581167652886) (lf 66524279119913) (lf 66524279119913)) (lf 9003074085041039229092) (lf 3506547)) (node (node (lf 121506572230797) (lf 981886981804605498) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377215173) (lf 1130525565012131902) (lf 125908377215173) (lf 125908377215173)) (lf 1630363545429098538) (lf 9150503880653881835548)) (node (node (lf 1324114368224616482) (lf 9150503904843137646664) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1827023) (lf 7010591491709087449108) (lf 1827023) (lf 1827023)) (lf 7986667575) (lf 131948912050216))) (node (node (node (lf 13221666949) (lf 1116987274044571692) (lf 13221666949) (lf 13221666949)) (node (lf 12550824099) (lf 1117019159479009382) (lf 12550824099) (lf 12550824099)) (lf 14832804045) (lf 3162443)) (node (node (lf 117110136283269) (lf 954863182198341686) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911211163) (lf 1130491477735243802) (lf 105015911211163) (lf 105015911211163)) (lf 15638257831) (lf 98965375156276)) (node (node (lf 778267) (lf 954875276826345536) (lf 778267) (lf 778267)) (node (lf 126457663258818) (lf 8560027915313891016712) (lf 126457663258818) (lf 126457663258818)) (lf 16108085478) (lf 1116978477548781596)) (node (node (lf 31339370061861) (lf 1080973870188331080) (lf 31339370061861) (lf 31339370061861)) (node (lf 14295916739) (lf 6051252716781923729434) (lf 14295916739) (lf 14295916739)) (lf 2056429) (lf 112158642372648))) (node (node (node (lf 1206988891270258692) (lf 1116991671687970868) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1499191) (lf 1130504670667014152) (lf 1499191) (lf 1499191)) (lf 123160269340878) (lf 3359063)) (node (node (lf 1319061) (lf 954863185017077814) (lf 1319061) (lf 1319061)) (node (lf 69823350956091) (lf 1130496975964553252) (lf 69823350956091) (lf 69823350956091)) (lf 62129454243881) (lf 1008892084880736284)) (node (node (lf 11208532131) (lf 1008923970718318656) (lf 11208532131) (lf 11208532131)) (node (lf 15638012101) (lf 6051225687487578062860) (lf 15638012101) (lf 15638012101)) (lf 811091) (lf 963869282075574312)) (node (node (lf 102266125508746) (lf 9150548947436481200212) (lf 102266125508746) (lf 102266125508746)) (node (lf 1540295950055694418) (lf 6789149506826970382372) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 991345) (lf 1080989262411497512))) (node (node (node (lf 1695883) (lf 981883681927544884) (lf 1695883) (lf 1695883)) (node (lf 135802505322663) (lf 1130507969470382092) (lf 135802505322663) (lf 135802505322663)) (lf 15504007331) (lf 3539301)) (node (node (lf 981870491076804746) (lf 100064014712886) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1728707) (lf 1130534359494672422) (lf 1728707) (lf 1728707)) (lf 136904835916005) (lf 819740902544556060)) (node (node (lf 88255274378863047984037892) (lf 1035953265466703936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679437) (lf 8560081960708442816524) (lf 1679437) (lf 1679437)) (lf 1859795) (lf 1026920777309929512)) (node (node (lf 103915460059277) (lf 8855446079352376918102) (lf 103915460059277) (lf 103915460059277)) (node (lf 2040023) (lf 8560081975002093977638) (lf 2040023) (lf 2040023)) (lf 3260685) (lf 6863008545114027376684))))) (node (node (node (node (node (lf 1204357) (lf 918828887084367916) (lf 1204357) (lf 1204357)) (node (lf 6936768500368374268044) (lf 1080981566769725526) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 2040021) (lf 8560118003799113007142) (lf 2040021) (lf 2040021)) (lf 3440925)) (node (node (lf 10805715081) (lf 1008905279691817012) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651826838) (lf 1103464382010146836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1603338648727339076) (lf 3359083)) (node (node (lf 18143888236565) (lf 963872580610555962) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734412161093) (lf 1130507971886301232) (lf 46734412161093) (lf 46734412161093)) (lf 136905372803301) (lf 963856087936139292)) (node (node (lf 125906229502117) (lf 126450951569472) (lf 125906229502117) (lf 125906229502117)) (node (lf 1495237412451287052) (lf 8191237151226128269324) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2007269) (lf 1116994970222805032))) (node (node (node (lf 2483134469) (lf 9150503889449974857772) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 123153758896224) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 7453367412465659838520) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3506485)) (node (node (lf 46732801122323) (lf 7527109351664846848054) (lf 46732801122323) (lf 46732801122323)) (node (lf 16711622839) (lf 1130494776001740822) (lf 16711622839) (lf 16711622839)) (lf 13208400242012188368994) (lf 3473785)) (node (node (lf 8117288054694580748428) (lf 1080966173606936634) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8412670172896167502018) (lf 1103512763743715396) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16175177901) (lf 8855401011470265925660)) (node (node (lf 15436529831) (lf 981894678385999944) (lf 15436529831) (lf 15436529831)) (node (lf 7584096329) (lf 7010483406417541988374) (lf 7584096329) (lf 7584096329)) (lf 16577781943) (lf 1008916274136809512))) (node (node (node (lf 1188989886728839172) (lf 9150404814656219037748) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1387139475112869924) (lf 131949851967594) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 53332690034775) (lf 3490125)) (node (node (lf 14429905047) (lf 1035927976698970166) (lf 14429905047) (lf 14429905047)) (node (lf 9224218816401005428890) (lf 1130525562596212762) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 135805726941351) (lf 136348770959424)) (node (node (lf 53330676293661) (lf 112157300195392) (lf 53330676293661) (lf 53330676293661)) (node (lf 7047028805) (lf 8560081958509419560968) (lf 7047028805) (lf 7047028805)) (lf 7584210993) (lf 900814488306286632)) (node (node (lf 31339370061833) (lf 8412724216084984234060) (lf 31339370061833) (lf 31339370061833)) (node (lf 14698569923) (lf 8560027925209495666714) (lf 14698569923) (lf 14698569923)) (lf 2007229) (lf 1008923970718318632))) (node (node (node (lf 112711552868493) (lf 7822338320538517733428) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638307581975) (lf 1103503963624030216) (lf 34638307581975) (lf 34638307581975)) (lf 15101321377) (lf 3391835)) (node (node (lf 1515681) (lf 981884781439172662) (lf 1515681) (lf 1515681)) (node (lf 1564854) (lf 1103492970386636836) (lf 1564854) (lf 1564854)) (lf 62129454227529) (lf 810733699129049116)) (node (node (lf 12013854883) (lf 117656200593472) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 7010483400919983849484) (lf 58829979623499) (lf 58829979623499)) (lf 2056437) (lf 98963160465448)) (node (node (lf 26941055131661) (lf 1008922873220038740) (lf 26941055131661) (lf 26941055131661)) (node (lf 2023639) (lf 6789194542823244169252) (lf 2023639) (lf 2023639)) (lf 794689) (lf 126452293746728)))) (node (node (node (node (lf 1335435) (lf 1026915279751872556) (lf 1335435) (lf 1335435)) (node (lf 8707709974640019669132) (lf 1035947769519194202) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 2040009) (lf 7010555475006696325162) (lf 2040009) (lf 2040009)) (lf 3162407)) (node (node (lf 1543675923) (lf 8855464075059188760628) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813353) (lf 1103473178103300116) (lf 31339772813353) (lf 31339772813353)) (lf 1603338648727093284) (lf 3506539)) (node (node (lf 1279039888305635348) (lf 1035930175722225722) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 97926681079912863791333380) (lf 1103489673193881656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1117024664621465828) (lf 85769021030428)) (node (node (lf 1026919682631049378) (lf 131948912394304) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1062962225558880396) (lf 6051252713483388846100) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8121147495) (lf 116553870213160))) (node (node (node (lf 10000343173) (lf 8855446056262632734764) (lf 10000343173) (lf 10000343173)) (node (lf 12282405043) (lf 8855473108646722584676) (lf 12282405043) (lf 12282405043)) (node (lf 15101305051) (lf 8560199078488010473528) (lf 15101305051) (lf 15101305051)) (lf 3359035)) (node (node (lf 12147925139) (lf 8264979114614571089974) (lf 12147925139) (lf 12147925139)) (node (lf 32439015923739) (lf 1103486372377247766) (lf 32439015923739) (lf 32439015923739)) (lf 15638257891) (lf 3416479)) (node (node (lf 8117414157133615890572) (lf 963880277192015936) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8412670172895966150788) (lf 6051198663690790535176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1080994217999302828) (lf 1008892086894460956)) (node (node (lf 57727112241189) (lf 8855464086054305038408) (lf 57727112241189) (lf 57727112241189)) (node (lf 184725470445640) (lf 6789149499130388987926) (lf 184725470445640) (lf 184725470445640)) (lf 8121032761) (lf 1117002666804314152))) (node (node (node (lf 109960827576452) (lf 963869282075672628) (lf 109960827576452) (lf 109960827576452)) (node (lf 1387139475112755220) (lf 1130485978969063432) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 69825364451415) (lf 3342673)) (node (node (lf 1237141) (lf 100064014368822) (lf 1237141) (lf 1237141)) (node (lf 12685107357) (lf 1103486373048336416) (lf 12685107357) (lf 12685107357)) (lf 1908841) (lf 1117018061242564708)) (node (node (lf 15100813457) (lf 1008922871206674496) (lf 15100813457) (lf 15100813457)) (node (lf 1477237857281671176) (lf 8191183105831576469512) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 132507124990184) (lf 1116987273641295912)) (node (node (lf 89464347826477860678582308) (lf 9150611993433217990732) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 186922681647172) (lf 8560027928508030550048) (lf 186922681647172) (lf 186922681647172)) (lf 1126034063100707004) (lf 119855223881768))) (node (node (node (lf 6346382602072256233604) (lf 8412670159695316156468) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091751) (lf 1103464381473275916) (lf 105015777091751) (lf 105015777091751)) (lf 6913040483) (lf 3318163)) (node (node (lf 50031738724379) (lf 8855446061760190873654) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 1103483074916057126) (lf 1597507) (lf 1597507)) (lf 57731139051561) (lf 6863008536317934354460)) (node (node (lf 8338730055520019054755) (lf 119855223881792) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416455883) (lf 8560027917512914272268) (lf 120410416455883) (lf 120410416455883)) (lf 2056439) (lf 837769590141796392)) (node (node (lf 1351104630041640972) (lf 1035944470984310868) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16711868629) (lf 7231952429390097743908) (lf 16711868629) (lf 16711868629)) (lf 3227913) (lf 131949851967528)))) (node (node (node (node (lf 1597603) (lf 94566456229932) (lf 1597603) (lf 1597603)) (node (lf 62125695672361) (lf 1117012562812010586) (lf 62125695672361) (lf 62125695672361)) (node (lf 1558297154224275530) (lf 7010591507102250238000) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440941)) (node (node (lf 12013707411) (lf 9150620987438333214772) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136297) (lf 1103489670777962516) (lf 66524279136297) (lf 66524279136297)) (lf 130307766132901) (lf 3359091)) (node (node (lf 88521223397517) (lf 102263037624378) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182403) (lf 1103509464403476536) (lf 125908377182403) (lf 125908377182403)) (lf 1117024664621449416) (lf 900805694495195164)) (node (node (lf 1368103) (lf 131949851967552) (lf 1368103) (lf 1368103)) (node (lf 1695947) (lf 6125057704176870785044) (lf 1695947) (lf 1695947)) (lf 8523800663) (lf 125351036977192))) (node (node (node (lf 11074117765) (lf 1116987273641803820) (lf 11074117765) (lf 11074117765)) (node (lf 12550856883) (lf 9150666049822886068324) (lf 12550856883) (lf 12550856883)) (node (lf 15101305045) (lf 8781695121958818873412) (lf 15101305045) (lf 15101305045)) (lf 3547567)) (node (node (lf 12147925125) (lf 9150422830154240180278) (lf 12147925125) (lf 12147925125)) (node (lf 103916399648939) (lf 1103509462121775126) (lf 103916399648939) (lf 103916399648939)) (lf 131407277777063) (lf 125353654517800)) (node (node (lf 778273) (lf 1080973869248479296) (lf 778273) (lf 778273)) (node (lf 15503909059) (lf 6125057697579801018376) (lf 15503909059) (lf 15503909059)) (lf 69826572574823) (lf 1026906485403975708)) (node (node (lf 31338833174537) (lf 9150620998433449492552) (lf 31338833174537) (lf 31338833174537)) (node (lf 6107619411) (lf 8560145016600784257046) (lf 6107619411) (lf 6107619411)) (lf 1121531563521933496) (lf 1026932871938015272))) (node (node (node (lf 1663115) (lf 1035926877187342388) (lf 1663115) (lf 1663115)) (node (lf 9002839869819446395028) (lf 1103472077786349576) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1008928926708973774) (lf 3473749)) (node (node (lf 1515671) (lf 9150503894947532996662) (lf 1515671) (lf 1515671)) (node (lf 851282596235411612) (lf 1130514567882424352) (lf 851282596235411612) (lf 851282596235411612)) (lf 57731273498665) (lf 85766202261532)) (node (node (lf 3422855203) (lf 1080980466318344256) (lf 3422855203) (lf 3422855203)) (node (lf 1908937) (lf 7010429357724455305228) (lf 1908937) (lf 1908937)) (lf 974947) (lf 900818886352863272)) (node (node (lf 102815948431523) (lf 112158642618444) (lf 102815948431523) (lf 102815948431523)) (node (lf 117112149942421) (lf 8560118000500578123808) (lf 117112149942421) (lf 117112149942421)) (lf 1040497) (lf 1117015860944044072))) (node (node (node (lf 7527046286980775231620) (lf 8265105214304626065460) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015642841239) (lf 1103473177566429196) (lf 105015642841239) (lf 105015642841239)) (lf 15369789635) (lf 3424613)) (node (node (lf 120409073885339) (lf 1026920779055136822) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161584323) (lf 1103492970520854566) (lf 14161584323) (lf 14161584323)) (lf 66527500509225) (lf 8412535038512355262492)) (node (node (lf 55528894308389) (lf 1080987063388209216) (lf 55528894308389) (lf 55528894308389)) (node (lf 927853687049044106) (lf 7231889365801174908940) (lf 927853687049044106) (lf 927853687049044106)) (lf 2056419) (lf 963870381587218472)) (node (node (lf 97318390292621) (lf 9150566962934502342742) (lf 97318390292621) (lf 97318390292621)) (node (lf 1843415) (lf 8560199067492894195748) (lf 1843415) (lf 1843415)) (lf 3178765) (lf 8264952087519248678956)))) (node (node (node (node (lf 1409359877) (lf 8265060173910305767468) (lf 1409359877) (lf 1409359877)) (node (lf 132503030833297) (lf 8855473106447699329120) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510733373595) (lf 8781695110963702595632) (lf 121510733373595) (lf 121510733373595)) (lf 3375413)) (node (node (lf 14161207443) (lf 9150666023434607001652) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023593) (lf 1130488178931875862) (lf 66524816023593) (lf 66524816023593)) (lf 9003056068993060733092) (lf 3252619)) (node (node (lf 103914654638221) (lf 1008908579568877626) (lf 103914654638221) (lf 103914654638221)) (node (lf 125907571875973) (lf 1130531062570352702) (lf 125907571875973) (lf 125907571875973)) (lf 1630363545428901930) (lf 918820094346887196)) (node (node (lf 127005875298467) (lf 918844283602698312) (lf 127005875298467) (lf 127005875298467)) (node (lf 1958095) (lf 8191183112428646236180) (lf 1958095) (lf 1958095)) (lf 16712130791) (lf 136347495432232))) (node (node (node (lf 13221798021) (lf 819754092523339828) (lf 13221798021) (lf 13221798021)) (node (lf 12550824083) (lf 9150666050922397696102) (lf 12550824083) (lf 12550824083)) (lf 14832803997) (lf 3195211)) (node (node (lf 7822230220957683957892) (lf 963870381587300406) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 102816351084699) (lf 1103472078994309146) (lf 102816351084699) (lf 102816351084699)) (lf 16040911075) (lf 1116991672963498036)) (node (node (lf 516119) (lf 981896874993221696) (lf 516119) (lf 516119)) (node (lf 126458200129730) (lf 6494001586253917896712) (lf 126458200129730) (lf 126458200129730)) (lf 16108085454) (lf 85770363551772)) (node (node (lf 26940786647049) (lf 1117002667207360584) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916691) (lf 6789122479731647971354) (lf 14295916691) (lf 14295916691)) (lf 2056413) (lf 1008922871206674472))) (node (node (node (lf 1207006483456303108) (lf 98964502741044) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 34638441930791) (lf 1103486371437723656) (lf 34638441930791) (lf 34638441930791)) (lf 122610177982670) (lf 3408215)) (node (node (lf 1220745) (lf 8265105215404137693238) (lf 1220745) (lf 1220745)) (node (lf 69823350956087) (lf 1130500274499485732) (lf 69823350956087) (lf 69823350956087)) (lf 66527500755017) (lf 1116978477548240924)) (node (node (lf 11476967587) (lf 1026938369496236096) (lf 11476967587) (lf 11476967587)) (node (lf 13490495625) (lf 6789095450437302304780) (lf 13490495625) (lf 13490495625)) (lf 811059) (lf 981883680853491752)) (node (node (lf 837764100167843978) (lf 9150566961834990714964) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1540295949585891350) (lf 8560036937906308562980) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 991329) (lf 1117018059967332392))) (node (node (node (lf 13825605770) (lf 9150566944242804670516) (lf 13825605770) (lf 13825605770)) (node (lf 7010591510958326464662) (lf 1103489670241091596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1035953273856082082) (lf 3359079)) (node (node (lf 981886983818403978) (lf 1080963974583681078) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1859779) (lf 1103483075184492586) (lf 1859779) (lf 1859779)) (lf 128108608659657) (lf 837755296893321244)) (node (node (lf 99517413499043) (lf 125351439925312) (lf 99517413499043) (lf 99517413499043)) (node (lf 5167996997) (lf 7010591487311040937996) (lf 5167996997) (lf 5167996997)) (lf 1859763) (lf 1035927976698888232)) (node (node (lf 103915728511141) (lf 1008923972731666518) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101239497) (lf 7010591501604692099110) (lf 15101239497) (lf 15101239497)) (lf 3326221) (lf 819749694476828716))))) (node (node (node (node (node (lf 1335429) (lf 954857684640202796) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486564) (lf 1117010363788755030) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16711950537) (lf 8781478932684030279718) (lf 16711950537) (lf 16711950537)) (lf 3490077)) (node (node (lf 11879456905) (lf 8855446060660679245876) (lf 11879456905) (lf 11879456905)) (node (lf 9076653868811560468630) (lf 1130488178797658132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1603338648727339044) (lf 3391851)) (node (node (lf 18143888236557) (lf 981886979388473402) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505183301) (lf 1130514568956166192) (lf 55530505183301) (lf 55530505183301)) (lf 132506789388489) (lf 1008892084880932892)) (node (node (lf 125905692565637) (lf 1080990361923141696) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713566560397) (lf 6051225691885624573972) (lf 112713566560397) (lf 112713566560397)) (lf 2007253) (lf 102263037575208))) (node (node (node (lf 4630618117) (lf 918828890439909420) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 9150666047623862812768) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029609626) (lf 8191237175415384080440) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522869)) (node (node (lf 46732801187861) (lf 7822257256844736544822) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622837) (lf 1130496975025029142) (lf 16711622837) (lf 16711622837)) (lf 108203214782563847118798886) (lf 3539321)) (node (node (lf 8117414157133615939732) (lf 1116994970625966138) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7822338331541218279556) (lf 1103509465611436106) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906676941) (lf 8412724189696705167388)) (node (node (lf 26940786663461) (lf 1008916276150272072) (lf 26940786663461) (lf 26940786663461)) (node (lf 184724396539976) (lf 8560009908611962896406) (lf 184724396539976) (lf 184724396539976)) (lf 16577650871) (lf 1026930672914726952))) (node (node (node (lf 1188989886728839172) (lf 900818886352961588) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1387139475112869908) (lf 136347898544234) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 69825498701915) (lf 3539277)) (node (node (lf 117659959222418) (lf 100062672191542) (lf 117659959222418) (lf 117659959222418)) (node (lf 9224227823600260169882) (lf 1103472079396962336) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040911015) (lf 9329164352)) (node (node (lf 10805813393) (lf 1117004865827602496) (lf 10805813393) (lf 10805813393)) (node (lf 4899512329) (lf 7010591485112017682440) (lf 4899512329) (lf 4899512329)) (lf 7584161841) (lf 954857684640038952)) (node (node (lf 57728186064937) (lf 8486511192379956658252) (lf 57728186064937) (lf 57728186064937)) (node (lf 14698569875) (lf 6789149501329412243482) (lf 14698569875) (lf 14698569875)) (lf 1941725) (lf 1117010363385823272))) (node (node (node (lf 95118293049477) (lf 9150503893848021368884) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104730989123407855654) (lf 1103509461182251016) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15101304993) (lf 3440987)) (node (node (lf 1515657) (lf 981884782781349942) (lf 1515657) (lf 1515657)) (node (lf 35738356228145) (lf 1103503965503078436) (lf 35738356228145) (lf 35738356228145)) (lf 62129454227497) (lf 7822230220953321111580)) (node (node (lf 15235080355) (lf 1008926169741606976) (lf 15235080355) (lf 15235080355)) (node (lf 1486237360156401730) (lf 8560009903114404757516) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 2007267) (lf 1080962874132037672)) (node (node (lf 24741897609229) (lf 8855464092651374805076) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761431) (lf 7453277329477995986980) (lf 1761431) (lf 1761431)) (lf 3383707) (lf 136347495776296)))) (node (node (node (node (lf 1597579) (lf 1035922479140831276) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488437388) (lf 1117012562409242714) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1117015867253227720) (lf 8560081977201117233194) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3457321)) (node (node (lf 1812111379) (lf 9150611980239078457396) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136309) (lf 1103475377126588436) (lf 66524279136309) (lf 66524279136309)) (lf 128108474425541) (lf 3539307)) (node (node (lf 1279038238836817932) (lf 102261695447098) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 112713432342723) (lf 1103492971728814136) (lf 112713432342723) (lf 112713432342723)) (lf 1080992019110461640) (lf 1080949679992602652)) (node (node (lf 1026915284114751620) (lf 136347495776320) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970472097464460) (lf 6789122476433113088020) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8121147479) (lf 117653516058664))) (node (node (node (lf 11074084997) (lf 1008900882987483180) (lf 11074084997) (lf 11074084997)) (node (lf 12550840499) (lf 9150621013826612281444) (lf 12550840499) (lf 12550840499)) (node (lf 14832853205) (lf 8560289150480558047288) (lf 14832853205) (lf 14832853205)) (lf 3391803)) (node (node (lf 117110136283283) (lf 8412553067204515938358) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414164371814629418) (lf 1130507970141470742) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 128108608643239) (lf 3383707)) (node (node (lf 270363) (lf 1008916274136809536) (lf 270363) (lf 270363)) (node (lf 8412670172896167501956) (lf 6051225685288554807304) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1957999) (lf 1026906484061798428)) (node (node (lf 31339370061863) (lf 9150611991234194735176) (lf 31339370061863) (lf 31339370061863)) (node (lf 1728595) (lf 8560036930209727168534) (lf 1728595) (lf 1728595)) (lf 1693419988264484920) (lf 109959619084328))) (node (node (node (lf 1155211) (lf 981883680853590068) (lf 1155211) (lf 1155211)) (node (lf 103915996881045) (lf 1130488177992351752) (lf 103915996881045) (lf 103915996881045)) (lf 123710025195735) (lf 3375445)) (node (node (lf 1319063) (lf 900819989488533558) (lf 1319063) (lf 1319063)) (node (lf 12685058221) (lf 1130507970812559392) (lf 12685058221) (lf 12685058221)) (lf 62129454243941) (lf 136348770959466)) (node (node (lf 123156108116112) (lf 1026937269984591936) (lf 123156108116112) (lf 123156108116112)) (node (lf 1646789) (lf 8560117987306438590472) (lf 1646789) (lf 1646789)) (lf 132507124990128) (lf 94566456066088)) (node (node (lf 1400875) (lf 1026932873683042380) (lf 1400875) (lf 1400875)) (node (lf 186922681647124) (lf 6789149504627947126816) (lf 186922681647124) (lf 186922681647124)) (lf 8523735135) (lf 1026943867054456872))) (node (node (node (lf 7526974222789667537028) (lf 954862084163272756) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015777091735) (lf 1103469879031496716) (lf 105015777091735) (lf 105015777091735)) (lf 7181475939) (lf 3514795)) (node (node (lf 10404369013426366930962) (lf 9150593966940080570422) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 5033730115) (lf 1130504672680280102) (lf 5033730115) (lf 5033730115)) (lf 66528037642313) (lf 819740898383806492)) (node (node (lf 1351717) (lf 1026943867054456896) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 6789149493632830849036) (lf 120410282221763) (lf 120410282221763)) (lf 2023651) (lf 100059853537320)) (node (node (lf 1351106279510409228) (lf 116556689129556) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1761493) (lf 8560118002699601379364) (lf 1761493) (lf 1761493)) (lf 3260681) (lf 136347898544168)))) (node (node (node (node (lf 873787397950750852) (lf 900814491930394668) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 62126769446957) (lf 1026943867457142880) (lf 62126769446957) (lf 62126769446957)) (node (lf 1558297154224275482) (lf 7231952435987167510576) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3457325)) (node (node (lf 14161191059) (lf 1035926878798266420) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542185) (lf 1103492969312894996) (lf 35737953542185) (lf 35737953542185)) (lf 128108474179749) (lf 3391859)) (node (node (lf 86322065875085) (lf 954865384040333370) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840344261) (lf 1103512762938409016) (lf 125907840344261) (lf 125907840344261)) (lf 61030076604459) (lf 8855337961075482624028)) (node (node (lf 56628540153895) (lf 136347898544192) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966972619) (lf 6789140490831622602772) (lf 14966972619) (lf 14966972619)) (lf 8523800631) (lf 126450682822696))) (node (node (node (lf 13221601413) (lf 94566456573996) (lf 13221601413) (lf 13221601413)) (node (lf 12282388643) (lf 1080989263351119972) (lf 12282388643) (lf 12282388643)) (lf 15101305037) (lf 3195205)) (node (node (lf 14295670933) (lf 900819985864589366) (lf 14295670933) (lf 14295670933)) (node (lf 103916399648923) (lf 1130534358420930582) (lf 103916399648923) (lf 103916399648923)) (lf 16577798375) (lf 136348770959400)) (node (node (lf 221207) (lf 1117002666804314176) (lf 221207) (lf 221207)) (node (lf 15503909071) (lf 6493992579054663139336) (lf 15503909071) (lf 15503909071)) (lf 69826438324327) (lf 8855473069064303984668)) (node (node (lf 57728185999399) (lf 1035937873914544200) (lf 57728185999399) (lf 57728185999399)) (node (lf 14430150867) (lf 8560172038198548529174) (lf 14430150867) (lf 14430150867)) (lf 2056411) (lf 1080976068271767592))) (node (node (node (lf 1155085) (lf 98963160563764) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 1130496974085505032) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123160269373654) (lf 3490133)) (node (node (lf 10805747849) (lf 918834387998048310) (lf 10805747849) (lf 10805747849)) (node (lf 1564735) (lf 1103509462792863776) (lf 1564735) (lf 1564735)) (lf 66528037642343) (lf 900805692213231644)) (node (node (lf 6644080675) (lf 1117009263874179136) (lf 6644080675) (lf 6644080675)) (node (lf 1646729) (lf 7231799293808627335180) (lf 1646729) (lf 1646729)) (lf 974931) (lf 918833285130780712)) (node (node (lf 837764100167843978) (lf 1080976069211586636) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 9003002017000365523092) (lf 8781695102167609573408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1040481) (lf 123153758814248))) (node (node (node (lf 1187979) (lf 963869283418030132) (lf 1187979) (lf 1187979)) (node (lf 100617327796375) (lf 1130496974353940492) (lf 100617327796375) (lf 100617327796375)) (lf 15369789603) (lf 3457381)) (node (node (lf 120409073868947) (lf 1035927978309894198) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 1130514568285077542) (lf 15235326147) (lf 15235326147)) (lf 108807751488355205487591464) (lf 8855256896282189807644)) (node (node (lf 55528894341157) (lf 1117015860944044096) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982156300426) (lf 8560054939110678544396) (lf 981897982156300426) (lf 981897982156300426)) (lf 2056403) (lf 981884780365135912)) (node (node (lf 95119232770189) (lf 981902374967394390) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711868617) (lf 6789167522324991524902) (lf 16711868617) (lf 16711868617)) (lf 3195149) (lf 9150395803058917769260)))) (node (node (node (node (lf 2483101701) (lf 8412634126500250615852) (lf 2483101701) (lf 2483101701)) (node (lf 11879678096) (lf 1035951068054077536) (lf 11879678096) (lf 11879678096)) (node (lf 122610245066955) (lf 7231979461982978293816) (lf 122610245066955) (lf 122610245066955)) (lf 3391797)) (node (node (lf 12013756563) (lf 1080962875072053300) (lf 12013756563) (lf 12013756563)) (node (lf 11511056563710617616424) (lf 1103469879702585366) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 9003074083391570215076) (lf 3375481)) (node (node (lf 121506840682637) (lf 1026922978078392378) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377247941) (lf 1130534361105285182) (lf 125908377247941) (lf 125908377247941)) (lf 1630361895557480490) (lf 8855392004271011168284)) (node (node (lf 12215181474) (lf 9150539933640156676168) (lf 12215181474) (lf 12215181474)) (node (lf 16040845519) (lf 8781478922788425629716) (lf 16040845519) (lf 16040845519)) (lf 16712130775) (lf 8456241192))) (node (node (node (lf 1122313) (lf 8264961099116549947444) (lf 1122313) (lf 1122313)) (node (lf 6863008549520194945170) (lf 1080990362862747750) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14832738461) (lf 3375437)) (node (node (lf 1237015) (lf 981884780365217846) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 1103483074110750746) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 131407143526567) (lf 1116994971498381370)) (node (node (lf 778263) (lf 1008918473160097856) (lf 778263) (lf 778263)) (node (lf 126458200178888) (lf 6789149491433807593480) (lf 126458200178888) (lf 126458200178888)) (lf 16040902862) (lf 9150666010240467468316)) (node (node (lf 31338833158153) (lf 9150539935839179931724) (lf 31338833158153) (lf 31338833158153)) (node (lf 14698602707) (lf 7010483408616565243930) (lf 14698602707) (lf 14698602707)) (lf 2056381) (lf 1026937269984591912))) (node (node (node (lf 1207006484530044932) (lf 7822320306140008218676) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 34638441930775) (lf 1130507969201946632) (lf 34638441930775) (lf 34638441930775)) (lf 1843297) (lf 3473751)) (node (node (lf 1515669) (lf 963870382929657910) (lf 1515669) (lf 1515669)) (node (lf 69823216705591) (lf 1103483074781839396) (lf 69823216705591) (lf 69823216705591)) (lf 66527500754985) (lf 85770363011100)) (node (node (lf 12013838499) (lf 1035945568885194816) (lf 12013838499) (lf 12013838499)) (node (lf 128106595131529) (lf 7010456379322219577356) (lf 128106595131529) (lf 128106595131529)) (lf 679987) (lf 1008905279020367912)) (node (node (lf 102266058326154) (lf 981901275455766612) (lf 102266058326154) (lf 102266058326154)) (node (lf 1761491) (lf 6789167521225479897124) (lf 1761491) (lf 1761491)) (lf 991297) (lf 125352782102568))) (node (node (node (lf 9731940489) (lf 981883683269722164) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 1103492968776024076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1876069) (lf 3457383)) (node (node (lf 8043618171440365453450) (lf 1116992771602710582) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161633475) (lf 1130507971483648042) (lf 14161633475) (lf 14161633475)) (lf 136905372803303) (lf 837755301054070812)) (node (node (lf 125905692565667) (lf 1080989262411497536) (lf 125905692565667) (lf 125905692565667)) (node (lf 5167996941) (lf 7231952416195958210572) (lf 5167996941) (lf 5167996941)) (lf 1728691) (lf 1116992771199516712)) (node (node (lf 97318390243469) (lf 1026938371241181270) (lf 97318390243469) (lf 97318390243469)) (node (lf 1843413) (lf 7231952430489609371686) (lf 1843413) (lf 1843413)) (lf 3195157) (lf 819749698637578284))))))
set_option maxRecDepth 524288 in
private def p20652 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32d600d805e989b04ec2dc813905c62c6a491c08100f91ab62f6864a8d2f1ab434b85608edb0b6c3b6491b8b6e16e449182d905ba246a483c5b70b7222fc4b682df120d2b860d5801f00812b761a7833895b72c6412f8b109577319458c4a77898e14fa4bec4610759248e2db85b911ce0b6c45548fb80a632d244dc083043d20de0ad8cc08fd3016c361c0430d3b17b42fc462d8112327c008819300a215e42b68c9b050e068403e82230c1f14e40e6c5bb0a99044e08985d3039903f602885bf0b7a16dc2dc821f010603f416bcc9f012604b20e6c62d03260ac42bc856d0d86044c53b82b0822718b402882b10b7e15942db85790b7225f407e8113039a226c12982a319bd0736316897d193e004465f85b9124623ec0c980510fd20ac42bc856d04821a7441b86c3045216fc2bc856d0b760a2456d824505ae188c1438693032a32d4307820b042202240e6807d0342088c26685390a991a7664f8005002232fc0f081db03161a746408adc91f718b402887e90b7e15942db85790b7205bc47d897d01fa327c65f81130022095c55d889b02e220da47dc5d30fd205bc31680510b7e15942db85790b7223ec07e8c9f197e044c0088257150e05c455d8811906e17644084abb8b7e16ec2dc81df04192a1e44d85d910ad23ee4be82b10c5a00fc47d8a77854a17644c7497d856218b401f88fb054a337a47dc193199e03a2317c6ad0c5d17f632686330bf918b62dc82e30c5a2a1c15885790ada037c066828091bf020c0ff821e8c5b18b4072862d05622aec0998a7704de2b0a43bc5d5132118b605182b10fd216fc2de8ac10c5a0a5c14d8877024e263c3868405014e254a43dc04f010607fc66548778af215b406786c399360a02316c0a30af216fc2b282530c5a22642e9889a8c5b16dc43d889b07f6102c43b8457089a2b1207fc005005604b407f42b1856233a467742b18b720ac462685d9121d0ac615888c7056216e4115862d11f605bc17086c30512237c66a885691bf1b0c1538ce08d872b0c36185bf0aca16dc2bc85b91616237c4be825291f70ac42df85650af223ec12b85b70b720b843618ac312fb02b405880fe91f718b415887e90aca15d42dd85b911be0b8442b8b0b15c20aa40ba897d093614142ea898c91bf1fa414a828d1132102c2eb88848ccb1ab4332462d93220ac63f485650aea16ec2dc82e111be2c2c675822b056218b4357861d0bbe23ec15385d9113609140b781751466126c2828a4491f7176452348e58bca289246fc5b905c216dc14e829111f223ec47283fb0816237c22b844d16351fa667987e8955f2b0c0c98aae99e717643cc46518d5a1942678c229048d33b611482b099d316e46768ce9189933be2dc890f19db33b416c82df132133b647d82db118d33ae2ec88fa948b178c5224ce985ba22ca673c5bb0a9d33962ed8a4499c708a412241db80a216e40ed4ce18ba6263a66fc99119bb177c5234cd980a216dc2dc8cd899b701442db85b90036007453d8a9319b3024c08b80fe99af00bc1b04cc980fe3322667c093193d329e56a813115612b6e1148cd494ef333c54e812f15411846354861094e7329c41d469d8d3a29cc53b469d83d2079456d45ed8d3a17b265ec1b1197933561228c8b0561334e357862c99a3263c2e98990999f04c409b8aba94e7078c5394ccd8d5617da665c03500d90fae1cd83ea843707a410d4cc9809e00ac0364cc7872e11721f5c5b707d5331600881de87d70fac22e419380a2064a30dc5f70d56186a300c69d0c01330e1ab804c998309b40cf46038d22180a65ac5b902c6077a1b0c3610099183665a860c997f045465c4cbd803a010265dc6a90c1932e62dc85b7196f014407e4cb58d5217a22ffc6ab0bfd32c6150818c98b3015462c4179848600a40bc46878d5a1a1a0c9c5b90b6e32c20c6c18d000e064a659c159033132c604c8100995f1d342e9874e995b056c0cf4cab82b60682654c44308d1329e2ef8814994b00c40264ca38012328600a818a993f16e42db8c9d80a2040264dc5b905c5322e645862c993305940b38580992f0314141461f8d5a187a649c589192532562cc83da992708b41294c9182c2005a647c2cd0162323a314c6af0c51323e2c1822f054e094a646c50b0a99322e357861c9913161c11780b704a5321e1d983ce8d331a642b046058c0a194e35186528cc717242a745e78bce198c20a4c858c9e320e35786629903022410f4c7f882e158433386a30d3131f61ed8c7b8c9e196e357865a98f316e416082c304760762310c6a30c4131de1da841698eb10fc031814b0251099e2cb82dd04cd31ce1d883cc98e30014009832698df057c0ae8c6298db318c635c05302ba0762633c39b18cd31a617c8c4698cf0f8422a4c6580aa0e5417c8378858b16e416582c498c716e41624c61867612b625684b70b01317e164822f04a1317603d801682c3057c0b0858098b70e5419c4c59872e0de262bc54d18ab0e7c03e4097812e0f22629c437071d314621b8392989f20541658914989b16e44914c4b810e01321afc35f00993126056817d002d311e02a839506e531160c48181002d310e29585770ad2310621f82d30b9930fe21f85cc83af058c0eb4c3d8d4219ce3568672987710dc2e64c3986ca10621dec0a101f50eee1dd83bd002d30de22283b50829) (ReplayFast.packedGroup 6 0x293e00d83470706010c34e805c92370b8c17282cd12352936172891b846a318a483c2d30a4a0832048c091018d02a601e8326805300a412180a891f70bdc19548ab84520aba3bbc01503211dc617883268d5f05840c746ab8b061732354cc6f03151a8e21d85cc8d3717b4022469985e20cea104c6830c39081610485c904091a56178869386a20caa348c0350102080c08ec11d00d90a16330856080b7016c14285f88d170bc4195411f823a047c2e642f785ee0bd42c042858bda010213ec27d0ae60a1233ac0b5189119be35186988c771a8c33a46358d5218ea313c6350c4d186631a86188c1318d4304466b8cde19aa330c66f0cc1195e33786568c8b19bc32246078cde181a342c6930d1519fe349867e8c871a4c32146398d2618e233bc6930ced1a0e35786948cfb1abc342464d8d5e19f2319c6330c9919b633686828c571a4431546378d5618da305c6ab0c15158634d85608d2b1a542b0462d8592322230bc46518cd0dce02a837280eb013c03a4071809e01c224dc585093509562c4825484af162412b437580aa0dd20efc05303bd076602981d883af014c0eb41dd80a60772160c5b9058110962db8424884f16dc21344298b6e10a2211c5b7084501be027806e80db013c0364073809e01ca24cc585093112862c284a0893b161424e449f8b0a127a1ebc58707ad094e2c4825284b3162412c42518b1209422dac5830b690b1e2dc82c6858716e416142bf8b720afa1dec051077903ee02880fa81f3014407c442b8b6e10aa2fbc36301fd15b609c891a8acb162462f43eb85f2316a1b0c02f1895044e0898a6285d3044c52d42e78226293a158c11314bd064e31181258d26185a091c1250b96048a080c2e301f903fe64d80fd822616fc2b285790ada16ec2dc83eb01d6064c07e836105020ac407f8a6316322c1c5888ab115b60b9c451810111f62c0c0e888ab0416081c66c802b00fe056c12981a3009a1dbc0c881c709fa2ca2080c5790ada0fac0c98361050203f407f8ab1160e2c6458882e705d22bda07fc3eb01d615e42b6819306c20a04158862d01fe23ec2fb8afe81ff18b457883610c5a2c2c07e8b05035e0fac0758aaf04c216dc07f8cbf0af215b40c98281056204043bb83650ee122ae2dc87fd0ff60b6c3ff462d87d6064c1b085790ada0a0431683eb01d615e42b6819306c20a0415880ff197e16f42dd88ab071e241a07fc3eb01fe2a9a174c261035e1dba07fc3eb06c20ba407f80eb0af215b40c9828105622a84316cc9f0022067a080c5bd0b760e3a07fc3eb01fe01442df85bd0b6e16ec2dc8cb90202024c096807f15390ba608982e914bd0d86089836107d6039c174c193022604f452640fd85d20fac02885b70b7203f40808011033e068425d862c81fb0ba447d83eb032603ac2bc856d01fa2c6457f8a5305020ac42fbc51714ee2c7a07ec2e911f60fac0c980eb0b7e15e42b685bb158a0a0407e82b1195a067c10685f7000e020c66145f785d223ec0898a6314ae29dc28b8a6885d30fac02885b70b72040400882e90b72077a174c3eb05d2022465f80eb032615e42b682870562044c2de85bb0bee2abc52f8b1915e229ec57f851701c22c7c585826104460e3c2a4837f163a06dc3b845f7811232fc07582b103262a4c2de85bb071e17dc09e8ab0952701444594907954a241a455c8ab15250ba61f582e9154f2b3c0758131155d294e089836181ce297a174c3eb14a60ba404380510b722a9c0ef82230b760d842a64aa787d6064c2bc856d050e0ba40758aa7056103fe01680fe954f064c56a40ff80a216fc2de85b70b7203fa2fbc907154e0d9455585f695ab329c09e8aa695570994575851715f50ba61f580510b720ba40ef8011193d0ba652980870b7e16ec174821f041a00ac6614aa586ca17da455c25f04ca2bba2fbc8ab11710ba61f581930af215b41438a53010e03ac15885bd0b762b1411188df0a920e3c5508af715aa2c4459485f705d206dc3b74aa1920e0d9409e8aa515422aac174825d11712b160738a53822604cc5294967941217644b34ac382b6063a55dc087044529de1ce8a76956f00bc02648d79222265416f88c8915722ac16d88d69567175c38948b3873a01f2068c0d1050d22ae2db85b9116622ac1b288a486c3021c003836087d7332c1f58ac28ddb1bb416e86fc953b0e241a9804c95272a9412e8aaa8bef2bdc12e8b108227326c2db8ac5157631345628aaf1566044c2fb8af111f62bfc28b8b1f027e2c6c1cf8cd48bef31345628aaf158616dc2dc80510202024c5498cb902062acc66d8b05197a17ac35585f702622b3c65f8a7b06fe01721f5c13d12360fac54e4aa7954e2ada559cc4d022616dc6628ac5163e2acc28b8aba95672b145594aa78a2e2a9a662cc4d0b7e16f42db85b9158a2b0c0288cb90202024c1ce807d010602240964ab3989a16dc2dc8ac315fe01445594ac5989a333c48d4ab3998a040248dc13d02822acc0c98ac4920f246c4834ce98976153231ec6ab0c79332e67485b719e6332a67ac05300f90dde02a837699e70e6c6744cef843a01f2674c13902762c6a66ac5bb19a931362db8c4d19d2332a675c5b706f301541bc4ce987363132670c347074d337e03c821e99ab14f429f84b50aa5333e2db839b19970f8422e4cc180f2088a58fcc9b163d)) (q (ReplayFast.packedGroup 6 0x11845444b2b950211845374ad795ae11845954df9953205045484df786da019402a807c93c7278c2e989e49beb174c3964df18a7a37c26f9c3cf0512157c1234df18bae17842f2854f132937be259853e9bdb216c6d6c5d310b9349601f8d24954f17045534025804a36b26c5c1b51b15359e2c38d66936713444d94de78a46154a3f4c01b0fd136c62198de6999f0b446674023804636c2688c4331a2137761178ddc9bd712bc6df4d4d859e3532679c0b119e535ce0158d7280e714942918de11bd601e403980711bca00246234deb8a4a148c6f0837706ea379400480749bc337846f4807095ff0ddc1ba801505fe2bfc0ee4de9800e07626f3c0f5084d37962e485c71bc703d4212857f18c5378603c81d9002a0dd26efc39b07c22aba6eec2c9057d2d7e26a8b5e9bb700440028190823b020408e4dd982b6068a6ebc57f0505375601c80bc986330b461885171821374e1858d0e9ba316642c78595148113be27284ee9b9f169c2d2833c89e713bc4d784f10f4d13be27984ef0fb91e8618583090f41373626784e509c626d202dc01b00b5372e2c082f71b9311ec00b436785de0df41b34dc7896636026e2c16303b1316e1678c5a9b870a9c2da4dc1843e149411145f788720b4c2fb4dbf8ade159c2ba857b1b7b32640d04dbb806e01b26dcc43b07ad36de1d983cc9b6b062c24f4db388620e3a142c3b1050936c6085805c9b5f15ec1eb4dad83d2017a6d5c473093136a6072812c9b4f1964313824c9b4b09346d1cd3b091906660d581988bef14942e641138bee044a6d0c473093530fe2c48c3e9b3f05d46714d93859a364a6cec37b065918de2908498861b0084021830d0c6e17aa6cdc3b11929366629485cc9b2f195c6394d958b4216d266dc2d319b5364e21980f5024d364616485cc987f0b4461f4d8f83e2087a6c6c4330b99362e0d881ab17c9316e294818518b60942142c599050a3252553c5c5154d3626003819e9b0f077c0ec8d85846a066e16582c082a305440cd4d83874e1a6e34d864a9b030e7419d4d7f80f214fa1b9c38705e60dca6bec0891af711940a74d799932067a6bbc2cd187d35d603b82f30076005a6b9c07f009935c61cc830106e935be34286689adb19f430e4d6b86c61462240c61d0c4e1a0c35384810b5d35a60d0800d00f931fe11580ed18fd359e1db8d658b4e16026b1c30907a6195432c86770c4e122c2ae82489ac30c24696c46f0909155e2ab85591a59357e21c846899e70a846794d5d860e13a42424d4b88e6352a322c6450cf1319e24d8499007a319a6adc533196f11bc65b85189ab308cc05782569aaf19f428c4d5586220c7400b4d5382e6084c0f74d5188de121c62fcc5f0cf5353e2ce85030b69353602780530a5206141064d4b89fa12626a4c1730919351e2ce85b496d705cc5b54d3f886e34fa6a2c30b1a8715846a0c65707992e2629085cc96a710fc1c74107971e2e240838b529a5334a43124d3f8a4634da69ec4871a7719dc3114d39844e091a5a8cb8d020e2d4269bc055009e0e3a69ac1731a6711bc24346cb8bba174c3654d3188de074428d4c7b98f60f3a697c3650a3d34b61e782471a57189c32c4cd9895616025c8c6c50bb21b42553caa704192d9633b848496bf05cc66c4b5596be2d545c8810916c92d7e5af8bbe9a53195c1e74b8b80aa01441df84288d3b006c021869d19691b1e2ef85d30d8d1b2636285e50d912d7e5c5810b16bd2d56082810716a91efe0b181a08f6300dc03847a38f7e1ec418387a29a4f05a40b585809a4b07245a28c049a4702d412c4d21857603e268fc08900f934761ce833e97f705740ee4b459a3a2d140da8bfa9a3b071c0d781c5168126ce27484e31365346e2ed85d3137534666898d179a2e17542ec89929a2f29242f189969a2b27cc2ec89569a27176c2e985df132934461df8afe9a1f11bc2454d0d99ea01f40288c629a171ab41d44d09813e3272683c03d002d341623c8d038b4a1602680c065041533fe03c81a1000e013267ec3e719f702640634cf987c233de1cd833e997b0e5465e4cf3845a0b441294cdb887e01ac096488d911a336c3b484e7111d336e27884e30ec1223644e876709d6223266cc46d090d33561d883ce999f02c41294ccb886a1732662c5a10a0a16d265fc3bf084932f617c833a996f1214653c63b0d1132262db85cc865f14842a94325864a00241974c6f806e0e1c633c2f3064d317e313824498b715f424f4c4d8cd2190c1c24c49845e318a594c18504ad2c7e2838498963b169c1404b1b8ca60f3258cc57b0936126401e82f5064d2c461168254961719f43094b07863e127a582c5a7018a0a02581c43315ff03d42124afb88ee005a57bc47708ea005a578c3b908452bae16585cc8297052c03e4add8c0e043e053810e95b708a41594ad588de147a20cc3b30831248e0278922959f00140c54ac58b92172c1c44ab1886210a2557c2f115b92aae1bb837905e63142553c5890b0a06421a4c02103920d240224aa5887204b2550c09901f12a7604f822f01f10d7e043803106bd2a4e1df842d089e108a53dc3e3018d009e013838300bd29de07c8cb70142108a25ec4bd09861602534c43d0b99298e17e82fb0b01297e21b838894b70bdc1934a578cce10520ccc15115c218340cc4a53845a09420c9c19303d5) (q (ReplayFast.packedGroup 6 0x3646da4e03884a37ce2b485cc9b6b0a0c17249ef8ba627ba526c627049528a61cc807c910b087c442441d80220762180c30105e636d2086c49f0936141c193405b859616e4086805b0d56107452682c280b71cfc02d8cd1145237ca6fac5dd1be937ce68b8c8b1c0616146f980a71c270bac4f8c5df13e137ce7098e111c2a17644c0830b1be605d43ce4e1594720c2c6f981750fdd384e2ef85d31292260c1858d711be7374c542c6790cf6189c32b8a85049535c60ba879e950b157c1e8447d8a5e13342a6441b8b1e2592086c10d0e7e160c701851e821b016c51482cb0b7204342c186ab1c06106c20e8d710db2073c1b18ad712aa2b5434486531c1a11f439685d90e0d11f61b181cf12aa2b5434486530c42029c23e84ff0b3a37cc2da447d814e0d8c0e7895515aa1a2431081d508fa2a1470788c11a720a343c94e0f8bb228844784a85846a2a1223ec30108f938362f285d70e262524053830b07a5043608685851c06345a511c28d0f391a3e51182bb8bba0aea086ccd1039e016c51483631a2e10b47018569084a03ac6458e0f1c220434175c7410bb21c42086c0a7021a260456a830b1c19043605385d914722b5418586890d1e1884329860907a204342af82eb048d38464a385d913b1383e2e985df1916252438989830616029c56a8e0d8d12194c1e94d718a0a154c0f8849b1ae21532705c29905361e62704c29b0f15381e23984f90935381614e87569c0710b45754e01878e03dc2124dff861631ca6fec5b9046a3412680c2f9072a0dd2514c43301ea28a202dc05b00aa0db46804dfb81f6293261bc96d186e2592680c2cb1a0137e607282829a0333bc680807c95d716e45754df789ea13743ec4df1889a10526e6c63b1a1d36b6344863b1a59016e02d8c649b57369c2ec85d312d5369e4b685df142935d628f840b0e7f33742ec873e99bb25642ef89f2910f227c44385d51115227e2eb85e1113d289e66e85e30bbe17945134cdd99ba17742ed897499bb264c2f0897699a333442ec8cdc9a2f345c6adc5dd0bbe174c4bc4d179a2e17642f28a2a9a2f265c2eb89769447263c2f28a229917322c672c5df1b59322e45085d910b5310e3428ad4973f00240c84b9d8cae19e25cdc6a10c3e1944123855f079d2cae27d8daa950b160c2dc8581033616841724a378c4209321e1c3c30b0110661d98419140b32141e649f18ba61c4a4f2c29705321f9a4c6c4b10a7d22161cc854e80b716dc218805b05a622142e6888d8b063462442c05506da221403582d3111a077a4aac9550bb2179450d49559306254e2eb896e924b17642ef89268e3337b438c85d91115239656d8c8b19c522360ae8cef041d221621880f51886109229ec53d12b217544aa453d8bb2178c4f8451f83f617642f289e483f725342eb895883e727bc2ec895280b7016c5428717086210942bd85710ad20ebc65f836d06de16dc1b188e503f607cc29e851f03be057424f83170671147e0e781e10b9a22142f185df0bb2249468b8a05146e08a44c6846f147e147c2cc888c910b22142ea891112c225fc114859508de265633786890a3d22164ca8983189e25942ed846f0452345c28f898d0d12262c2cc866e814b22142f185e50149221644285d70baa25d2442c9950bc225e22fcc9650bae256a0fdc88503e710c41b6836f0b6e17340f981fb0bf12b5e38c888b0bb22142522c30918e5239602d8a8508622394212498d8996140c19c48e588620db41b785b70ad217340fd81f30bf221de43b85d9148921de43b898c8db31b6438ac5d911c91b6636c89728bf318041c985f90e2a0caa542c431145310942b485b715d528861458d388db3175c4c8405b8db2016a397cb9b173e17445ce46d98e5e1b624f1c9e30baa174c52149e399ca291a397c36d06de01540ea80f7059610c4397488d8cde1a22442c8850baa178c42e4885913e176442c472f80fa005c03284690726022401e820e80b7016c36c4605923a176448442bb8bbe25ca052ca290bb225d202dc05b086216dc16585cd0b06278c2c2858303aa0aec07b82cb00b637dc075843106da0dbc0e7805506c60e4c181807d002e35d401e8319041e087429e8515110a2234397819f0672031430287270db605d40524605814e18140988a848e5f16142b385630b06132c6fc80a70e4e1cb4395872f1ab5223651185db1441221644088851116221c4468d5a814b11bc28f86890c76343c05284868c0b029c1e98605021903066d383d280b7016c38a80c0953317944d9c9590e7f174c4ab47218ba6260a38cc5e50bae217238bc16303bd1c5600381de8db3077c00880f8818310c41b685b7018216142e681f31be218062a7855309f214fa060cdf708620e4c1b780c08bf3379c2a785010a7d03061a7832a80b737dc218836d06de16dc02a8363059603dc0ea85cd00fa016c00b40a586121b5c38b84f10e31016e00c85850b06073c1bd81e107260c0c01d803d00620c641078089043a14f428a8ad7111a2cac02f85f90bda180454c805b014a1b6439084f10e3d02960858a51158e070c1a5804680b7160c2c2851515ae159c2b180a7014a1c5439f846f0e5e147c2658689033e0ce431d825b07b2031424580c102ea016c525473f8b0a160c27987308e5f26cc6e6873e8e2b16142c1872f0e2a13a439d4a999532) (ReplayFast.packedGroup 6 0x16e46bb4645947217644c04641807a0caa31fc16f00ae073c10645cf910a0dda1c2c23501f6318a0f9c2990f29016e02d8c64821f0e642a6407381f637ec161405b821e07cc02d85250a461b84087870300e6016c0878363070a11bc2e781770c7e016432283070a3e1cfc20389a10bb224aa31fc5231382176449d45cf8a4a20a42ec8806870b14844f585d9129d01ce02d85250a461b84087852100e60d8c3f9886510de1b9c439886d00b211bc2e988710bae21ac203832510be0c1c1c28b850c7e173c6ab4463839e2b52087c05b0a4614941b186e108c61c7429185c7150e19040878e1f13aa17644a2410f8a4614842e389cb146601642e985d7021e28c450b8305080e26aa320c5251021118e02d85250a461b8432086e50dc6118c0bb830b1ba61c5433c86570e1217642e985d70e22102c38347098c12148c2058e0d0e5918264f8874088c7016c29285230dc2148423187350bb21c22231c6e30c821b9402d85210b8e0d8c02c810f060a118c2ec85d3104d118e02d85c70c821b94371836300b2043c18280a70a4226c43a78a39080e0fdc50d89ff19aa196430484628e9f016c29085df13051b8e02d85250a461b8437186410dca016c29185210e9e205c0bb8715061217642eb88690ba63842434c5231252101c49f48178bb225023a7c5230a42273c0bb86eb13b21c54184899d080e27242f289488e2b029c5428d0e8dd7177c4a446e580b61b942eb85d30bb214946b188128dcb016c29288150a4a17942ef882f081620ea329c1750e9d190638a805b0a4a148c370807306c6205c434830b0dd61b9442e8059070a322c2e98ad70c82101c3298e2e8dd70c2c29185210a4a17646458ad70dd6101c02c818d0ed60c945b548698a4621a240bc52115fd1c5602d85251b691b862e380d91bc918061d88d28894b11c429b84a48ac3128424d832115f5016e02d8d74879f089c12241119a76093202dcd0108620db402d8111079e1b844f8860708d2158430082ea8dc30b34218836d01ea378c20e8cf48d1315f463643cf9a0210c4088836d00aa0f3c234856100f91806282821f0aa515860448600890f169414143cf80aa16e468084311c0204442c2836f06c62b5c68b86d90b9a029c28286e10ac2175c1e783bf0b3e32fc2da82b70512160423b8473002e25c41908de109421a240b78a36879f175c68b85050bf2121c1d8859511820f3c113864f0cb21a0c31387148ac31b8468b8ad7014e0fec68b85050bf2121c1d88cd5119a196432b82270b36189c2b08715849611ac0b7849a8dc3345c56b83fb0bb2179405389fd090e0ec46948e0e8c4334a469c4487854a3312088cd010862016c08885ad0c421c244f886e1090e1b92310cd01086204442d686070bbe176420587408c0f181c55987068c0f17642f2872c890f05dc386836308de121c338867d0a3214bc2a687110e2613fc6f0870a8b5b16e416680f51c05121e2378d0f090e0c0c26683930a9a154c02b852f0422146458581ee883b018c0a381288223044470a841d131e102c36c441d8e2a102c668411180b6340471380a708620d8c2d68621083a044471a8177102e11a40a1860707a60f3c18183af0abe0e4c212824b00ae2b7240bc0a706c6205c71b824b044e23342eb88c0902f029c2188e30822317642f2881702ee287c234814302220a2c20588fe943f17942ec846f014e345c70786230cee1a146878519061214bc64689a6902f029c3ff883b105e28842038625102e195c18483d2883b11bc0538363143e38d40bb8e310b4238e431186770d0a10742434e3788de188c34285190a5e19dc68783091c6e175c6f089711c4a24ba71cc24d04960a242af85b5099a0f3c5ce84869c6f188c31286770cae343c66a83090bf20fdc49c4e319a2e11a40a1860707a60f3c18483b1126e0fc44b146078caa196433b86091c62343a088c0a7049a030431283030c0e0e4c02b81109c6b16e415588130d56313c2eb8d638816202a50fc3630bb2179471a81771ac6102c0bb846f0fae0a5c12686230cee1a146878b5f0a320c2450f852f1c4a269a6b1c5d91a2e358c14b87ee9ac7358c20489bc9c6b20ec41784070e9e205c14b81751ac5188631089830bae2604205896e8c4317644aa840b147116b605385df0ba6260c23785d30bbe16ac218836d102a05dc71a86210c7609342d684869c6b11bc02a83630d1214642978d1708d2347c2a74e3389fe16d2718c1110606015c1c94e2f908e216c1848c7307f62132716c4ff1c570a942da4e2989d23582713cc8b08162b5a712c5010a99388e113828b04893886113828b02ee0912322c3850c8a122a70fc30b00b2043a391c52f0a311c0e39185d90e053876297854e9c3700d403a4e198b561cfa70bc087043d1c7639e85d90e191b8e38e85d90e011b8637185d90dc1317e1478c5f1ba5378e21982cd1bc538562d58cd09bd314142a6482792aa2604203893088c7118c088464782ea1d22087c0a7070a190432386530c120f4408783af01d61092402c8270bb2201256ec0eb15ba1892180c301110a0dd2180c01500120c02442c0791109378623885370a3136d63fc85d90fe121a643485d910912bfe42985d9112111f602c8384883b11f428c40d9883a37a46f08dc500aa2bfc16680f502520dc462e8425025631e40b485710192)))) (q (q (ReplayFast.packedGroup 6 0x107420b8987019225a416685ad1b5610642ec8946930f018c20b873e92d3113c68849618bfa0eaa20ec063082e334420e88779026176441d441d883a1cfc68c85230b7230fc6d58c8b02ee19bc1fb830910db26f438ec5d9126d0fde1fb8db68cdf0fc406446678696295220bc3f30191018e03183c9082d16b650a841913b1105e166873f082e36ac66884191c21105e16680f501b31aa416680c9087203d443780071ac6318c6e2801501b211441ba80cd01be10a42b882828793102c0644063879233441668aff019210e42dc85ad1a32148c3348c3f0a7a1c7402b80631b56268464585d91026258c0bb844d10da03ac08a841708d2199c62b863b0cdd21b60bb8aff18da318c57381cf18ae1334581453d8a4614f406445978b2a165c47045ad8b7220ec50389f3076234642918c3f114205dc2d689bd061221b238ec52318a621a41cb8aaa8b5b1024064453d88720b3407a85ad18c631d42288cf4879316e416680c9087238d443b89690b720b3406484391c6a14f41d983c90b3a101c5f9871d0bb224d450b89868e3b26ec50b8a3e879314f41d98411019216e416684391c6a160c1e480eb080e2fcc38e85d912c224d42268309140a105a38ec9bb06121c7427687ec97e7178c2ea89390612139438e453d8b720b3406484391c6a14f25f3c07908b925a62dc82cd019210e471a8a5712d217642f18a1292d325b42ea896894af0b3457f80c901ea31d403e836d08a236c24cdc3091335285e18484d30e39276e6cb862493430ecc1da89da88f311e46e4428f8b220a3a229c9a1002d0ca601e8329002a063a20ec2cd01ea0efc688843310de10a4229801506ea107468649d592d60a5c3e5482f9b821542414c4eb0f3d03260648d168db3148c1c9466f899a34ca241c30b1ba62e746db44819b5a38c2147c227051e1a0c6a184810d3e091424185ae8cd3148c37046538b3a38ca296ca171a1d0fb60bb865284132e746e940c98cd225541fd8c8f14ae0fb42c18669059a16e4104843d0b9a14b406486d91c3e259c22b8ad706ca21a4200818d13aa176441788290fae19bc4d349d592b625e4381844d17e519be10984ed17ce152c5fa4209991e295c1f682cd01921b6428f8e1f12ce0ecc1b28209046a1062104c46f15ae259c10485d912b62304226866e841308244bc486d879a0fde5ce8d0e87db160c33482cd0b72175c2f283f7087a1734436852d019225b44a486d906ca323c1f685d70bca205442e817712da17e422b844510d206345f9486d87ee10f416685b913a90fde2f285d714ae147c7118c8f12da252442e86d9102a0e84185836508de05dc49c848b07ee21b433845e78bce19c2711c0c914af0b342dc843f13ab38d405240c987f60322337c66f14ad222e1b289d484132824417846f11e227f44458177044e0ed42cd82091c4519be113859b0cdd194e32987f89c5b16747164e378b420a8c7194e358a461aaa718c46f0a352c0e0bb81ed1c1a34ca064c43301ea0b3458185710afe21bc63180071b8a358c06c845b0d5201e415280710506032409440d9886603d406c8426960710cc07a8b0317132e242144e2f83da383630c867a9adf388c69d8d329a530e5c22a4c8d9ade1462518c3d1173a34b2231c177079d10661b2830b1b6e106432a80eb0d0a118c63143c98b7221bc63180110791285e6418670879300541e48d2693632e74246468986161c72334cd171c1a279451882cd0b721b64052851f142e10cc4b383b31c3e0d94206868901d630e43348685083202941818d29104e26c2344cc8f014a141429082cd191a1a2270fc93f0bb22722707c28b0f2538364f28d170bca175c4a483a1081a24e2701c499007a062a700c3b11a8537ee03c845a9be30e5c1bb43c187821602372c22702e21b926f4c5730b6937966e2826d057d1aa617282c08d131a24354849a8e93379440582190e91379610b82150f2531e61728c789bc70e5c1ba4de1860a31ca58fc521163d372e239849c9b6b14847034d778a421282354c03d0d51190e32186549ac7049c095808100e1355e1d98c389a83001c00a83269a0716142398d029a53272418289a68ea31d4414982950ea51d463a8829d107932362be847710dd288e61e877f8efe0a2c5114c3d85320a6c147876e986f0a6414d878c8fab0a6414b87d497130e5c22d4b8580a22b725b5c23b057d2bfe028800d10dd2bee42e829d0ed52b7616082c300a608ea559c05100a60b0a11dc23b047a005a3bfc77f052e232a51bc5e3118128ce2c28b88946310f416685850b72173429080a4943f13ec6a34a178a421aaa344c4990d1212824fac4cb13d70e7419c49e58b0a149c37049d5876a37c24e7c5b9002e08ec6e549cb8a4a2baa4e0c9e5131d21a602d840510d126c62ec8de112e1191e0bb864693571e742f287d49343169423d8580928b00cc041806c90e70a743ad4385846a0e140498c6290df0764631486d990630da434c7f300b5219614c829b0f3d217e61e85ae860314841804829905e05c43eb48278a4211cc27c8498902f252402c88149023168c2c041118222343a3f9c3ff1a2d1d3e2908de88e8308d4163471d8e3a34b239ac3b10612358438ecd410cf11c5618587148e130ec44fa470382ee05d43a146e78616106208dc11b04191b9614682448dc70ecc18483cc8dc3) (q (ReplayFast.packedGroup 6 0xa1605c89e30a42161468b86a7029211a41fa8443050916362e988648a37219c14b87b8891f3824424441d93aa21f2180c84f05361e420f5c22d1a09064e0e881ea8297113c65f40b993c604642908d170172209c703830302de064c69f831f18a622140a58aab11f211a421081230146322c060873e832716142908d170d4e064c16888bf0b6e173c08041938a4202e470388271a2e0ffc64740b98b0a148468b86a7023202e46288c53062622146758c3f083a064a05cc5850a42345c4f180b905a222fc2db85cf10b902e62c285211a2e1a9c05c81938602265c41d87ef1142249c1f1821302e2064c24743018bbe285c2c640b99a2e0464180851b05a202e40a48aa48a37345c2c285210d4e10762e9897719a2322c2ec898912261e74238853703a2123c6b6851a86032e2c20e8d170a4216142db88bf05a20c0454986a70ba619bc6688c8b0e7e17644c4891312c611c41148e00883b2e2c2908d170b9e161435389e30ba61074168885d8a42161450286a78b720b3445f458d931621742c686270d4e16ba5c5c5d30bb2255c49b8305128d107664585d91026255c4898bdf083a25aa502c2e301fa1732119c40f198e08cc5c58b528467331c11982d114092f7e42d81710f390436290810c96e7302c5ef81e916e5174660f8c270ba230aa663c2d1016236a46674c7980aa31e20a3c2d10162051c0964a0581622812657c5b7195d1fee16e82db0ff532be5818ca095ff01dc10f48f985a214842c285cd0b6e33ac1bb83130725137627a84dd0fc9217642e879f102a05c457f40f381e623e2650c3bf1ac920f641e8338825304a42e64c9d8a423272157c1d1055d32764138c8f1c0d325e01e8498991f00f46508326991315f40af8e02959f08bc12942d780222b3a094c2d7025131e6179801698eb311c23a82f3093d04360038015021931be0418b4498bf145c0e9441d883a338a61ecceb01f9046608c88271a2e052467c8d5e850b21942e988711132176442d8913050a262244ac7e3052e2252337cdd10cdd0a1e13f80d5050d0a164b1822908e20a121f1c3e3107530de49382d911fd2fd61b7838893bb0a7414987808e13268438489dc8233148408c8e0709f22fd429081ff0aa530661788b52940316945818580916b22d45004bf59136154a5f9c01d00852bfe42e8ce3122926de3c4875585321d5208ec9b709be1eba08cc11903c2226c68b811d07fe31ba3c3c7810f0e0b643cf476d95fe1db43b741a7834e2ce46c58bda979721e44e0c7c7052e258a44cc9c111312226439884d0fab0a6c3c747b1986e212c14e8758891f05c46714419850602742c043e3948e074449341199112226c08c43c394f603a21c3c5a70785046629081190aa50dce24d857d04a104664448037009e14842c2848f092e047463782f3070e1ec403c87d519d60dcc08c8bcb0efd04661dc87b1010201e421e8bf30552069408c842507fe0f8a08cc43d02310f8e6b9845b07c610625f9c7b100f200dc0278bcb9606359c1ff83b9087a116c2128119823217325a9c2310466005a3eac2d1062a1f52581c23716050476290811d0a9d2d166bf854e823b222401b85210b0a35fc038843f1a2e03fc2e6811d08d20e7c29f44198832069c65749778bb2204a0d3c1a712ed2c0e11c801695ff0b7416f8782911301ac16985210b0a222463782f3087a32246234873853221ca3eac0b90fa9280648982df119525a6171827e91130b4c2908d730b0a044c50047d59ab2095c1188016837b1f5444441a7837a069c59f486592d221943f78297132d2bee5a78c190362301251fc3b5089a325250bc79f1316138449c4a0f8bae1e4a502cc9d025528062e689e38872345a438c87112ad274e2d38c96937701ac5a9499b816209624c3c57f04fd22a616d82dd115125de5fc8d8b168522ee48182df117521c63e0829710e122d616e82db1169071e5a281cb038e06dc59e45978b16165a0d9c1b317f206e45a1496995f6228249ec5a11c5524d62828d168fab1f544bb829b0f252226444875f053a214247cc3c7084921163f58297132507262c68a02836706cc0e48b3e8eff1d443bf884510b60a443b448bf887217323a8cc3d0ea10dae6298aab06d6316241ec5a3099520a66d18244901311bc6ae47ab81ea10a2296c52d187119be2c98a008b5b232c2ec88fe8a7b05dc0ba874c89070bc419e4419975204c45e543c989d213ac27187aa80c7018c1ff80c8851f16ac4f140d98d4216ba031c0630b56334406c8235045e15ac112806308de14f42ef8d130cd224d41e4841907660a3c3fe88b902ee120a20cc809117e24f40bb8c5e8793213c41e8849076616446a240d980c616ac66880630bbe018c06c85d3102903661e480630a7a16b406c80c90b5610e416685d31b56322c20c81770a460fdc1818309071224e4434866f198d16b62ef85890cd20b342d684198b56174c6d58419129116b606489690ba625944a483b110521a2229ece1900c5036616680f50a7a0362147c46f051d0f26689806380c60f242d68986906b0c2c4cd45ad8ad619a411a822f126a345464585ad1b5621dc0bb83f7061638422d6c83513a6283c47c898f061616b24c3c3c91a3124d611a857f019210e416680f50852015463c45ad9c4210766958db6882f26ec2ec893480c7018c20b8cd100c6) (ReplayFast.packedGroup 6 0x18cc4be8af9150136de1be83a895f3378c1d4837d14fd1b0e0f0834700421b0a46fc021158e237c1a38a6f0d871b0c0134af58b0a17142c4821d0a4a33bc67a800d809e00341064a358812345a4dbc589037e26dc6e44999952633a2005c5890b0a376c51a800b19de004c00285250a8226646d885850b0e0cac571834712ee17cc31983a906fa0e5457249998b0a28d40058cef002600142c385251b6e0cac4cc899d873a15324ccc5850b0614444cc85e915c225dc25d8af29333160c2c285110946170c31a8dc1072a0e6c19b84bb07122bd457c8af306fa0d9c1a38999089a26726e4c5850b0616244d787ad02ea218a6e0ccbb035605426dbc5251b630e741aa854c94cb1ab40214a35843a00146618db11a92030c525800b0a4a36dc2a68a35027e29926dbcd49018600442b1856b1b6e14040d08df89b6f35242c285830a22030c2b1856b097637e26d8cd490186292c0988a509a93160c2c482a90efe29625eec5fd07512b4e1bf810b15a52d063df8cab04192a9e2c1858905521dfc58a4a61802a002455341c186860874292854d03820d141a38a6701ce013458a800910e60f644f541c1868607046b986d316460d2c53046d3806e1a2a0e0c5250a9a0d0c2e185850b8a161c10e81c1064a2bec1c7820d073233d20e0c3430b8617142c48b2314fa0d2c5308d49009a039c0718ae3005a2c3456881c1025a2a54121810b0da52bee2e185850b0e0c9401e838f05e60caa0e5c39314fa340465a837f164106b60d68bef180a06ac5a741ad839606e40d68b3883972f6c0e18b3e838f071c5ee81cb1669071e0df81c1168106ce0e381b315f53226644818c915b0b6c16e88ac941f176450746df8bae1b7a6d7cc8d1b5b17942eb879e813f027c07c4c8d8f2617643eb4c6791b6245c16c89589233246447182d912c931063a987030f29269e62089390bca269a620c5d90bae24ba364cc670649112e36386c8876f0edc40843db85422c421c8c44b07b50c7e293843b063e0e42483c04f00a6241a006c003001a064220ac365191a10525ddc5231c491b265dd86c900f6003c20683fb06712eee03d800f17220fcc2038338970f14ac6204b5196a22e1a5c6cb61177604245c642c580a6014411a82c49b5301dc1114da39b8215326cbc05300a20b2c1614c4980a601441648c488ac3149c2b04d958b96172418b85070726128443d8de6847f0054009823e9b17149c24c46ab8a4a1aaa6b6c43b063e36bc4e74d678596359c0ea8b6a9acf005c07b8adc9acb0db422884229ac7020c0374d5d8b8e15324e0c2890b0616243bf80c507f235cc074488183de3834245475786161d5a43cc5d312c921ce2c1882b10e61f564e082990fa921ce2c1858910f221cc426482b8b060a123fac5d30f851f3e3af888102e61fd23bbc03d0eee0caa323c647105605c43e74d5982ea1b726a4c5890b0a00bc0c8815d031a17142e08d7306c2082a4f0c5850b0e16244f087bd02ea21aa345c5850b0e1a2a6a2c5831a2d23be47785e5119534562ec8a0698fb28d42a642a385463312132cc05176609946104a698b0e0b4c5344bbd82ea0a341138d5096c70f841f5441f85fe107c1bc4231846209425aec529093521264248016946b0e7c68f480f901e26140e8890c8eab10b421c80fa805700ac3aa43818702079c41045e7987a0bcc07e4485876611bc185848506ca179a4c3cc73076231f226dc98709b604245de4a2d8a4e128221ec43d07ad261e08584da918b15c44c347e19316243416f88c489b72d8c0828b5c89af135c26d87dd0fd6133c3f144f18fba1da40bb874c89c705c40b9888e89af13c427187db09ae1f62271c4d109c61f82278c4df09d613c451644db9a2a28d426d8a2e9a2b13542738a3c9a2313b451a4d0d803e010a663cd2703b92e8e0998ba285cf32e41734cbf8036010a0c5c02f0322062c428c52909311bce148828d10a11b6e37986db032e1ca264ec47309f6126a0b1c163033d32661ca82f90681323e6f58cab093d31e62e48552987f029c69c4c37833a062a615cb53002e02b41294c198592095a605c2a31b2907ae2c481ea97bf00f463c4b8b95ba026400b4b859932068a300c6011a710c6e18d8b1e960f08a43414acf86ee148c5554a93898e068250bc191031e2816167822d0542094a4cdc2d113351eae21987aa939f149c583414b885a052a079c43301e505fe294817e871b0b24567438b871a171c1c54977868e008402148f98d4e0322442c6550cee352243ec6730919219e16785cc90bb14fc2a64391809e01541c8484f997a0e22424cb03070d20ee06182828f230b34028805312362e123aac07f00e10f06071812c8253128424d8475064d0466262858081730f0421e80b905a6046429085850252345a0bfc47702fe126a337cc37132d169e5fe81ab168d0f0605c82d3023214842c289e3078204a60a481288783103c142c3f51a2d08ce2d383c0839337440e440b98fe6046405c8289050a1d5433789e30f22032441383130a42381c01e82328f2302e414287550a42381c413803d064e003c1448c19199d1d562908e07104e00f423984f9051216143bf8c9d05ae32240c585a5033a0c4c006828304fe27d41f489cf05c50a1605c8289050a345c337c2d10a42161445f8579199d173e2e7829d0ea9173e423829b0f11))) (q (ReplayFast.packedGroup 6 0x7c0008a59001629446a485850ac615ac2c18525019e0a0c57a887307b201240148db10a22153200fc00b0b06162400f82a90efe011a00fc0e7003d011e0718aca803f158c2b585c5043a14941ab8d73009a001c0698283152633a45a0400b8002011c00f800a809306744cc401f803e08742928cc3000e26640d04047803e00040698d4904f204cc52e4029873a00a2021c5850b12056c0c840299526131c00a8340803f050c00085c30a4a007c0148d49018a2bd4021839b08d1010e2c185871b62103a014c0d3003d009e2eb8864803f000400580e70ac615ac2c1858905061dfc00f400b8262292a000c00b000216242c182a9004e09bc136825b009206640988aa2801700042c485830552009c136800b04b601240cc8ac8804f002c00080d5004e2b3409e8a9e804f000406a813102662ab2005c0e50003002c013800103ea087401480cf0b12160c3bf8587009e170c2b1856b0b8a15a4140807d008635f40a782e300e6108c6b2837100b5010e08a891a8053009c00081f50052045455f891b02722c22014c001019e000410e8aa9029e119409f8b12803f04c455440018002170c234839b15e900060008acb0092009c0fa8afd02a6007c0e18b150a922c5c01485e91a1a25dc1a186d3161900a60f0861103a604d428b8af516260e5c587401f8002012401381f515fa054c027801f043a14940f080410bd617cc305863302f6010c00f8acb008217cc31985830b0e011c586802906162a644f040478b0a161c2a0832506860d6c4be8c571625010e2a0837b00522c341d483430da500a62a0834707510006013800b0b06161c2c4852500021b0c4e0840f1b622bd2000c5890b061dfc024802703ea00fc0f08103000203a408b8029157204dc54f4029826204bc54d4001837e007c2c18587019a03142078343008e17a42f58cbb0bfe182c0218a8f02f20004014404384b606fc0a98cb302f22a34544827902662a42013c04902de171410e8525041a019c0138069015629e44db801f008617cc31985eb0bfe054453780db019e29ac536808d00510546029854112fa2a0467a8c57072e0d6c1d48a7f06fa29f2034c02700d202ae0728a6f0262035453640698206009c0338049003e010c2f986330bd6182c2ff85250016170c2c385890ad207842a08a79037e01a41818db7072629fc0558a6b017a002402d40ab8b0a16240bc824300021d843ab80aa80d3040c2c185870b1229f455e8a6b02f2090c439800102ae055405587690762163c6a1402780ce012400f80430bde18ac2f58ccd0016160c2c481e10d3a1fa4013837b06fe040c0ac81510efe06fc12d81c100d2090c14f85df0ed107062c4800b0b86161c2b480bd001200ec02d8b2082b3019c0f087e90092007c02185eb199a009c34e800b02b2037c034c06703c21fa4081869d06fe0dec024801f008617ac66680270016170c2c385890ad22a540348a9682b3040c1bd85c30b0e16242b4810b01ca2b4c0348ad082a3040c2e185870b1215a45868b0f00d30bcc02d40678b0616141a181c10a22012403380690b061614288801f15c201040df84bb15da03540728aa302622b22034c347068616142c381e10bd6333465a837b06fe0c94590839515e9019e25184bb14ea06ac570860d02a101262c285830a4a01240338069068607041a3854902b21442034c04900ce07c4530854100d2072c1778a7d1a1625da177c52500ce16142c3803d05de1a542a642ef8092019c2c2803d0a4a170c2c381f114c20cb41c7839915e9072e2c2858706f6072c0ffc03d0659072e1bd8a7d06fa340453f40698092019c0f88a610b12002c2e185870ad214940f0806907261a741bf838316421fa4081805a80d316142c3803d11bd016e6f18c4700b603e42124067809229c403381e10d3a0e0c571834f00ce012453885850b0e07842a0832506f62f7465a4067809214942e2820d0b8616142c3821d06860d1c5718325071e0e5467a404983fe01241a183470be901260ff81f5009216142c385250a8201a4033806b05de152434a81cb15c50bbe177854c80d307fc0fa80490a820da4034803715c6072c177c39d1245072e56c8ae91a022b9417781ca86d3087403781ff001615041b446c3806602f21b4c5870b120dec03583a9017a192c54585ed17e5072e1be8db70a2e192431e8368809316142c185250d8601241a181c10a9214440e581ff0beb1b4c57141cb8686170c2c2858702b22b8c192838f16c62b9c09a8ac682b30d0c2e181e103e22bec1c98b01164a072c25d8d010bea2bcc590861102b2317a46fcd9d0d390126361800b0b0e16240f088df15f201245688a7d0fd2040c0858dd5152901262c28589007a06440ad858703e22984196837b001607842a080491baa1a74535801d1a16010a024c5850b0e2984196837b03c2040c3f48a7518d2192c2f6804903721a545414c698a820ea257cc5870b122b1c5718a710fd2040c0858a8b157b00ec05e48df8d8607fc5718037158e002c2c285870b12150446f8043003a2a2c05e806b05e20cb246fc5f30c6625f46ef8ae68d8707842a0802111be1b0c0ff8347008617b42f9864b157a36dc5724abd83fe1504319897d15ce2af4634837b07512af6210812f15791b0e0f088df00420c0c2e185250a820e4c3618a71068e07c453080430be6) (q (ReplayFast.packedGroup 6 0xbc102804b0316083c2e38469025a361c07d842f081d055e1fd83f5144d016e0cf817b005e010c6e5815706720fec0b38aa706a613040b2805a86a7326c61e415780f2055a0f1c6190325062e2e585c915d61c5a0b3c167079213cc4d684f50fb5059e0b389b91a221faa0b3c4ef09e6139c3d6404b8b8a1704017820f00022aea021c0e701a60d4c01882f102f600bc021804b09060cec03d81a307de1582065c1e316d1012e1a9803102f600bc0b382f100920fbc19c404986560c9c2938da0808700c41a9804d05e20d4c6e780310d1601dc03c8b0306760ce4140819d0982326c119402f805e056c021804b009a067c03b8079195616940bd84c101960bc458180170672030c1c3823319360122065c5a500ee00bc0c583d5045a032c1278a490ff6326c53143d585420f5450b45db8bb60eaa41cc5230a9d1e3e62482e28dcf0d9437345fd8426086441c45db8bfa017a1aec5db12fd08ce119884885270d741498963052a1e3a149c29305221f1a45ec5db0f350d763ba88e1053a22f2025ccab02b60d74025818b005e037407389a3045a067a524c5a51461012e0258cd6946308b41508280878f16dc2c083c5878e0f1400b418b805e0644239818a9347268c12985c91a95227637486dd052e1c42422c8451139146e28d89469347056c5618191059e094a485c9930baa265a10bc7eb0e9a085c3ce474b8a8a0eb21eacc930b92126204bc3d5012d1d1e33b86390cfe12241a681ab09511bfe1de8580826f1bfc09b8131027a2efa37fc6ff025e04e45d246ff97462e820bdc17b097600540d046ef80a63152376c6ed0dde1bfa3a2c74b0e8e0c243a2444788da05d45184445888e11144d146a38b0e1a8a3fccc351826145c6194381985a2e0c6088c2917de30c41c04533826a04fc5d3426184c22ed21f6c3ed0ed605cc0ba87f8861f0c3c48545318a6614c2523c4370aa60e3c0418a3c936f14a428389b702fe3552521c397193e004c6754a3d871e36ec1c44a3b8b9236d427c81fd0aa528c626a8488945b0a5c6cf461b87ea356a10dc0250c36086a514c085156d26de4db849893c3004c00480bc936f2bdc0c384a08d2b00f424b8694919723342e988ca8ddb1bb4377c9b70dde1c4a45ac5d311691bbe16f86ee93a70fd44e0c3fb1a2d0ace31782b2936f0b6c16c86fa9333175c4a4497d8afa1ed221acc150a8a308a214c2290869092e14c8e04822b0f4c695824a821b043408a41c38ae615ac0e1409b8136031a0e1c5790afe070a07cc0f9085124861ff84051a2d247e2cb859b11fd129e2c984a6876f161c1db479183621e42370c5670dc10da6295836889b3148426c491b8a46297a280c01b0089000e0078002839316ac0e4442f885e2bc20e6c501039911661cb8458883308e420c43ed84820fb23c8c2111a49000e0018790921710c45fa49098b6e32820e4c58b039123ee2748df691bf0fac1c7483d872a32f41f583df03a6318441e48c3884234a2458c039192122be2108c58913315c46eb46e18ade15f42ba84ce81931b84064487389da166c2368867832e12a2370c52b0dc1215e0d08cab105311dc24d47ff8a421ffa408c2d30d5505b60ce816c8ecb1d9452248038a562baa400c58719951ffe28385528ffb10dc234476596ca195229bc0a707a514d644c8e0b0eca0a7442b45338a6628f429b8a428a6714cc29a8a3a8a6329045248531148d1fee1508c2b016a324a253c4710a6e129a3f4c959014e1c4a18bc317163d1f8663e85528fb311cc408423f847e298a125c22904951ed66de82828f4708ac34b47a19926294c05a8ac28c1b2f340988baa835b06b43064757845220a2337c317145918ae315866f0f691b0e02b81e516e51a6e53183388ac3004400a8d410ac20caa337c7a30c560c143d3462b8f421e8a308c0a70181139601b88fa89b3141c24d4453861628c20f5c22d03d6114a267ca630679071e45488bc836f139426784d90f4d06b60d681b7038d13963d484e50fb118360d681c7036a06a459d460b82ea12fc12645ff96860d1c60b45f58a4630ea2f7c22d054202d412a44db845a0a8458244bf9a761222258c22d0542274a1c3c26b033a20dc2f3838702f110d60ba8d50883f16ac6d543d78aca0b8a1d4c2cf16510e76292855286f30154514429f853e2dec5b681e316ed0dd62b8857f05010dc62c28d9886d316dc21883598b12219a1a0c529093d0bde0758ada85df15f42b7827e853f0a7c60781e717d10a7e0f481e517c509be2d982a884db08bc60c41f582b605e2010c5210a9d007e0108347003d050e178814283bf0de41ba84310849074e26084c90b01046625f81188337066c6e282c683970e6c1f083388387349c0ef41c1886a0f5a0ccc2cf192505ee1ac84bb19fe0cea0bcc2f71a0d059e03c804c82b3151c1d641579b1201320aac397083d054e1a98ca482a312c466c414386a2371a083c4db020d045e3f0892105b223da08ac8f513060b6448f410d821a230c16f890a821b0b7416d88ae81571f8416e82db1161016e1f2805a811b02343fe880105be2052046c7fb0ffe0b644014073916a19ba034c8c105be2422033cae3070629c202dc3df0b01013e4ab8711014e216a024cb031639011e1da8414805310fc1c4401f8d3636da005c01502ce043419640018002002c00f8a5101ca) (ReplayFast.packedGroup 6 0x10ba06cc1851a9a0b3c62d825106220c745a940639a26174c3ed85d309be356c06c81270812018c2c884f50b5e0f2c4b286a10d0e19442e985210b2213d42d5873f076231cc66a83030146209c27384a7063e059413c891b10f60d8c2a7852f0a321474238880e863f1a843288de10d4a19fc18f89430f16157443344a78a42127c136846b0f4624521e5c1851b6a25940c286a50cfe1a843288591079631cc66a8303014613241a041278b561dfc06c8d5b00c6164427a85ab07fe16bc35086a50c3e194433f84a7024e252a253c73f18e60c0c41384a7187e21243a944a78daa129c3854127824e213206cc0d90ba61f6a06cc7471ab6137c2c884f51c3203643398e290d2f102427344df87fe356a264c57d07510f2e4a8883d0f19049e61f870480c7356c0a4843900c60a241e580b105a204b40938cfb01d210246b943cb8ea2018a1aec31316a5018e6ad806308120acc689431f8ca20ec434b8471126637844a142b38b5602e2031cd5b087205242c884f500c60acc1e582d1024e1b9c2d786a10ce6194418f84c91a3638a41ae44c985a216240b285230ffa22fc1708a4301f90f2e03184f51ab6052415984090b2216bc35086730ca20c7c66d861f0dc90c7e1e5891f1ac21322159c59109ea028c05884090b5e1a84339861f1a72214c6b0884680c7356c21c81490b2213d4425831f05a2049c075840910be0ffc4a780630b5e240c26f86a104560aca18fc4f51ab61644425840910be16bc350861f07fe0c7a42fc14919b60ffc42f88fb129d212e05980b1129e212c5de878c923f253c4ae89311bc2250247dc93b101224aa337c5070cdd23860ba83ce8ab309142ac85ae8e272d4c12844a7832e129c389484990aa20f62388866900f16dc21682048fe306c460a46e58fe21e5440686e510a51fc669987038e0631040b987f089bf240c0e8880688c7174c4a4431f929e201c231884a815f273c18f80af1ad90dce2dc8372870f10fc26f410b870e042a0adc58f123d002e0ad800a812f0bd404b44eb88ea13aa04dc275013507ae2c481ea8d870844361400b800e002a41dcab3171520d66cb8d66902f2acc5b5411d8ba60472400c52510010cb601d832c8e4b31cc39247f9990e33544fb4273859e09ca08bc869084d02ae05581168fd7355458f44f58dce13d23edc9dd0f3e0a5446647cf87620e42314c5df0ba62332049c0930d51099e30e862904cd13d634584f509cd03e621680f88ed71dac2eb875e8f6f11e426544eb8626362a04ec09d05010eee0ce827e873311cc17889f486470c54191435381b611a2054c0a91a250cd62268986815f11d423b80ae864711cc19183ba823b177c40b89f08153356c2048d5b07fe13ac6ad84cd066a0cdc08e84eb099a11cc05484eb05e2209a19bc5210b0a19d46f3833706a60e6442e435398a603fc10085f4866f19d42c288270a7228ec18983530be90cd62d584eb0172356c19a811d104e0bc44138db5007a11cc2d285210b0a112c26689f501522c0c0ce86751bce291c1e3853910f62b3a19ac5ab09d602e46ad811d066a36d426685210aa621ec413803d08e60cdc2c2844b015232bc5558a468f5317740de40a98a4218dc054849a89bb15f42b784dc8f4f0d8419744dd90ae0a0a08ec5d309ba04723b2c079029d1d1633a85230e8a291a277c5b909dd1d1e2ef872082cb16e40b247458a5e35aa38bc3c508550e2e21685cc83e707cc3b0418f802a00240c7437586ea36f21c3c8fb071623ec1c343bb8b0e0eec50046e78b5628d2068c0d104fd16362d5858c8d4717042a9468b8ba6177c3cf44eb8ba6177c3cf84eb130502ee2918a46815f02ec05744e5871213941c746758a461532057c0af002d08e611c883a8c8f030c00b4631859e08b450282a10cea094230cc86d09cf174c2ef8938832310dc27341618416058401a81908c1b298c6304387870e26a22fbc0b707b515860e88ad48a2f145c1bf837d16fd145e6128383170113ce6e68630841b0b4c10641658b120592277c5f700c5139e295835889bf200c03144d1876216642368d4283c7078c6e944c9925237fc49644c194ee109a217c0b119b50f562c4822d0d350f260f18d32841b14ac035820c83c7078c33d438b89d613443d4438789be1e9a156c46f06ca0ecc18586e71bfe350c32a82ad18850e061b28cb686e70b346c6429f933e20d44d742798a463142139c1850a520dca130c5230d45097e184846d0ec90976058838c848710b423441af835e2cda102c52506b1062e12f825d175d05ee1308c0882cb0b242fa41578b020af4663410b8216055c51784ed1369055e27084d5135d042e3d687dd09a61f8a082c46d09da1d1a002c005098e05ec2a880871b45016e32387ce80972d445c6810b020a2d6a002cabb01c6001402d827301ce00bc06e825500b600146b980e7008605ec0178279098e326c13984c10096055c5d9813117a9055e306815702ca2f440988bb082cb06ec0b28131156a2ee45db883d070615141c587b682cb06ec5c98bd70a8a090c3b3415796ce04c45ac404b9b9624f40b3400580b605ec49e802f00b6055c19c8079009a17bc01680050736010c6b983eb0716038c0bd84c70992039c6e581670096034c140860d046a24840eb829f070214d43fc87450376303c60e85171835012e1f5819d1ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x127423c801703d60bd417f84c903ae14ec68c840912360a7c28d8bf117c2095c2ec83e28a3705cc43b450d8bea0d4c29185b706d5135e26b8697036a0a140b783ff0812146c39f44d78d2e06d428e828508fe0a245298b11059e135c2e585c90a1a198c29f839f06a5143666f84090a22217226bc4d70a1a085c11085308a7720f43ce45318a7614c460e46bb8d6e1af414b86c48a3b06d46458697081206d443282850d761a5c0da8865050a0ffc43881b5050a176438e879d02ea14741fa87d48d77176438e84ed0f391ace0da8d188d2f06d468b4687814e1f020dac40b0369097e12f82838fda17643cd425f8baa178c3cf41b5836a0a2412f8199059e212405285a11c5a0334116828284bf103412f464392f20a5c3eb425f8b420a2420280a51c5a16d41fd84cd0d0e190c12f869710c20a5c497469786121a5c43a8883020b29142cc81048d2f0c2414b897112b6111e2238b9d1489097e3e887c504be1e92321c6430f791a1e4d386b31b5a2b5c14485a10b6a13341fd82970d2e1a1a359c4050a3d1a5e0ba851c8c8721ac14b894c87b3190c3e941bb8c8e0f620dac40d036a24f4266840507f61a5c0dd89a70a3e14742ec89fc86eb2914082c1050ca906d614481b50b4205bc2b28b11019a06fe1718a30836b06d420283fb051216842da84cd06ea06fc34bc9a70bca147c28e86878bae25921bacdad0f4a1ef428e87c4837f06ec14b886110ea147443541bb925e253428e895a836b11fc1c985e500b506be2d0858306ea09f20d4c1a9036a06bc59a41a9837606a40df8b3c8c8f1784321c5d50fad162e228836d09810826104831c8a371d442fe858b0a361c722fecd1512c5162e4de8a071482146e269851c8a33276418589f289bf102c68c42858b560a1426f80a90b56174c2ef8d170d16259440a817307fe1cfc28e8696893b127423c441b8b16106a1c9c47f0e0507ae2db81ea850f35cc0268031072506762d28b03050e0a040ce864687b30f643f6448f891e0a6414e8762847308e400b44df9ab60fd46898d5b0b1a201c167884902de0a240cc80b7014602a428c85d309bd14662d586550cee34cc668428399560a0a25ac4b51396132226fc7f912b20a743e144d9853a1d72264c5a512d111ee06e80e319b511de230805a88d700545cf44278422379a1edc52f17750f662eb87d2823b02e408e8746808f1134023411d823a0f64231829d09910f666ad85d3023a018c1ed85f707b10f6e2ef85d3023a0a2403180a90b560f6452983f50e7e25943cf82cf061637fc442881487b316ac432431d86160f4208ec11d0bbe118a159c0591aa5047615980630bbe174c34582a1109217bc1678075023a20540b98b68856716ac3f980630152174c2d58ce50bbe1cfc3f4830b0f3e05d46d2424b851a23820edc28b11c105b623d816c82b70f640ad415783b6055a0e4c24b0a3503ce185848c80a3014402a842681730f6c07984090c8602e2079cd130566137a05cc5ab1a2e16ac68c84df09ea16ac29080b909b217f42838311063a11ac23b854d10ba14bc1cf8c5d01e60fc40e485af0d421e34343851919a1123e3cb829b10a9092e125848e8d631acc14e82990d611ace35d829b0d65137e26f885905de16321dac3b5160d216617784f50b56322c39f855713e1213643482d48f53177c42c829b1179190e17785ab0f5108de2bd857512f905b611b816c8057037401544dd89ba126a2abc0a70aae2e6c2d7447d8c8611f216ec2dd13ad0cb623a832c90930a8452944d989b202e224ec19d05c62312177c2ef07b736d468942ef80c616ac1ed82ef09b234621edc5d30b56018c15083db05de12745298849050a16ac68b81c90606172c1a984430bbe25644c389649097337c2a742ef88ee11d415083db065a36fc17748498bee018a24ec49d093e14842894847885a10922d3c5a717d520f62ec87ee8bfb141c6bb43c58426303210bc5fd042d07ae1e281ea8bfb17f44c985fd10790cb605680b5002d095e4a3898f06ca25aa0ffc32d03fe095a41ec215102519ae3358c38901f018c47742318346376411847eb83022bdc3f547bb80c626aa3a6c40b01490a7e3a6829e8f471e8c2f185e514311e8e4b785e112fd01b6637806c8f1b16ac2e985df1b5633441b2894885df1e3c17742d980aa01dc51e406985b222b403443c18866342215fc2e5057d0d7668e854c85bf2d5430342dd86ba0b7c16e890086bb229416d88b886430c841ae42d9923a25e416c88f0805700ac1e041c79232071c16f88a912091d464c485d914811c762e9871c8e9b1d343a889e88f171d1c322475398ce22ec16d82dd114d1d46182830913991d361838309137d10ae35c81d10d7d077e2338358821f109421585c7021e077a1c5c5b70715114e1d984528e572e2421245bb8b3e16d21bbc5bd0b6e16ec07e85e706ed0ea61d481850afa2d72382cc550a9d1b963a684ed1061131e2638d1c86ef0e4c1bb46a5896e1a6a326c1f118d507165318c5d0d3506d60e281bf036a2f62314c62906960d145a44629969e0d1c614461b8c9a193a2c8c72b0baa1cb228ec30913622912264c5d30f7511e668284791401018e0318628887710ec2c38802894f156c1e840639c2a186c031400d8a4a014c006442f881202e21e5ccef0a9d0c7e2db8d8c80c7177c03141278292) (ReplayFast.packedGroup 6 0x17cc1c1863317fe1d2c0ac8c070286301202fc099167e006c5fc82f70f2232fc2f585f3199a18cc02f874b0706301c0a18bfe85ef0bdc602834b068a2cfc5ff80851bbe2f3c1bcc13518050bde03c8def00f2301c1bc8c0305ee2ffc55783c587ce0e4e09f8bac85ef0de46018347167e021c03f808517f22dbc5e7854507060bdc230896086f3377c5ff8347167e0d4e07180d3179e0cde0988bac866b034c5d642f7804603745cc405f80be01740f281031a422fda095c12b039e0bda194c28b0eb10c0662282ee804f0bfc294858518a6080401342ff8b6e319407f42f58916038632b84a681af28a406b80e104b1099611782be831717b465f417b84ca062c0bd42db8822115a151c4f10546138c29e87f685471f742718830853711cc27d859d195a27d214cc5ef00990a160c3883484af01e4290821f0a9d094e00b877e848708ec163420985aa322416341f3834a12e46bc41a98726310442981711019069e0d481a683932d2c5a68413166106f66c0854c833b25c42eb898a832707440c98b0b1c6101be16782a90efe274c16985cb0b920fac19f8483067a0e2403c800911aa01bc28b418987d6120c1c4418189aa11b425441298966347208ac37d19c104063b68786817f17943cf40b782c60afa04ec07715fe241c11140978f1217643d740278a4e30ea00bc097002e16e402a8100802f025c01380170f1e136a00bc027012e312400b80b708161e3c04e8d4d0d8e02be57f80530d6e1b1436886bf0d7202bc16d83c4816f345c05b85a5012e009c03d82891a9e0f5205bc09700f6009c3c7822d00ee0a246b4827f0b42345a04ec6b50d820a743664027812e009c205809c815f10ac367409d8d621aea04bc9d3015e02dc08a882709f2025c2dc860f05c6179a04bc0af0b4a045423980bf045a162405b8db5104e00f40c083c70512340c0bc8097013a0e341714115802e02fc05780b71c6e06f205bc289015e169405b819d1a3102de68c840b016d02be05f8115041202bc0c481290391011e3f187e708e2011a0f5c521046d072605f8289022a072468c852103d608da094c1c9015a10243f58a26816b059468b40af83e610241048289017e04540f580af0392294c2e485f7016a04a411b8512847324dc4ab89470e22258c4098257050902be05f828914a6172c2e4811505de08240e480af016a02b457b849f0606345c1a9844301461cfc11c82430c9e0f4a121c65b0bb2281c6cd8a40847312744b14209822a02fc116828903e6094c2e481eb0812082411bc33f1a3a212a104c1c91a3107ce0e48d1683d70b3c0c28a528393045405f82a30e9906f60de81c90c89045600b81150f15072614e8720837b1f7c2e987dc822b102c0f540bf804e102405f40f98ade08da05fc027081602fc00b82ff037902fe05f83f5004d02fe00b8027081606f405f84730536090c294858508fa08246da882709f221940c3833707fe07246388327083a1b2458c8de11bfa193c07c85351906222c14c40bf804e0fd4013840b06020a6c1218017037a14a42c2828908fa16640f9841d0762082417a84cd0152138411c889d0ed20c0c05385370c9e196c1ee80bf09ba05bc08a878513960cd443242f58412009c205829b08fa07cc20e83010b32005c0de85850486219419a89cb05ea0ca40e483051952261a194c599083a1ff42218d9b0652197a19ac437085a072414c830506690bd6013840b10ca0c042cc82f50392378432a83298cfe129429a42f5804e090c00b840b037a14a40a68865060216642328535094a1a043308a3f053213042c5837907950826013840b05ea175443241f387fe009a0dec1f30651009e1048027037908e60bf81a1047111f64448bca883b1ec443842998532107211cc529093211d411c4301891e22544c442f58f52211211cc529093212842b781870471027604e858084871634121429986020a6426c42438486121c17a840b05ff10bc68c42859bc20c1423e424385ea0fd412182f5090e0a1420482fe84870bd41fa8242850b137c17a424385ea102c25a840905362f2c44e84c907fe072443888651bc2193c6458751050a196c51f844304862752264cbcb113a1ff41ff844310e20a161d88c8b050a1d4225ac48705ea102c68c814d043e14843ff8d1d0a9d011e3e387ef0f721f2c02387e68017148442b8c8f0016068224ecdd1130d121e17a801708160ca21f1ccf719320cf417d842280533264241802886531f74447829713010a6e2e787ad10c60a5c49b41f383e60a7414d885285ff169441384f91b6a0e6401e8c3685eb082468b4285992a029c63d4209851207ac66280a483d7005c4aa41b58dc2120c24c419d89f616d20ccc499093600f411940b78f46005e00b8285036a2e4200bc69707ea14746798697045a06d42c482850512135c00b8199059e18c405180ad016a02dc529801502de07ac38486b3033a075e39f8cd1041238420cec4370bea143443d8de7096a339a00bc4d70d2e147411681b5050a11fc1448017033a324c3d080cd090d067668c847f02de33cc1648bfb0812067470d832907fe11fc14f88770e7e17f47098cd11c22343c02c867916ea195c1f18de10e39067620482c907fe172c0c786410db200d4171819c802f06d428e8285051211fc34b84d7045a16245298565162217dc2f785bf015a)) (q (ReplayFast.packedGroup 6 0x35fc6bd40838a92054c0458082827b1ba439d87330df22ef436e408985ca148c2a6843100c21b642a7835f0b6e012409d814b10d20dbc457800d00ca050c1638243047a00ec09e808904de0f0a09ec5230a9a10c436c854f06be020c09e82891af603a209ec26f17d604f45d44083818e0fd40a7804b0c0d018629184310b6e012409d814b10d20dbc457806102ae0b94163823d14f5018609d8523086216dc024814b10d20dbc45780530b9a0db40068065028608d403e8c6f00c2020c0b685a5078e31e4255854e82af0034291804900ca332409d84310b6e052c434814302b2020c4a2815718ad0566006852300920194664813b086216dc0a5886906de22bc02985cd028631e4172824300c200cc0abcd7b02a709bc07441438a4610c416c413b8a4610c41c78389009200340328a3d0106153c0a18552821f148c1c78c6f1479019607a88f900a717142b58c628093054c2e280650862148c087813b02aa0124006836d0b6e014c20181d91a4e055c1ff845a80a710c429181530b8a0194087813b02aa0124006836f06da014a0abc5a30b3e1442029c0530b6e07640038d27131a01f429184310a9e020c34986d882a716dc13084310a460194006810f0b9a15ac52b836d19ea01241b7856b10de001c29186930db2020c03684b30a9d052e2c48d90827716dc09d8424821f16dc15c84210b9a162443440498a4601941b7836d0862043c02486750296379c3778083155e1b62024c00d00ca10c4291836f021e05540ec836d0aa6217402483330e5501260b58169000e10c42db8cf508b6020c1db80490db1043e2db810f027721a42b48d9080cb148c6d98431001a148c0328373147a148c03284310b6e173415c8ab1077215c415a808318f20e241ad84e4826b0a8c2ef81a880cb148c6d985690f5600342188523147a0e2404180610a46154c2c381d9002a1a4a006c523086216dc165813b0b9a0004006820f040e0194377854e801b04d42918431059616dc2e68a3306d204ec00681f71b65003600082cb001a148c10580650e0904fe13d8dbc826b04ec1658523086216dc210836d027e1734165856b0002318c67a8065026904fe09d836d084201541658523047a318c67a8cef00ca083c21885b714660da46ed413b827610c42db82cb0a4637cc211413b86d221a209ac2cb0a46082c10786d903aa2f7a095c0170b59045600b85d71199040e42181970ecd02be3c780ae817b029c393406b887e0b4c035812b041902662eb8778812b23fc148899680ef0b246c7826480bf2cac64e803d0ee101161a884828047145c3dc819711a9007e00e8353167e007c5e7801b18020d3c5ff8977010217a431a83670822185c2248c02803b007460183c5003630040118bff06a62cfc1a38977010217a42f5845f0c6a01141b384451805008e01182f1003e2f3c19c839b1806033c1c94023804604fc6ef8c02803f04d400f8c02808b18f416d8366803f006c6008ddf07c22ffc00e8357167e02044bb845f0bd218d4022805e803b007c1f08ddf07360ce417d80770382007203bc3e100830e6c22d401b80aa006c1ca807c806f0bc4660833880470f9c5d6401d803602540a9845f003e2e6459f801d004630141a58a650131008e04a82f1069e0fac60080bd09062cfc00f8b99003a117c00d869500ee0eac32586490bda333402081a700462dbc01b822309f20caa011c01f1732176c01181e119022f3a03bc09505e20d3c4f58c07003615042a28076817b0dec1bf8327006e2dba04cc44b00360eb42a188b3180d02565ff845f012a02640718b3e813325dc04085f3180218cc670837b1a0102565ff845f179e025459f8081180210241f5409582620cd2040c9770d5a045203fcc45017901de1118bf8808b0e6c4618c01008a115200fc01f019a0cda02fc12f178d009611382671441007e06d8bce8037006c601801f027604fc0a08bc7175a2ff413a8cfc8037007c1f0801b004a2f3a022c41106cd0096099813117fa026c5d6401b80be2ffc03b80791a3e2fe44918b6f010a2cfc00d837b06fe30041798de280370bdc65f85eb199a006c00f85730afe01dc5768aef0d3a009402e81e103ca01145ed810317ee2f1c0af803d0d5e0774084823b062a08bc4f08b9880bf01dc03c8d1f17f2248c5b78085167e007c2b9857f05ee2bb4577838300be2f1c527869d021207840f48b9917b6025401c88b10d5e0bb423f830c80bf01e44918b6f070601dc68f8bf9010a2cfc17b869d008b007c2be85730afe2bb40f081e502ae2fda00fc04505ee01e45768aef1bbe0f845ff8099180a017c5b7807f01062cfc0d98bf90692151c2f8801f0cda300464c84a309ea13da02fc0451bbe0f8402f8bf9010e2cfc0408bff0706011417b83a708be37ea02fc0451bbe2ffc1c18aef15da01e404c8c0507c20bdc108854702b20d5c02f8b3e82b333dc34d84170986154204cc3e106aa1a9467b404580f22bb45778c03008a11845e780851246022459f8b6f17f2026402f835502b21a9419f415986aa0f941ef860c80bf0bdc602805f0a8e342a04cc04500f2300c2308bcf12462dbc1bd837f1a023002040c64b05ee062a02fc7910a010116601804516de020409a8bce808b300c1c98c0305ee01e403b8379179e021468f8b3f17f2006c09d8141178e2ff402f80451b06) (q (ReplayFast.packedGroup 6 0x284c205814e81f328340a68a0b07f627dc20285990f9a03e44ef414d8686053450985210a0a0fec0da414f8bc228220a6c5e312d904fe203813e829721fc6d587cd081a2694184814b11ce38b41fd8a0d088e27da0a5c7cd09da05d46b78a10827f1794504413196e61b0c0f38be4810b04fc0428bd501a604c45d9414387d2074a09fc13f185e034c0718532827f013400481ca827b1a1c3b4413b861631346ab406b814601aa09cce2f1ba501d655b82988033006403a413784d6379205bc22f016d04be05480170b5e15642aa8d3c823705841034119943a065c4764097836618a404b41178b2e056c50341138b32166c3be41038206224a087c1750616092431186250cee0bd2084c197051a007a07fca0311ee27b43f283b1051a188207dc739014e27b2018c0310e5103e6184837481eb210405386f481df17644af40e1859e061412840db832e234206ac219042620b205dc01705c102e616985c7023502be236824b02ea135469e40998462007a047c0a7011705d4126860b01c21892044c17510f90086413834f004101fe03f8712804b0a2c0124083802e0a4a03dc0170fb5017e00b8a2280ab13a439a402189f6148402a882700420c5402f40738bb222da037c8c10bb223c2032c5b50ade167c032849880db07c42a94065869e06d2030c5290aa501762ab851e80ab13fc6da84eb0535014e02980170ef2383c3af4053802e1bcc4608297107d00d60bb81d119c6239430e8cd3027222aa018c0a70a3d009e153899a80430a6c6d0401d886e200a005c01d085a002c01a8031003a141c27c842d07c500760058055006200846af805307fe13e42048cbd0a0a14841fa833d067e120c009800900f2009c6b1821f01f6061412989e1003a145c08387010bbe1c6a00ec03109f21024005805500420fd419e8d5f0a420cfc0138079043e0614282864d00261b8423485cb197a007408980d5055203ec036813680430084204806500631484018849900a60ffc20480230ee100c6239840907ea1b82011cc970935007620480530a42161400e8023093635dc2ba857d0ade00c41ff8a5a8047007420487a6803b102429084f9003a2adc1b08b44803b13e420483f50906015400584690b960374073825901a6014c2de84f90a0a02e43a8852118ea10246b98585093e15ec2b780f9170a094c011801c80ab0fd402a850709f233da02ac3f500aa14845f38c5680ab274c03d845c80a7002c3fe80530a0a0fcc203874f09d60e7c19c4053885e014c337800b0ffa36d467c405380161ff469f84370a42161402a85bf00a60e3c13c836b05e6055445783970926125c01e800d1bce217402e82e314020b540318073049e2d54175405380aa10dc290820300a5015621b85210b0a01ba029c87b00a6154a005c5210b0a002c030849700aa10dc13c869100df0bfc2e6405588ce0152036c58505c609a413886ff18c5015602a852100c2153c283806587ea04a202ac0610016141c514806500aa28ca032c5b701fe326c1588df10ad90186290855308ce002c640805d83fa0bfc1b8405583fa3202005c40b0a42052400582ef00aa0a2400b812b0aca01cc170840901c611941fa83ff01b60ac412a81df0afe15f454e80af0a76127c4238321052208e202acdb50016148420480e301ca0fd417481df046d01462dc814a804f120c370849e8017014412985210a9e11940a6814901c6119c07283f5019e0ffc0138c811b6a02e43a882e9146614842a685070a9e16144e5820105c6002c00f827d00de065c68084830a2e1ee2013c25305d228cc290854f1a7e01546778395004d01564268a3c80a310241fa8db51a39012623a849e806b113c23440338fe22d1a00dc6eb13b10066019803504d900360068523086216dc0a580190092063416b85851466365400d805110d2045c2118ac5056e15c41df849703ea0e64087404b81321e0200dc4310b6e00640068523029601240c68a3300362b1424b832f10f60e3a00dc04b086216dc00c800d0a46052c0c6858500aa0db40aa805d092213e4282801b046a24246fd807c8037094c0318dd90f760aa43a8880f032e006a02ec18d1912116c42e85850fb1012e291800d003201242db843102960634651804b00ba22bc434405d801a006429180490b6e10c40a5818d009628cc08b845102aa014c6448c6b10ba082468182e480a7148c24b84f90db200d4036404b8176125c48d4049886216dc07a82cd0b9a15ac6364019886200644f28db5001a043c00c866f1b6a32f200cc5b70862148c0a5804902760dbc43488af02aa014c00c804b046a1d0413d813f0b020464257854c8097014c43481550a4607cc0d28d79098a153200cc00d003216dc2188523029600ee0d485d907da1f7c41981711121006629184310b6e012409d814b10d20dbc457805302aa0db400c82350076153425e885c807710c403086d906b610c42db85230296012409d836d06de21a4457815500a6006411a8c60803301842188523009204ec2db814b10d20dbc457800d00ca050c155841106f61b6404482e5058e090c11e8019063200ec01880830fc2012c04580ef00ba2e540478b2c81df2f04597808f869606e436b405d811e03bc30185fb00ba04bc5b0408b979a04bc5e2408380c61334041808b04a60aa409e8bc316d204245cb408b89fe) (ReplayFast.packedGroup 6 0xee41580fb07d6170c2e0803f0076237a01fc03f00aa20ac07d83eb005616142c18587064a103c22f806702ce00044024067964e0204591403f80aa20ac07d83eb0b0a160c2c3837b064a00fc0008167164e0df4591403f8b0e20ac07d85830022015401f858506f60c942078589031a03bc02b80670546163408e80d101e1015641580fb0b8616142c185870b82162428a8001031a226c46f832500aa04d403340d18b8a052406f8aa480ab00ac07d8011105616142c185871032209440f882100aa206a015c5850b1207840c6802a80771b4c1c4402b8076078407d85c30b0a17142c1858701a203fc043835f1ae603dc53e829f0056047207fc1e1007603bc2c285830b1203f609a8a5481df03ec008882b0b8616142c385c111360d1c07e8a7c81a303ec00880ef150635cc53386d301a103be07d80110b0a160c2c484f5054629c46b98666807716140f080570b1203fc077803a81ff03ec2c185870b8616142e285891902037c09680ff064a0474151829f15c503fe07d882b0b86170446f40fd91be0c9203dc5d300f503ee2048d4481ef170c2e0828681e32c541a58a5881df160c2c4825281a30d1c591403b80762b7a065c3fd1a2d028606e80e31ae6041a008c0110c3101860688060810b039c0424095886e34da03fcb730262032c5bc406d8fde05cc51c406182fe06141d4832d093501060058d170043141449e850507f600842068094804702fc3eb400f80be36b402940038006003c0058040801f002c4e0400381a205fc2c28529001e08d400185b9058a0664239847507f206f2007c00301a214a40078db507f22d7423a81bc801f003c0688060801f061c16580d103e20afc2be885105e20b9440b40038596034429480fb09362144001800f00460e642b985a505e227ac2a881f1057d008e00180d10a5206d2007c0d102fe0684068817f033e0344294849b10a216e40bf800b0b0a0b1411a85a51a060c8c0bc80a1033620dc329840e800714a406880fb0046214424d82cb0b7205fc1888003001e2acc56e8817136e08ec05087bf1a06058a007c1a1106e003a001c0d101f621440018331155d000e06880fb10a20c44294802309360b2c03f8003136e08ec078806d18c501fe07d80ef05ca03ec18d83170a520344011886902fe0b144db80f700fe041207bc0f70e2d03be068885106220c6c18b85290046126c16585b902fe16145598add050a20ec4db823b00fe02842c085a901de09f2061c0c3112d03ee07d80d10a52267207dc47301a214a442e400d801a116443440ef854a0412068c00b126903160778a02818703ec07f407f859616e4355800b088101d6605850b000d010e4d9840b0a3d00f62e98916805f002c68940158152005c2d785df0ba616ac68c8d170016260c20d8015191635c4097401587e2001a007c47309fa0d3c31b8a1f1a31001e00780070023102c4d3400f800e21b42738007801e0bc46e78007037e0044007801505e2373c1168589002e0a8406280c305d2071401e85ee8023003c008800705e2373c11682a1018a120c17183ba802b001c1788dcf045a010c17180d08023001c1788dcf037d001e62482c905e21fec1788011000e312416482a119e618b41c6807f0655003e2c4802f05fa0024116800f002a0be408a80fd0466004c17d8479067e01e403a8a630b42005c1508629021e144407081ea822b00bc17e82fb0012004c0078015045a162400b82a11936298c11984790b420cfc03c82e300ea1594314810f0a22038424a8236805f0a8401740838d1614ea017cdcf010635cc03a807906760ce408a812b07ae00bc258412b845a162458e814304fd045603c8c9b06ed020e1168589002e0ba43148115025612b425d88c51132020c171412b8256371c11685110676038412b412b9b9e08b42c48e37067a0f9c1ef87b4822b1d3400b862905d2373c11685890a2614542398d030976038420c88c504421e3c2ff8301042d043e2d084b70a2501ce185817500be043c2ae855f09162e7418e405f80e60a4414a811500be242a08ac05f0e990336667825d0782051a041c0cd0719019603282cf0e2605f46154065859e060c691405f80be102408a405f80ca1fcc03982950522019449b895702560194041805f00e60a54148898109da1cd44c7412b87ea04560328d16812b0cfc68e835d00f220ba032c05f08162554144840b0ca601cc148819d07f6102c03982910bf201cc2058405052207ec039840b081a269c439861b1489017e03982950522017c1448521012a216c329850500c9025604a81058016345a04ac5210512194c28285bb04e6103411b407380e604ac14e8095002e1b9c45b4073881a025400b8073119d025604a81050ba604aa082c40b02090256082801700f6102c04a410582aa053c08a8343002e0a2447e865302a6005c0a78155080a236c144811511fa194c47b88f507f60c2408288e282ab053c08a8343002e0a2420285d711da147c32988eb0b26055447483fb06120dd446e41558512194c0a9c5210a0a16ec0da414f8256174c03d812a822b005c2f08a3680bf017c0a7828d052e04520a7c2410816014a0a6c5d711e904fe4b5840b01f2175c4b340f992da107c50a80f9027e26920a5c1a5003d03e66d380f90b3a0fec20289df029a38b427f80211b86282c0a5896c829b)))) (q (q (ReplayFast.packedGroup 6 0xb44075825b116a05842ec812d003a04541858cd10456054a08bc5d919e6232a075c5b91466047a05dc05f010501860a381790391000e2dc82e9027a02ec00b81010561000668c80011a2e05a407c4001822e03ac6688d190002000c3c582cb0b7201846ee81cf029204b408dc46f1a5e345c4e9868d100204743354061822e03ac001878b19a20554030811b0292274c08e873f025a0c746428c3880c3346416585b900c1046e02785d90315045e68c800105960b0c0e782c1044a3614001878b19a211bc2dc8d1713a605244008117023a04b41b2899480c3200468b40038006046c6458d190a520182001c241000634620c5c07b19b904de1648137016d06160c28d16830f13fc052411f823e345a08dcc490235047e3c5811f1a3105560aa8d16830b002c3c5418380ce134203dc07b014e18220bfc5d9027d05f60be803d02de1dea0bec77d02da23ca008c34d002105e61a3801082e30d2c008416f89c200420b6c4ed002105ae1d2801080ab10cc02a4169885a01520acc5b700a9050602f8428827b017c174403380be00ca097c05f0b4d00c60188ad68187175c06141258eea0a2c3ad4111994e1582087c79710aa25ec48684291309042e1ab8cf881f7179409f407d826a0cea031c1770222050c181862304f219dc09280571a6607bc266842680930ecc2378485082a13342978d5c808f122c32c855d149900760b98082801b0e8400840019a2e1024006839d0596149407d85b9100204bc00e800b0282011c2a780490afe15cc1178000809316e463183bd021e1442023c00d073a1334292800b0f16073c6688e1d0901003610e8525059604bc07d82e5058a01f40248525059604bc02a80fb003a002c3c585b91002011c0068c8a808f002c3c584cd0a9a14bc29c816702160fc426a804680930b2c4248a050c9a0e12006ccd102b200340ba8063009204f4229415999a2384c39f8715025902ee2dc80bb05d10036006815880db0034036413d801a04f208bc00d022d059e0068750808f00340234163801a14620b0c00d10ed057e00681d682b700342fe4141801a0a7a096c00d1c21013e006804e823b00344d0411b801a1af208ac00d122503be00689468197003440940b3801a265a054c00d124d02560068a2a80f70034450406b801a1c42031c00d0f710176006879c809300343e0403d89a60042017c5270626012200ac7250e3d00362d58d17005e1d1c03d800d007a017403180a9002a1a84339806b01960472035c09502b601ac292828e812b018c00a86a10ce6017401e8809012901ae0ad806b0aee29a401e406b80c601ac01e811b07fa356a035c03d001a03bc08e80b300d600f400680ef023a00543508673015210f41818d2d150e05d42ef879881df005435086730152017401e80cb82de1234183809588060042035c05d015200543508673091a00f4183801107fa34cc15d403d80c6344c2d5873f015200543508673007a05bc079805d8bbe0034231403d802a1a8432886e7002200f40658054807b056c006811d05a604b2006c15b00c602a404a8241007a16e4165806b1a26045400680ef00b901ae0ad843b007b274c0b185d3007a056c03584310b6e14ac0f085df189e03d2035c063002a1a8432886e7002229142c780950c3e19cc34f80a9045233c4051806b08de34b42ef868306060ebc6dc804280d7018c00a86a10dce00443288a450b56177c02183ff0d1d00f604a8063002a1a84332862f0c3e1a7c0ad8055007a01ac0b0815f08de174c39e80ed18ee05046764161807a05842e9809500c60054350861f07de338c0ba87c882c7177c09f416180c60054350861f012a00f467181750ca21b9c00880550dc61fd201ec03d0bba0ffc302403d80c6005435086510dce004402a86e30079032e3718e18812b33940ad80630a56032c31880950d95032e03180a9002a1a84339815b19ca0b3c424816f1a66046c50280a30196005435086510a560c3c02a8c8713dd057e2c783b482b7018c00a86a10ce602a42ef85d3102a264469a879e82b335643744157860a00420aac43901f234620a9c4f3055d054629180f4829f364c02a412d8a4a04b20a4c01d1a2d051e6138c2508262f220a1c177049904fe2fc840b027d01ae6718cf102de01aa09fc87912c5046e00380628003000408d4135800208fa098c001099d04be000838a825b000418f412b8002071208fc00109dd045600085f4821f00040a8410780022e1a07fc001023d03f600088f881f7000435340f98002272a07bc00114c503d600085cc8197100406540c98002032202ec5ab0e3201746fa40f188620152077c5251375037e000838681a314bc2668674810f000433440818746004202ac055083e04fa012c1970049019e184801080ab176407c401d803a000644680010b82153c35185850b060d542598510807703d446c402b8bb2010a002c9e7014e1cc2000c005005603ec00885850b06059c00084f50dc9001607d882b000a131c01d80fb1056159c2b1806700aa27d453380091895019e00280fb10563472002c03b01f620ac2c28583000a14440858a67010e00fe02680090679001607d8585000a160c28a80011c2e16142c4818d0076160c07e4005807603ec2c285670ac6160c2c484cb000a299c0b384f5000206341518a54800b021c02680090009) (q (ReplayFast.packedGroup 6 0x940b7804713fd009609f8025018900ee6d780071aea05f456b8047014100c601c80050056001c0d2801f006235d401d80a70ed500ee36f86da8063007c4e98007011200c46ba803b02fa019c0428c290eee06b2044c007099a00c46ba803b15ae019c05380890db61bc437d865d0b2a1f3a018c197018600c2002c08d00ee00ac03484cd00da274c00281bb006e027c6ba80a1814223a430089f88143053430080fa813f011c6ba4037800e2b5a00ac007011a227a002c02b011a06ec015808d00ee01a40368007110e00ac00a803702d6001200ac02b13a6027c6ba8067014e005438786f70cb2189c0ed409f82d6147c053859080a30144021409380be1e543b0828b0ef5009e0038097001a0204013809312ea0a0c1098c16813332f434c8388812f017c04a805280bb017409f409582d60a0a049c1570a3d024629185270a1d000649e8000811b194c000408b835e0002043c8110001020e2d8800080f7168400040778b3a000203ac4fb000101b6281800080d713fc00040698b6a0002032c2a50001017602f80170249014602f801700a1008e015802280b3101c00040578bca008600080a50042286c02b816d0fad015e00084050002013c56b8643014a008450d851f00ce015c3eb8175011e1cb404389c901e619e433d86570c4e09142af83cc80af02940278ad70c0a1f5c000802114360504512405186521dca027c001054e001a026c6f702121cda025cbed02f22ce2023c05f00ce022a01bc0bd0a3d00ce4d88c72805b06345f68bd308ee309a013c00d010220b200ec16b01021eca008cd470001001e000802b004e004400385d700be02fa008c00700be00ac64640078002103400080470b3a001c25d85b4800f00044e980470ca600740088007003e00b460f804b006e00ca016c01d002200b2025c0010ca60a0c0088007168e05c46108129155e330421a40478002004400e8007168e0fec2418179183d007600e82e0805b001c0bc8b4680230004008802b004f01d405240118002004450f8001002200840138da9044201941788c5a804f00b40808011009601340138047034a017c00f81a70362125c0bc8c16808f017c023404d8002008402f80d90a12353c1108047808e06ca025c001081a001a024ca1f0001011e0ca80991bb2068c2e48828804f00440138c5b01b203846a68321008d009e0008011004200b4080805f044202340138b42808f00040088021005a00ac023806880230004016802b002202ac32980a4808f00340b582dc802300041fd8001007200b40868101080a071c2cc846d02da1d4c03383b1079a195433b86390cfe122400881ab030100e62068000805b0004206801c804f085410988d6800f001c1538000800f00046b9800705a2009c05880d7156e03340914007803a00e455b804d005a095404f80010072013401680e3081635cc00e800705c2012416f403980020fec00080390816011a024c01d000e0404376805f0141011e0008079030e0cfa01cc00101ba37a400085bb04aa2adc2da80790b3a0cfa015c40b0001007600082a7000200ac2dd8001045e0b24128838d007200ac00380b71892011c2ce833f067a120c68e807905ca004c15f8ab700ee1aa40488c6b0366025c2a880e103f20a0c02881b70eaa05ec00e40478b7203dc09889eb01261eda015c001059208bc2dc80070b6616c4128838d00720fec056812b02ba0afa00ec05f000e012a00dcad70bae17644b888c1015e1e4a00cc0410149000668b83ff0001002e1d885950d05000668c801d003600646458d170e7e1764015800b10ca19643c58627008e2494000811f02c201ec0a140479a2e002c3c58a2d0105007600d8019008602cc6f6801d022a274c0ad8d1707621654005878b0056193c583846f19a100ae4e98c7302b50076021800113a604fc1d880cb003237b400d8d1700161e2c08f8177009e2a1402383d080371cfc68b800b0f16102403340198032000405d8d170e7e00744928cd1003605640b482048037345c005878b08de006c09689d302b60ec404182cf0a4a0d9401583591bfe0ab434486551ba205b43428723039900ae1b28d1700161e2c18589d302b60ec429285bd0872384c076811b0a5a18fc09d401d8176006439f801b025a345c4e9815b000202cc08a8cd10b2a002c3c58525003a0d641568158803b05a422680488037345c005878b13a6056c1d880010322049c0ac8cb919a2384c237801b016604542ca844d01da31fc56082a11195006e65c8159124a03b417380e71581006600c801b02c2020c2ec8d170426002c0b2878b00da249466883c901a2064a00dc18500ba032c00c817300360454668801d00ae345c2918c5118a60c0c1b181111a1d0076065805d02e6010c00c801b022a07440f686150c2618ec33e8b5f1a1e34c40b383db00cd006e05a80198106007400d81050f1600ac04a80ef019601ac185805902e6274c0ad8595076202a400c82c9045e33440af846f1ba6028c338826d071a1a0c0c78c6d026e32c40ff8cfb11962dc41318b56815305cc02c811519a2074409c40958bb2006e00e808314e6182400d805919ba02cc10985e5012a002c3c5806d02c60acc44086150ab62c6a00ec08313c60b44075801d003602cc5398cdd0152084c082878b00da078c668401d820a1cfc3c589e3022e) (ReplayFast.packedGroup 5 0xac00289d3000600e400c8001002e0ba4008807b003a033c19f804502520cf409886e119f2012c04d8277003e002428780070a960054010812f035604cc5994021924200e400180170c5617440114007800600e44908017000e20e42a781a70a4a18ac0164009800608d40048079124200e40208341005e33040e18071004900760018019002e0ba400e800305c6022a00ec0030072006400b82e900f6007200cc039000601ec00c85b9003b08d409840198006034c03d82e3050215e404540158006005c174807b026208d467c83eb031200a40788aa100c1004600c8039000e11ac19e40038072004c046800307ce0042009c02b0149004619e8013018d003e02a8086800b02340524003801e01dc00a8011001e0234002802b00420124490851f13a6001c56b8027000600c404089c3127e234400e89c4806323b44ba8a19003a27ea013c00700a608840c6805b004e2f9406a8974800710fc169847b0a56000c07a4027800e014c110818d00b61d245f240218f261764010401d80ce276c0ed40118bca004200ac06d00d10046008892100850046007808d005600540dd80390022274c09f808d099a01d42f0897f00ce05d40194015802a003e01c802b1b5e00ac018801d0082001c007846b007d003e0158031003a010400789210649003e0158005004e00c400e800f034a069c0d680830a96027400f8003006e337c043803b007f274c19e403b80aa33e465e8007026a03dc02581ab03920af405c4037800e01f467780fc803b003c00e814a806300ac01b803b00620f6201bc005087e0dec0158027001e000c00385410082148c0a88087019206340d2803719be026201bc2e1000600140d38101182a2fac10d8b7d01fe00da01dc0950063001401381a5006100de09080e8806310fc0018107044206cc0d3850f0122125c427400f800e003a013c03913a600fc03c833e803b009c018801d02d6036c4e34031850627440cb88d2804f00340408119050500960038097004e01fc40e816b1045001649080050092001402080311aea001c4e9802b004a017c0d2801f0206046401b80dd01c601340538b8f028a04fc30088c8806f274c0158039007600dc074403b800e00ea018c9d3000a00e40038049006200ee4f0833c80630014012805f005600e4018804913a605ac01b80e90216347401082e50e5d00de3b2833e806300140248025005600e402f8007034a007c0b58ad70a3e029c36d4025800a010412f40058056001c002805f00a60144049803913a6019c02e8c730762193c32d86470506023401181130721001601580050072274c0188daf0076147c01b8601018a))) (q (ReplayFast.packedGroup 4 0x40ba804300ce05b400a8915121e2ef40028020800f24840ba8043099a01ac036806700321c3c06f80151221000e00d8007002e006c000800901be000c0b6801e8007000c4c54007802e262c00680038bae01644b840018012006c0008e271242004c02180230f321b5423780a7000e283c1148003086e1e0c07c87428003002400d8e2701be000401187990f0611bc11480070146007466d8742800f2484021800713a6002a007c5410025002601c802b00110036490804300ce005c71387970e1605b400c40098036004c004800d13310026490804300ce005c7138971127e01ac4b9800900221494383854d0f26003c297816d070100464908043014e01cc3c94009924225cc00080431c4e202c0bb800900220fdc051801d0e0e053c302401b930600ac4a94017802e009c0158954802f00940028017003623342f2802b00dd006e251802b0035002e09f800b0c39005e01c8e270052005c4e9817e802f019c01e846d004605d400b40299c4e089c0c140278082004a007c159001d00964908d74804300ac56b80390bb2228c3b788c702da050200bc4bf002d000e0018062803f000c087401d800600d200cc003011d005e00183ce802b000c3ab401180061842004c0030181001e001824680030394000400580ca0002001c2890003) (q (ReplayFast.packedGroup 1 0x6c004800f000205d400180070026001401c806702da0064386846f0282343c1fb86fd0ce203c433e80f90e8a181a002c0391242002400d80df1c4e) (ReplayFast.packedGroup 0 0x1c804f004e00ac00085d900ad00064908e270086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20652 : (runProg 6 (evenMask 217) (s20652,get4 s20652 0) p20652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h15 h40 h64 h76 h84 h87 h96 h99 h104 h108 h117 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s20652 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5222 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1116,Z5809,Z1116,Z1116⟩,⟨(R u108 Z2282 108),Z7591,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3425⟩,⟨⟨(R u71 Z362 71),Z5397,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1390,Z6090,Z1390,Z1390⟩,Z2563,Z3791⟩,⟨⟨(R Z651 u79 79),(R Z5510 u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1704 65),Z6462,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2698,(R Z4980 u96 96)⟩,⟨⟨Z899,(R Z5641 u96 96),Z899,Z899⟩,⟨Z1931,Z6995,Z1931,Z1931⟩,(R u121 Z2964 121),(R (R Z5101 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5264 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R Z5847 u117 117),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2336,Z7739,Z2336,Z2336⟩,Z3566⟩,⟨⟨(R u65 Z431 65),(R Z5417 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u76 Z1423 76),Z6176,(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2612,Z3859⟩,⟨⟨Z695,(R Z5580 u127 127),Z695,Z695⟩,⟨Z1757,Z6606,Z1757,Z1757⟩,(R u126 Z2809 126),Z5019⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5671 u127 127),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u40 Z2041 40),Z7173,(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u121 Z3048 121),(R Z5127 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),Z5321,(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨Z1288,(R Z5868 u127 127),Z1288,Z1288⟩,Z2396,Z3674⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5436 u96 96),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1496,Z6256,Z1496,Z1496⟩,(R u99 Z2655 99),(R Z4448 u96 96)⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R Z5602 u96 96),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6816,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,Z2878,(R Z5056 u127 127)⟩,⟨⟨Z985,(R Z5716 u127 127),Z985,Z985⟩,⟨(R u121 Z2123 121),Z7307,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3204 126),(R Z5155 u84 84)⟩⟩,⟨⟨⟨Z286,Z5356,Z286,Z286⟩,⟨Z1349,Z5998,Z1349,Z1349⟩,(R u40 Z2463 40),Z3722⟩,⟨⟨(R u76 Z589 76),Z5479,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z6368,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,Z2676,(R Z4924 u96 96)⟩,⟨⟨(R u65 Z847 65),(R Z5622 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1864 108),Z6932,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5082 u84 84)⟩,⟨⟨Z1076,Z5768,Z1076,Z1076⟩,⟨(R u108 (R u99 Z2220 99) 108),Z7504,(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,(R u64 (R u62 Z3278 62) 64),(R Z5184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5239 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1125,(R Z5822 u127 127),Z1125,Z1125⟩,⟨(R u108 (R u76 Z2286 76) 108),Z7603,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3458⟩,⟨⟨(R u71 Z368 71),Z5401,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1394,Z6110,Z1394,Z1394⟩,(R Z2584 u58 58),Z3805⟩,⟨⟨Z657,(R Z5514 u96 96),Z657,Z657⟩,⟨Z1726,Z6534,Z1726,Z1726⟩,Z2706,(R Z4985 u96 96)⟩,⟨⟨Z910,(R Z5645 u96 96),Z910,Z910⟩,⟨(R Z1971 u104 104),Z7058,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z5115 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5276 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1242 57),(R Z5851 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2346,Z7746,Z2346,Z2346⟩,Z3572⟩,⟨⟨(R Z461 u12 12),Z5422,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1442 u84 84) u96 96),Z6194,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,(R Z2637 u35 35),Z3866⟩,⟨⟨Z702,(R Z5587 u96 96),Z702,Z702⟩,⟨Z1761,Z6668,Z1761,Z1761⟩,(R u126 Z2816 126),Z5037⟩,⟨⟨Z972,Z5693,Z972,Z972⟩,⟨(R u40 (R (R Z2053 u8 8) u39 39) 40),Z7205,(R u40 (R (R Z2053 u8 8) u39 39) 40),(R u40 (R (R Z2053 u8 8) u39 39) 40)⟩,(R Z3069 u127 127),(R Z5133 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),(R Z5341 u96 96),(R (R (R Z166 u3 3) u8 8) u12 12),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨(R Z1312 u58 58),(R Z5872 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R u15 Z2405 15),Z3690⟩,⟨⟨(R u76 Z573 76),(R Z5440 u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1533 126),Z6298,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u99 Z2659 99),Z4668⟩,⟨⟨(R u76 Z797 76),(R (R Z5607 u96 96) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1834,Z6840,Z1834,Z1834⟩,Z2911,(R Z5066 u84 84)⟩,⟨⟨Z989,(R Z5737 u127 127),Z989,Z989⟩,⟨Z2131,Z7354,Z2131,Z2131⟩,(R u126 Z3208 126),(R (R Z5164 u84 84) u127 127)⟩⟩,⟨⟨⟨Z292,(R Z5372 u127 127),Z292,Z292⟩,⟨Z1368,Z6028,Z1368,Z1368⟩,(R (R Z2504 u104 104) u128 128),Z3738⟩,⟨⟨(R u76 Z593 76),Z5488,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1612,Z6398,Z1612,Z1612⟩,Z2680,Z4950⟩,⟨⟨(R u65 Z854 65),(R Z5629 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1894 u5 5) u39 39),Z6949,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R u121 Z2952 121),(R Z5086 u84 84)⟩,⟨⟨Z1088,Z5777,Z1088,Z1088⟩,⟨(R u99 Z2230 99),Z7520,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3351,(R (R (R Z5189 u84 84) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5243 u96 96) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,(R (R Z5834 u117 117) u127 127),Z1182,Z1182⟩,⟨Z2295,Z7650,Z2295,Z2295⟩,Z3517⟩,⟨⟨(R u65 Z415 65),(R Z5407 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1399,Z6134,Z1399,Z1399⟩,Z2590,Z3823⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5518 u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1741,Z6548,Z1741,Z1741⟩,(R Z2716 u84 84),(R Z4989 u96 96)⟩,⟨⟨(R Z914 u84 84),(R (R (R Z5649 u96 96) u117 117) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1975,Z7073,Z1975,Z1975⟩,(R u57 Z3022 57),(R (R Z5119 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5301,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1270 121),(R Z5858 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2382 126),Z7768,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3593⟩,⟨⟨(R u76 Z478 76),Z5426,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6212,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2644,(R Z4128 u84 84)⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R Z5592 u96 96),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨(R u99 Z1797 99),Z6769,(R u99 Z1797 99),(R u99 Z1797 99)⟩,Z2826,Z5044⟩,⟨⟨Z976,(R Z5697 u127 127),Z976,Z976⟩,⟨(R u57 Z2086 57),Z7246,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u108 Z3105 108),(R Z5138 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5345 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1336,Z5970,Z1336,Z1336⟩,Z2429,Z3708⟩,⟨⟨(R u76 Z580 76),Z5457,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1545 126),Z6318,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2668,(R Z4732 u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z5612 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1847 99),Z6887,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R (R Z2929 u104 104) u128 128),(R Z5073 u84 84)⟩,⟨⟨Z1032,Z5744,Z1032,Z1032⟩,⟨(R (R Z2161 u46 46) u58 58),Z7442,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3231,(R Z5173 u84 84)⟩⟩,⟨⟨⟨Z296,Z5380,Z296,Z296⟩,⟨Z1374,Z6046,Z1374,Z1374⟩,(R u57 Z2518 57),Z3775⟩,⟨⟨Z631,(R Z5493 u127 127),Z631,Z631⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6416,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2684,Z4957⟩,⟨⟨Z875,(R Z5633 u96 96),Z875,Z875⟩,⟨Z1908,Z6963,Z1908,Z1908⟩,(R u121 Z2956 121),(R Z5091 u84 84)⟩,⟨⟨Z1103,(R Z5787 u127 127),Z1103,Z1103⟩,⟨(R u108 Z2273 108),Z7540,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3357,(R Z5195 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5258,Z35,Z35⟩,⟨Z1200,Z5840,Z1200,Z1200⟩,⟨(R (R Z2320 u46 46) u61 61),Z7695,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3534⟩,⟨⟨(R u65 Z424 65),(R Z5413 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1407,Z6158,Z1407,Z1407⟩,Z2607,Z3837⟩,⟨⟨Z686,(R Z5558 u127 127),Z686,Z686⟩,⟨Z1751,Z6580,Z1751,Z1751⟩,(R (R Z2740 u54 54) u61 61),Z5000⟩,⟨⟨(R (R Z938 u3 3) u23 23),Z5654,(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R u71 Z2019 71),Z7097,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3032 57),(R (R (R Z5123 u84 84) u96 96) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5310,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1277 121),(R Z5862 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2390 126),Z3656⟩,⟨⟨Z485,(R Z5432 u96 96),Z485,Z485⟩,⟨Z1481,Z6234,Z1481,Z1481⟩,Z2648,Z4248⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R (R Z5597 u96 96) u127 127),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6796,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,Z2857,(R Z5050 u127 127)⟩,⟨⟨Z980,Z5705,Z980,Z980⟩,⟨(R u121 Z2115 121),Z7292,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u121 Z3157 121) 126),(R Z5146 u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5349 u96 96),Z267,Z267⟩,⟨Z1340,Z5990,Z1340,Z1340⟩,(R (R Z2451 u79 79) u127 127),Z3715⟩,⟨⟨(R u76 Z584 76),Z5467,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1554,Z6354,Z1554,Z1554⟩,Z2672,(R Z4911 u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R Z5616 u96 96) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1854 99),Z6915,(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u57 Z2941 57),(R Z5078 u84 84)⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R Z5752 u127 127),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2189,Z7490,Z2189,Z2189⟩,(R u64 (R u62 Z3268 62) 64),(R Z5178 u84 84)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5388,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1384,Z6062,Z1384,Z1384⟩,(R u121 Z2547 121),Z3782⟩,⟨⟨(R Z646 u79 79),(R Z5504 u117 117),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6438,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2693,Z4964⟩,⟨⟨Z885,(R (R Z5637 u96 96) u127 127),Z885,Z885⟩,⟨(R Z1923 u117 117),Z6982,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 Z2960 121),(R Z5095 u84 84)⟩,⟨⟨Z1109,Z5796,Z1109,Z1109⟩,⟨(R u108 (R u76 Z2277 76) 108),Z7578,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3375,(R Z5207 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5234 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1119,(R Z5810 u127 127),Z1119,Z1119⟩,⟨(R u108 (R u76 Z2283 76) 108),Z7594,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z3446⟩,⟨⟨(R u71 Z363 71),Z5398,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1391,Z6094,Z1391,Z1391⟩,Z2576,Z3799⟩,⟨⟨Z652,(R Z5511 u96 96),Z652,Z652⟩,⟨Z1712,Z6472,Z1712,Z1712⟩,Z2700,(R Z4981 u96 96)⟩,⟨⟨Z907,(R (R Z5642 u96 96) u127 127),Z907,Z907⟩,⟨(R u40 Z1937 40),Z6999,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5102 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5265,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R Z5848 u117 117),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨Z2342,Z7740,Z2342,Z2342⟩,Z3568⟩,⟨⟨Z440,(R Z5418 u96 96),Z440,Z440⟩,⟨Z1424,Z6182,Z1424,Z1424⟩,Z2613,Z3861⟩,⟨⟨Z699,(R (R Z5583 u117 117) u127 127),Z699,Z699⟩,⟨Z1758,Z6622,Z1758,Z1758⟩,(R u126 Z2812 126),(R Z5020 u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5679 u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u40 Z2042 40),Z7179,(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u121 Z3058 121),(R Z5128 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z5324,(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1302,(R Z5869 u117 117),Z1302,Z1302⟩,Z2401,Z3675⟩,⟨⟨(R u76 Z522 76),(R Z5437 u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1497,Z6260,Z1497,Z1497⟩,(R u99 Z2656 99),(R (R Z4456 u96 96) u117 117)⟩,⟨⟨Z758,(R Z5603 u96 96),Z758,Z758⟩,⟨Z1818,Z6829,Z1818,Z1818⟩,(R u40 Z2884 40),(R (R Z5060 u84 84) u96 96)⟩,⟨⟨Z986,Z5718,Z986,Z986⟩,⟨(R u121 Z2125 121),Z7310,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3205 126),(R (R Z5156 u84 84) u127 127)⟩⟩,⟨⟨⟨Z288,Z5361,Z288,Z288⟩,⟨Z1355,Z6008,Z1355,Z1355⟩,(R u64 (R u40 Z2474 40) 64),Z3733⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5480 u127 127),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),Z6370,(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127)⟩,Z2677,(R Z4936 u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z5623 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z6936,Z1871,Z1871⟩,(R u121 Z2949 121),(R Z5083 u84 84)⟩,⟨⟨Z1077,Z5772,Z1077,Z1077⟩,⟨(R u108 Z2222 108),Z7510,(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u64 (R u62 Z3279 62) 64),(R Z5185 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5240 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1126,(R Z5827 u127 127),Z1126,Z1126⟩,⟨(R u108 (R u76 Z2287 76) 108),Z7633,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3489⟩,⟨⟨(R Z386 u104 104),(R Z5402 u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1395,Z6114,Z1395,Z1395⟩,(R (R Z2585 u54 54) u58 58),Z3806⟩,⟨⟨Z663,(R Z5515 u96 96),Z663,Z663⟩,⟨Z1729,Z6536,Z1729,Z1729⟩,Z2709,(R Z4986 u96 96)⟩,⟨⟨(R Z911 u84 84),(R (R Z5646 u96 96) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1972 u104 104),Z7059,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u57 Z3019 57),(R (R Z5116 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5292,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1248 57),(R Z5852 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2347,Z7747,Z2347,Z2347⟩,Z3585⟩,⟨⟨(R Z464 u12 12),Z5423,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1447,Z6196,Z1447,Z1447⟩,Z2640,Z3868⟩,⟨⟨Z703,(R Z5588 u96 96),Z703,Z703⟩,⟨Z1762,Z6702,Z1762,Z1762⟩,(R u126 Z2818 126),Z5039⟩,⟨⟨Z973,(R Z5694 u117 117),Z973,Z973⟩,⟨(R u40 (R (R Z2054 u8 8) u39 39) 40),Z7213,(R u40 (R (R Z2054 u8 8) u39 39) 40),(R u40 (R (R Z2054 u8 8) u39 39) 40)⟩,Z3071,(R Z5135 u84 84)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5342 u96 96),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5962,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2407,Z3691⟩,⟨⟨(R u76 Z574 76),(R Z5441 u96 96),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u126 Z1535 126),Z6310,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2661,(R Z4672 u127 127)⟩,⟨⟨Z799,(R Z5608 u96 96),Z799,Z799⟩,⟨(R u40 Z1837 40),Z6842,(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2917,(R Z5067 u84 84)⟩,⟨⟨Z990,(R Z5739 u117 117),Z990,Z990⟩,⟨Z2136,Z7401,Z2136,Z2136⟩,(R u126 Z3209 126),(R Z5170 u84 84)⟩⟩,⟨⟨⟨Z293,Z5375,Z293,Z293⟩,⟨Z1369,Z6030,Z1369,Z1369⟩,Z2507,Z3739⟩,⟨⟨Z599,Z5489,Z599,Z599⟩,⟨(R u64 Z1625 64),Z6404,(R u64 Z1625 64),(R u64 Z1625 64)⟩,Z2681,(R Z4951 u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z5630 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1898,Z6951,Z1898,Z1898⟩,(R u121 Z2953 121),(R (R Z5087 u84 84) u127 127)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5778 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u99 Z2233 99),Z7522,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3352,(R Z5190 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5245 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1193,(R Z5836 u127 127),Z1193,Z1193⟩,⟨Z2310,Z7665,Z2310,Z2310⟩,Z3527⟩,⟨⟨(R u65 Z418 65),Z5409,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1401,Z6136,Z1401,Z1401⟩,Z2596,Z3830⟩,⟨⟨Z679,(R Z5519 u96 96),Z679,Z679⟩,⟨Z1744,Z6558,Z1744,Z1744⟩,(R Z2717 u84 84),(R (R Z4990 u96 96) u127 127)⟩,⟨⟨(R Z916 u84 84),(R Z5650 u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1976 u104 104),Z7080,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u57 Z3029 57),(R (R Z5120 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5302 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1271 121),(R (R Z5859 u117 117) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2384 126),Z7806,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3613⟩,⟨⟨(R u76 Z479 76),(R Z5427 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6224,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u99 Z2645 99),(R (R Z4140 u84 84) u96 96)⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R Z5593 u96 96),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨(R u99 Z1799 99),Z6783,(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2827,Z5045⟩,⟨⟨Z977,Z5699,Z977,Z977⟩,⟨(R u57 Z2089 57),Z7255,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u108 Z3117 108),(R Z5141 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5346 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1337,Z5972,Z1337,Z1337⟩,Z2438,Z3710⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z5461,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u126 Z1546 126),Z6326,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2669,(R Z4905 u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z5613 u96 96) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1848 99),Z6891,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R (R Z2930 u104 104) u128 128),(R (R Z5075 u84 84) u96 96)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5748 u117 117),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7445,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u64 (R u62 Z3265 62) 64),(R Z5175 u84 84)⟩⟩,⟨⟨⟨Z297,(R Z5381 u127 127),Z297,Z297⟩,⟨Z1378,Z6048,Z1378,Z1378⟩,(R u121 Z2535 121),Z3776⟩,⟨⟨Z632,Z5494,Z632,Z632⟩,⟨(R u65 Z1692 65),Z6418,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2685,Z4959⟩,⟨⟨Z877,(R (R Z5634 u96 96) u117 117),Z877,Z877⟩,⟨Z1919,Z6972,Z1919,Z1919⟩,(R u121 Z2957 121),(R Z5092 u84 84)⟩,⟨⟨Z1104,(R Z5788 u127 127),Z1104,Z1104⟩,⟨(R u108 Z2274 108),Z7554,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3359,Z5198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5259,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1205 u8 8) u23 23),(R Z5842 u127 127),(R (R Z1205 u8 8) u23 23),(R (R Z1205 u8 8) u23 23)⟩,⟨Z2326,Z7721,Z2326,Z2326⟩,Z3546⟩,⟨⟨(R u65 Z427 65),(R (R Z5414 u117 117) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1409,Z6170,Z1409,Z1409⟩,Z2608,Z3840⟩,⟨⟨Z687,(R Z5565 u127 127),Z687,Z687⟩,⟨Z1752,Z6592,Z1752,Z1752⟩,(R (R Z2741 u54 54) u61 61),Z5010⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z5661,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z7128,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u57 Z3034 57),(R (R Z5124 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5312 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1279 121),(R Z5864 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u126 Z2391 126),Z3661⟩,⟨⟨Z486,(R Z5433 u96 96),Z486,Z486⟩,⟨Z1487,Z6236,Z1487,Z1487⟩,(R u99 Z2649 99),(R Z4264 u96 96)⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R Z5598 u96 96),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6804,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z5052 u117 117)⟩,⟨⟨Z981,(R Z5706 u127 127),Z981,Z981⟩,⟨(R u121 Z2117 121),Z7293,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3197 126),(R (R Z5147 u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5350 u96 96),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1341,Z5992,Z1341,Z1341⟩,(R (R Z2452 u79 79) u127 127),Z3716⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5472 u127 127),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1557,Z6356,Z1557,Z1557⟩,Z2673,(R Z4914 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z5618 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1858 108),Z6918,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u57 Z2945 57),(R Z5079 u84 84)⟩,⟨⟨(R (R Z1073 u87 87) u117 117),Z5759,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R (R Z2210 u35 35) u44 44),Z7491,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,(R u64 (R u62 Z3275 62) 64),(R Z5180 u84 84)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5393 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1385,Z6068,Z1385,Z1385⟩,(R u121 Z2548 121),Z3783⟩,⟨⟨(R Z647 u79 79),(R (R Z5505 u117 117) u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6448,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,Z2694,(R Z4965 u127 127)⟩,⟨⟨Z887,(R Z5638 u96 96),Z887,Z887⟩,⟨Z1924,Z6990,Z1924,Z1924⟩,(R u121 Z2961 121),(R Z5096 u84 84)⟩,⟨⟨Z1110,Z5799,Z1110,Z1110⟩,⟨(R u108 (R u76 Z2278 76) 108),Z7586,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3376,Z5208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5236 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1123,(R Z5815 u127 127),Z1123,Z1123⟩,⟨(R u108 (R u76 Z2284 76) 108),Z7595,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3454⟩,⟨⟨(R u71 Z365 71),(R Z5399 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1392,Z6102,Z1392,Z1392⟩,(R (R Z2581 u54 54) u58 58),Z3801⟩,⟨⟨Z653,(R Z5512 u96 96),Z653,Z653⟩,⟨Z1723,Z6500,Z1723,Z1723⟩,Z2703,(R Z4982 u96 96)⟩,⟨⟨Z908,(R (R Z5643 u96 96) u117 117),Z908,Z908⟩,⟨(R (R Z1949 u46 46) u54 54),Z7013,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 (R u121 Z2996 121) 126),(R Z5113 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5266,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1235,(R (R Z5849 u117 117) u127 127),Z1235,Z1235⟩,⟨Z2344,Z7742,Z2344,Z2344⟩,Z3569⟩,⟨⟨Z450,Z5420,Z450,Z450⟩,⟨(R u76 Z1430 76),Z6184,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R Z2634 u35 35),Z3862⟩,⟨⟨Z700,(R Z5585 u127 127),Z700,Z700⟩,⟨Z1759,Z6626,Z1759,Z1759⟩,(R u126 Z2813 126),Z5026⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5686 u127 127),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u40 Z2047 40),Z7193,(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u121 Z3059 121),(R Z5131 u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z5325,(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5870 u117 117) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2402,Z3677⟩,⟨⟨(R u76 Z529 76),(R Z5438 u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1498,Z6284,Z1498,Z1498⟩,Z2657,(R Z4464 u96 96)⟩,⟨⟨Z774,(R (R Z5604 u96 96) u117 117),Z774,Z774⟩,⟨(R u40 Z1830 40),Z6837,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u40 Z2888 40),(R Z5061 u84 84)⟩,⟨⟨Z987,Z5732,Z987,Z987⟩,⟨(R u121 Z2126 121),Z7318,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3206 126),(R Z5158 u84 84)⟩⟩,⟨⟨⟨Z289,Z5363,Z289,Z289⟩,⟨Z1358,Z6018,Z1358,Z1358⟩,(R u108 Z2487 108),Z3735⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5484 u117 117),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),Z6378,(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127)⟩,Z2678,(R Z4939 u96 96)⟩,⟨⟨(R u65 Z851 65),(R (R Z5624 u96 96) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z6937,Z1879,Z1879⟩,(R u121 Z2950 121),(R (R Z5084 u84 84) u117 117)⟩,⟨⟨Z1079,(R Z5773 u127 127),Z1079,Z1079⟩,⟨(R u108 (R u99 Z2223 99) 108),Z7512,(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,(R u64 (R u62 Z3280 62) 64),(R (R Z5186 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5241 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1127,(R Z5831 u127 127),Z1127,Z1127⟩,⟨(R u108 (R u76 Z2288 76) 108),Z7634,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z3498⟩,⟨⟨(R u1 Z389 1),Z5405,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1396,Z6118,Z1396,Z1396⟩,(R (R Z2586 u54 54) u58 58),Z3808⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5516 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1735,Z6538,Z1735,Z1735⟩,(R Z2714 u84 84),(R (R Z4987 u96 96) u117 117)⟩,⟨⟨(R Z912 u84 84),(R (R Z5647 u96 96) u117 117),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1973 u104 104),Z7068,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 Z3020 57),(R (R Z5117 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5295,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1265 121),Z5854,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2377 126),Z7757,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3589⟩,⟨⟨(R u76 Z469 76),Z5424,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1464,Z6198,Z1464,Z1464⟩,(R u99 Z2642 99),Z3875⟩,⟨⟨Z704,(R Z5589 u96 96),Z704,Z704⟩,⟨Z1763,Z6734,Z1763,Z1763⟩,(R Z2821 u117 117),(R Z5041 u127 127)⟩,⟨⟨Z974,Z5695,Z974,Z974⟩,⟨(R u40 (R (R Z2055 u8 8) u39 39) 40),Z7217,(R u40 (R (R Z2055 u8 8) u39 39) 40),(R u40 (R (R Z2055 u8 8) u39 39) 40)⟩,(R u64 Z3089 64),(R Z5136 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z5343 u96 96),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5964,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2413,Z3696⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5442 u96 96) u127 127),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u126 Z1536 126),Z6314,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2666,Z4688⟩,⟨⟨(R u76 Z802 76),(R Z5610 u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1842 u35 35) u44 44),Z6845,(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,(R (R Z2925 u104 104) u128 128),(R Z5071 u84 84)⟩,⟨⟨Z992,Z5741,Z992,Z992⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7409,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R (R u126 Z3210 126) u128 128),(R (R Z5171 u84 84) u127 127)⟩⟩,⟨⟨⟨Z294,Z5376,Z294,Z294⟩,⟨Z1372,Z6034,Z1372,Z1372⟩,(R u57 Z2509 57),Z3756⟩,⟨⟨Z609,Z5491,Z609,Z609⟩,⟨Z1659,Z6410,Z1659,Z1659⟩,Z2682,Z4952⟩,⟨⟨Z859,(R (R Z5631 u96 96) u127 127),Z859,Z859⟩,⟨Z1899,Z6957,Z1899,Z1899⟩,(R u121 Z2954 121),(R Z5088 u84 84)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5782 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u108 Z2271 108),Z7523,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3353,(R (R Z5191 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5246 u96 96) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1195,(R Z5837 u127 127),Z1195,Z1195⟩,⟨(R (R Z2316 u46 46) u61 61),Z7688,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3530⟩,⟨⟨(R u65 Z421 65),Z5410,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1403,Z6138,Z1403,Z1403⟩,Z2599,Z3833⟩,⟨⟨Z680,(R (R Z5520 u96 96) u127 127),Z680,Z680⟩,⟨Z1746,Z6562,Z1746,Z1746⟩,(R Z2718 u84 84),(R Z4998 u117 117)⟩,⟨⟨Z917,(R (R Z5651 u96 96) u127 127),Z917,Z917⟩,⟨(R u99 (R u71 Z2016 71) 99),Z7082,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u57 Z3030 57),(R (R Z5121 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5308 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1274 121),Z5860,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2386 126),Z7817,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3620⟩,⟨⟨(R u76 Z480 76),Z5429,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1478,Z6226,Z1478,Z1478⟩,Z2646,(R Z4168 u84 84)⟩,⟨⟨(R u15 (R u7 Z714 7) 15),(R Z5595 u96 96),(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R u99 Z1805 99),Z6793,(R u99 Z1805 99),(R u99 Z1805 99)⟩,Z2830,(R Z5046 u127 127)⟩,⟨⟨Z978,Z5700,Z978,Z978⟩,⟨(R u57 Z2095 57),Z7263,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3119 u128 128),(R Z5142 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5347 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1338,Z5974,Z1338,Z1338⟩,(R Z2449 u79 79),Z3712⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z5462,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1547 u96 96),Z6328,(R Z1547 u96 96),(R Z1547 u96 96)⟩,Z2670,(R (R Z4908 u84 84) u96 96)⟩,⟨⟨(R u1 Z819 1),(R Z5614 u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u108 (R u99 Z1852 99) 108),Z6892,(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,(R u57 Z2939 57),(R Z5076 u84 84)⟩,⟨⟨Z1054,(R (R Z5749 u117 117) u127 127),Z1054,Z1054⟩,⟨Z2171,Z7451,Z2171,Z2171⟩,(R u64 (R u62 Z3266 62) 64),(R Z5176 u84 84)⟩⟩,⟨⟨⟨Z298,Z5383,Z298,Z298⟩,⟨Z1379,Z6050,Z1379,Z1379⟩,(R u121 Z2541 121),Z3778⟩,⟨⟨Z635,(R Z5498 u127 127),Z635,Z635⟩,⟨(R u65 Z1694 65),Z6426,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2686,Z4960⟩,⟨⟨Z879,(R Z5635 u96 96),Z879,Z879⟩,⟨(R Z1920 u117 117),Z6974,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2958 121),(R Z5093 u84 84)⟩,⟨⟨Z1105,Z5794,Z1105,Z1105⟩,⟨(R u108 (R u76 Z2275 76) 108),Z7555,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3372,Z5201⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5261,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1224,Z5844,Z1224,Z1224⟩,⟨Z2330,Z7732,Z2330,Z2330⟩,Z3563⟩,⟨⟨(R u65 Z428 65),Z5415,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1412,Z6172,Z1412,Z1412⟩,Z2610,Z3854⟩,⟨⟨Z692,(R Z5571 u127 127),Z692,Z692⟩,⟨Z1754,Z6596,Z1754,Z1754⟩,(R (R Z2743 u54 54) u61 61),(R Z5011 u127 127)⟩,⟨⟨Z958,(R Z5662 u127 127),Z958,Z958⟩,⟨(R u99 (R u71 Z2022 71) 99),Z7134,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u121 Z3046 121),(R (R Z5125 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5314 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1280 121),Z5866,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 Z2393 126),Z3663⟩,⟨⟨Z491,(R Z5434 u96 96),Z491,Z491⟩,⟨Z1490,Z6238,Z1490,Z1490⟩,(R u99 Z2651 99),Z4308⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R Z5600 u96 96),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6807,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R Z5053 u117 117) u127 127)⟩,⟨⟨Z982,(R Z5707 u127 127),Z982,Z982⟩,⟨(R u121 Z2119 121),Z7297,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3198 126),(R Z5150 u84 84)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R Z5351 u96 96) u127 127),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1346,Z5994,Z1346,Z1346⟩,(R (R Z2453 u79 79) u127 127),Z3718⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z5474,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1560,Z6360,Z1560,Z1560⟩,Z2674,(R Z4919 u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5619 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1859 108),Z6922,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z2946 57),(R Z5080 u84 84)⟩,⟨⟨(R Z1074 u117 117),Z5766,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z2213 u35 35) u44 44),Z7499,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,(R u64 (R u62 Z3276 62) 64),(R Z5181 u84 84)⟩⟩,⟨⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u79 79) u87 87),Z5395,(R (R (R u71 (R Z333 u67 67) 71) u79 79) u87 87),(R (R (R u71 (R Z333 u67 67) 71) u79 79) u87 87)⟩,⟨Z1388,Z6070,Z1388,Z1388⟩,(R Z2556 u117 117),Z3784⟩,⟨⟨(R Z649 u79 79),(R Z5507 u127 127),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6454,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,Z2695,(R Z4966 u96 96)⟩,⟨⟨Z895,(R (R Z5639 u96 96) u117 117),Z895,Z895⟩,⟨(R u40 Z1925 40),Z6992,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u121 Z2962 121),(R Z5097 u84 84)⟩,⟨⟨Z1113,(R Z5801 u127 127),Z1113,Z1113⟩,⟨(R u108 Z2279 108),Z7588,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3380,(R Z5209 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5237 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1124,(R Z5816 u127 127),Z1124,Z1124⟩,⟨(R u108 Z2285 108),Z7596,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3456⟩,⟨⟨(R u71 Z366 71),Z5400,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1393,Z6108,Z1393,Z1393⟩,(R (R Z2582 u54 54) u58 58),Z3803⟩,⟨⟨Z654,(R Z5513 u96 96),Z654,Z654⟩,⟨Z1724,Z6512,Z1724,Z1724⟩,Z2704,(R Z4984 u96 96)⟩,⟨⟨Z909,(R Z5644 u96 96),Z909,Z909⟩,⟨Z1957,Z7054,Z1957,Z1957⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5114 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5267 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1239 57),Z5850,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2345,Z7745,Z2345,Z2345⟩,Z3570⟩,⟨⟨Z459,Z5421,Z459,Z459⟩,⟨(R u76 Z1436 76),Z6188,(R u76 Z1436 76),(R u76 Z1436 76)⟩,Z2635,Z3864⟩,⟨⟨Z701,(R Z5586 u127 127),Z701,Z701⟩,⟨Z1760,Z6666,Z1760,Z1760⟩,(R u126 Z2815 126),Z5036⟩,⟨⟨Z971,(R Z5692 u127 127),Z971,Z971⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),Z7200,(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,(R u121 Z3060 121),(R Z5132 u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R Z5340 u96 96),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5871 u117 117) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2404,Z3679⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5439 u96 96) u117 117),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1499,Z6294,Z1499,Z1499⟩,(R u99 Z2658 99),(R (R Z4468 u96 96) u127 127)⟩,⟨⟨(R u76 Z795 76),(R Z5606 u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u40 Z1831 40),Z6839,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u40 Z2897 40),(R Z5063 u84 84)⟩,⟨⟨Z988,Z5733,Z988,Z988⟩,⟨(R u121 Z2128 121),Z7322,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3207 126),(R Z5163 u84 84)⟩⟩,⟨⟨⟨Z290,Z5371,Z290,Z290⟩,⟨Z1363,Z6022,Z1363,Z1363⟩,(R u108 Z2493 108),Z3737⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5487 u127 127),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1611,Z6390,Z1611,Z1611⟩,Z2679,Z4942⟩,⟨⟨(R u65 Z853 65),(R Z5625 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6944,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R u121 Z2951 121),(R Z5085 u84 84)⟩,⟨⟨Z1082,Z5776,Z1082,Z1082⟩,⟨(R u108 (R u99 Z2224 99) 108),Z7516,(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,Z3341,(R (R Z5188 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5242 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1128,(R Z5833 u117 117),Z1128,Z1128⟩,⟨(R u108 Z2289 108),Z7641,(R u108 Z2289 108),(R u108 Z2289 108)⟩,Z3512⟩,⟨⟨(R u1 Z392 1),Z5406,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1398,Z6122,Z1398,Z1398⟩,Z2589,Z3809⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5517 u96 96) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1739,Z6546,Z1739,Z1739⟩,(R Z2715 u84 84),(R Z4988 u96 96)⟩,⟨⟨(R Z913 u84 84),(R (R Z5648 u96 96) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1974 u104 104),Z7072,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u57 Z3021 57),(R (R Z5118 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5297 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1268 121),Z5855,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z2380 126),Z7766,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3591⟩,⟨⟨Z476,Z5425,Z476,Z476⟩,⟨(R (R Z1469 u30 30) u61 61),Z6200,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2643,Z3881⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R Z5591 u96 96),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨Z1764,Z6765,Z1764,Z1764⟩,Z2825,(R Z5043 u117 117)⟩,⟨⟨Z975,Z5696,Z975,Z975⟩,⟨Z2083,Z7225,Z2083,Z2083⟩,(R (R Z3095 u44 44) u58 58),(R (R Z5137 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5344 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1331,Z5968,Z1331,Z1331⟩,Z2428,Z3707⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5453 u127 127),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u126 Z1544 126),Z6316,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2667,(R Z4716 u117 117)⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5611 u96 96),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6846,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,(R (R Z2928 u104 104) u128 128),(R (R Z5072 u84 84) u127 127)⟩,⟨⟨Z1023,(R Z5742 u127 127),Z1023,Z1023⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7413,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u64 Z3219 64),(R Z5172 u84 84)⟩⟩,⟨⟨⟨Z295,(R Z5378 u117 117),Z295,Z295⟩,⟨Z1373,Z6042,Z1373,Z1373⟩,(R u57 Z2512 57),Z3763⟩,⟨⟨(R Z624 u5 5),Z5492,(R Z624 u5 5),(R Z624 u5 5)⟩,⟨(R u1 Z1666 1),Z6412,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2683,(R Z4953 u96 96)⟩,⟨⟨Z864,(R Z5632 u96 96),Z864,Z864⟩,⟨Z1902,Z6961,Z1902,Z1902⟩,(R u121 Z2955 121),(R (R Z5089 u84 84) u96 96)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R (R Z5785 u117 117) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z7529,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3355,(R (R Z5192 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5257 u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1197,(R Z5839 u117 117),Z1197,Z1197⟩,⟨(R (R Z2318 u46 46) u61 61),Z7689,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3531⟩,⟨⟨(R u65 Z422 65),(R Z5411 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1405,Z6146,Z1405,Z1405⟩,Z2602,Z3835⟩,⟨⟨Z683,(R Z5550 u127 127),Z683,Z683⟩,⟨Z1750,Z6566,Z1750,Z1750⟩,Z2735,Z4999⟩,⟨⟨Z926,(R (R Z5652 u96 96) u127 127),Z926,Z926⟩,⟨(R u71 Z2018 71),Z7085,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3031 57),(R (R Z5122 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5309 u117 117) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1276 121),(R Z5861 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2388 126),Z3633⟩,⟨⟨(R u76 Z482 76),(R Z5431 u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1479,Z6232,Z1479,Z1479⟩,(R u99 Z2647 99),(R Z4184 u84 84)⟩,⟨⟨(R u15 (R u7 Z716 7) 15),(R Z5596 u96 96),(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R u99 Z1808 99),Z6795,(R u99 Z1808 99),(R u99 Z1808 99)⟩,Z2836,Z5048⟩,⟨⟨Z979,(R Z5701 u127 127),Z979,Z979⟩,⟨(R u121 Z2112 121),Z7270,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 (R u121 Z3156 121) 126),(R Z5145 u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z5348 u96 96) u117 117),Z247,Z247⟩,⟨Z1339,Z5984,Z1339,Z1339⟩,(R (R Z2450 u79 79) u127 127),Z3713⟩,⟨⟨(R u76 Z583 76),(R Z5463 u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1553,Z6342,Z1553,Z1553⟩,Z2671,(R Z4909 u84 84)⟩,⟨⟨(R u1 Z821 1),(R Z5615 u96 96),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u108 (R u99 Z1853 99) 108),Z6909,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,(R u57 Z2940 57),(R Z5077 u84 84)⟩,⟨⟨(R Z1070 u87 87),(R Z5751 u127 127),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2187,Z7488,Z2187,Z2187⟩,(R u64 (R u62 Z3267 62) 64),(R (R Z5177 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5386 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1381,Z6056,Z1381,Z1381⟩,(R u121 Z2542 121),Z3780⟩,⟨⟨Z644,(R Z5502 u127 127),Z644,Z644⟩,⟨(R u65 Z1695 65),Z6428,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2691,Z4963⟩,⟨⟨Z882,(R Z5636 u96 96),Z882,Z882⟩,⟨(R Z1921 u117 117),Z6980,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z2959 121),(R Z5094 u84 84)⟩,⟨⟨Z1108,(R Z5795 u127 127),Z1108,Z1108⟩,⟨(R u108 Z2276 108),Z7568,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3373,Z5206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5262,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R Z5846 u127 127),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2332,Z7733,Z2332,Z2332⟩,Z3564⟩,⟨⟨(R u65 Z430 65),(R Z5416 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1415 u12 12),Z6174,(R Z1415 u12 12),(R Z1415 u12 12)⟩,Z2611,Z3858⟩,⟨⟨Z693,(R Z5576 u127 127),Z693,Z693⟩,⟨Z1755,Z6600,Z1755,Z1755⟩,(R (R Z2744 u54 54) u61 61),Z5018⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5670,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u71 Z2023 71),Z7136,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3047 121),(R (R (R Z5126 u84 84) u96 96) u127 127)⟩⟩,⟨⟨⟨Z141,Z5320,Z141,Z141⟩,⟨Z1282,(R Z5867 u127 127),Z1282,Z1282⟩,(R u126 Z2394 126),Z3671⟩,⟨⟨Z493,(R Z5435 u96 96),Z493,Z493⟩,⟨Z1495,Z6254,Z1495,Z1495⟩,Z2652,Z4416⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R Z5601 u96 96),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6808,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),Z5054⟩,⟨⟨Z984,Z5715,Z984,Z984⟩,⟨(R u121 Z2121 121),Z7298,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3199 126),(R Z5151 u84 84)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z5353,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1347,Z5996,Z1347,Z1347⟩,Z2454,Z3721⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5477 u117 117),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1566,Z6362,Z1566,Z1566⟩,Z2675,(R (R Z4920 u84 84) u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z5620 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1860,Z6923,Z1860,Z1860⟩,(R u57 Z2947 57),(R Z5081 u84 84)⟩,⟨⟨(R (R Z1075 u87 87) u117 117),(R Z5767 u127 127),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u108 (R u99 Z2217 99) 108),Z7502,(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,(R u64 (R u62 Z3277 62) 64),(R (R Z5182 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z5396 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1389,Z6078,Z1389,Z1389⟩,Z2560,Z3789⟩,⟨⟨Z650,(R Z5508 u127 127),Z650,Z650⟩,⟨(R u65 Z1703 65),Z6460,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2697,(R Z4978 u127 127)⟩,⟨⟨Z897,(R Z5640 u96 96),Z897,Z897⟩,⟨(R u40 Z1928 40),Z6993,(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u121 Z2963 121),(R Z5100 u84 84)⟩,⟨⟨Z1114,(R Z5806 u127 127),Z1114,Z1114⟩,⟨(R u108 (R u76 Z2281 76) 108),Z7589,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3413,(R Z5221 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20652 ok20652)
