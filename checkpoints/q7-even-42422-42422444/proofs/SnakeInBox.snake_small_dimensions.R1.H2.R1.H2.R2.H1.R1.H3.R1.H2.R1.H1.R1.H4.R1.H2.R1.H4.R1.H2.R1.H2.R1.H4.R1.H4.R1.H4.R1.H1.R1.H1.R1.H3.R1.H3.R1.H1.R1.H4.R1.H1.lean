import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s37690 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249018049) (lf 5534689829625983565832) (lf 57349)) (node (lf 4228128799) (lf 837768496066019380) (lf 936856480538820676) (lf 4228128799)) (node (lf 106115288719541) (lf 8633850931400998748188) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 1080966172667117626) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1188989884648439812) (lf 3309863) (lf 6493929530858903093260) (lf 1188989884648439812)) (node (lf 10773348923200854310916) (lf 1008916276754251848) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581121) (lf 8855419025868775440412) (lf 1581121) (lf 1581121)) (node (lf 140752589553824) (lf 1080973869248512072) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 3288604689) (lf 3211609) (lf 7010456384819777716246) (lf 3288604689)) (node (lf 8633859947400709554314) (lf 1026943867054456843) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821735768159698950) (lf 9150566939844758159404) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098538) (lf 1035951066443415636) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 118209782210711) (lf 98966248153140) (lf 936838888352776228) (lf 118209782210711)) (node (lf 16174686381) (lf 1026922979823222842) (lf 16174686381) (lf 16174686381)) (node (lf 6375989323) (lf 864791189114060854) (lf 6375989323) (lf 6375989323)) (node (lf 9445818464107209818288) (lf 134699570364428) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1204357) (lf 3383707) (lf 720650713075810312) (lf 1204357)) (node (lf 53330676293661) (lf 100064886947894) (lf 53330676293661) (lf 53330676293661)) (node (lf 16711622809) (lf 8633895967397272535068) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769417) (lf 8855464078357723643962) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 1155085) (lf 3309873) (lf 828759097855049740) (lf 1155085)) (node (lf 10847144907794593103878) (lf 126450682920971) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9445602264933595545760) (lf 8043591158634331406380) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8634112179769926238370) (lf 8634058121173113978952) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1812111379) (lf 3424613) (lf 7305793441184017317910) (lf 1812111379)) (node (lf 103915460059277) (lf 1117021359777448042) (lf 103915460059277) (lf 103915460059277)) (node (lf 40136939708425) (lf 837768492375031860) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726117) (lf 8412724221582542372950) (lf 15906726117) (lf 15906726117))) (node (node (lf 828750302635278484) (lf 125354527252580) (lf 891803991590617126) (lf 828750302635278484)) (node (lf 12550840499) (lf 963880281621315656) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192777) (lf 981884780365316150) (lf 62128917192777) (lf 62128917192777)) (node (lf 1108019663920054450) (lf 1103512760925143066) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 2483101701) (lf 3293455) (lf 1071957875511640072) (lf 2483101701)) (node (lf 106113677861009) (lf 102260219002891) (lf 106113677861009) (lf 106113677861009)) (node (lf 846779546229620890) (lf 900805692481929244) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 745557) (lf 1053947873035124800) (lf 745557) (lf 745557))) (node (node (lf 647185) (lf 3408193) (lf 909804096851623948) (lf 647185)) (node (lf 12416508041) (lf 125353386082388) (lf 12416508041) (lf 12416508041)) (node (lf 14161633475) (lf 864785691555921964) (lf 14161633475) (lf 14161633475)) (node (lf 15504007367) (lf 981902372551442508) (lf 15504007367) (lf 15504007367))) (node (node (lf 46732801122323) (lf 3375473) (lf 855768597501820954) (lf 46732801122323)) (node (lf 3154468903) (lf 1008900884732313644) (lf 3154468903) (lf 3154468903)) (node (lf 114912455598217) (lf 1008905279020564532) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503521126143666798638) (lf 9150639022727563657306) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 6862900449933387776138) (lf 85767007469579) (lf 7305793455477668479024) (lf 6862900449933387776138)) (node (lf 99517816152213) (lf 125354526933076) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609906933904) (lf 8265105215404137693238) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023607) (lf 1103489672657010736) (lf 2023607) (lf 2023607)))) (node (node (node (lf 13221666949) (lf 3293467) (lf 5903624713299868942348) (lf 13221666949)) (node (lf 11476967587) (lf 105562445086784) (lf 11476967587) (lf 11476967587)) (node (lf 34638576148527) (lf 981870486714220572) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153249393488019486) (lf 8486484164185122619456) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1695883) (lf 3162443) (lf 7674593213570546450452) (lf 1695883)) (node (lf 58827831877675) (lf 1008923973604081750) (lf 58827831877675) (lf 58827831877675)) (node (lf 97926681115943859833552900) (lf 1116987273641558060) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15504023753) (lf 1117019159478976588) (lf 15504023753) (lf 15504023753))) (node (node (lf 810731505810817156) (lf 3539321) (lf 7305793446681575456800) (lf 810731505810817156)) (node (lf 1450033) (lf 864791194214334518) (lf 1450033) (lf 1450033)) (node (lf 8634058124478159274122) (lf 8486466143189543338036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 1103469878763061256) (lf 1974385) (lf 1974385))) (node (node (lf 103914654638235) (lf 837764092583575563) (lf 936859785516154954) (lf 103914654638235)) (node (lf 11437512780695877238806) (lf 1035951069798908000) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 981902380672499858) (lf 8634112154473037873206) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 140753864851644) (lf 1103496271069052996) (lf 140753864851644) (lf 140753864851644))))) (node (node (node (node (lf 548869) (lf 3162371) (lf 7231790284410349322248) (lf 548869)) (node (lf 6375596059) (lf 98961684070411) (lf 936857580453101638) (lf 6375596059)) (node (lf 106115288719513) (lf 810733699934355484) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108003719927611542) (lf 1008908577555513402) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 13490069641) (lf 3244331) (lf 7010456379322219577356) (lf 13490069641)) (node (lf 125906229436579) (lf 9060384844) (lf 125906229436579) (lf 125906229436579)) (node (lf 175926222913568) (lf 8855446047466539712540) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806339) (lf 1008916274136907848) (lf 6778806339) (lf 6778806339))) (node (node (lf 10805715085) (lf 3178845) (lf 6493992586751244533782) (lf 10805715085)) (node (lf 1417261) (lf 1117015860944044039) (lf 1417261) (lf 1417261)) (node (lf 118211393151171) (lf 9150593961442522431532) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407546245323) (lf 1053967664244621396) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 7896026205551489900678) (lf 102264782405643) (lf 855785095410728998) (lf 7896026205551489900678)) (node (lf 16174817457) (lf 900825488791502912) (lf 16174817457) (lf 16174817457)) (node (lf 7449862223) (lf 8412580088802280210486) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 134702523645972) (lf 679987) (lf 679987)))) (node (node (node (lf 1335431) (lf 3260681) (lf 828753600028393480) (lf 1335431)) (node (lf 10625756967207516225552) (lf 981884783653765174) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1414164371814629418) (lf 8043618171436002656284) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1794139) (lf 900825483691229248) (lf 1794139) (lf 1794139))) (node (node (lf 81000834017453136398098442) (lf 3473717) (lf 891813890684928012) (lf 81000834017453136398098442)) (node (lf 12282290339) (lf 131948912148491) (lf 12282290339) (lf 12282290339)) (node (lf 1597507) (lf 819749695282135084) (lf 1597507) (lf 1597507)) (node (lf 195719848542244) (lf 8855446071655795523656) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 10134659219) (lf 3408231) (lf 891795195900248086) (lf 10134659219)) (node (lf 130304007577741) (lf 85772108202012) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933703852101) (lf 7896071253637961613364) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676909) (lf 9150593984532266614870) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269787) (lf 128653062135914) (lf 909828291207708714) (lf 1269787)) (node (lf 12282388643) (lf 10201235532) (lf 12282388643) (lf 12282388643)) (node (lf 101553901350691461298487312) (lf 1053942375476985910) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023543) (lf 134700912541728) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630618117) (lf 3227925) (lf 882780299661443080) (lf 4630618117)) (node (lf 7084274890716363292816) (lf 1008908580441292858) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12685107357) (lf 8412616103305648078876) (lf 12685107357) (lf 12685107357)) (node (lf 794701) (lf 981890277923520576) (lf 794701) (lf 794701))) (node (node (lf 385031) (lf 3547567) (lf 675621313871790100) (lf 385031)) (node (lf 11879620745) (lf 126450682986507) (lf 11879620745) (lf 11879620745)) (node (lf 46734143692867) (lf 9150449846254446313516) (lf 46734143692867) (lf 46734143692867)) (node (lf 16577781959) (lf 1008926169741606988) (lf 16577781959) (lf 16577781959))) (node (node (lf 10182981046450943836164) (lf 3482023) (lf 891797394520850458) (lf 10182981046450943836164)) (node (lf 7449468967) (lf 1116987275789402156) (lf 7449468967) (lf 7449468967)) (node (lf 1663051) (lf 1080962874132234292) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 8855491120846208843872) (lf 16175194347) (lf 16175194347))) (node (node (lf 1286173) (lf 85767544340491) (lf 936845485422542896) (lf 1286173)) (node (lf 9002857885867424759972) (lf 136349643374676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107603027) (lf 8412697182392592056374) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 134702926594110) (lf 2039929) (lf 2039929)))) (node (node (node (lf 73735) (lf 3244321) (lf 6493920523659648335884) (lf 73735)) (node (lf 12013854883) (lf 1008911876090232843) (lf 12013854883) (lf 12013854883)) (node (lf 106115691405471) (lf 1053928081825890332) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690018337) (lf 8486511185782886891584) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1433759) (lf 3342667) (lf 7674638249566820237332) (lf 1433759)) (node (lf 90068884478223274941366282) (lf 1117010364661170262) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 109964384813188) (lf 1026915279752036396) (lf 109964384813188) (lf 109964384813188)) (node (lf 1892553) (lf 1008923970718318676) (lf 1892553) (lf 1892553))) (node (node (lf 47832447049751) (lf 3383707) (lf 747687704002871332) (lf 47832447049751)) (node (lf 62125695672337) (lf 1008906382290452534) (lf 62125695672337) (lf 62125695672337)) (node (lf 5167996997) (lf 8634058110177997701172) (lf 5167996997) (lf 5167996997)) (node (lf 202317723467824) (lf 134702523547656) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 88521223348365) (lf 94563637493771) (lf 12348801112) (lf 88521223348365)) (node (lf 105015777091735) (lf 1035953268822163556) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385237) (lf 864793388674187322) (lf 5973385237) (lf 5973385237)) (node (lf 16577847487) (lf 1103496271203270726) (lf 16577847487) (lf 16577847487))))) (node (node (node (node (lf 286731) (lf 3260675) (lf 8781316786604770230280) (lf 286731)) (node (lf 10805829787) (lf 1080962874132037643) (lf 114355518242896) (lf 10805829787)) (node (lf 12953526453) (lf 8486313007608072929308) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603593) (lf 1116994970223018042) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 106507) (lf 3391789) (lf 7010483400919983849484) (lf 106507)) (node (lf 15369412773) (lf 119856096297036) (lf 15369412773) (lf 15369412773)) (node (lf 106115691389089) (lf 8855464061865049227292) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772459235) (lf 1080973869248577608) (lf 15772459235) (lf 15772459235))) (node (node (lf 11879456905) (lf 3244383) (lf 891813891356016662) (lf 11879456905)) (node (lf 26941055082509) (lf 1053967664244621323) (lf 26941055082509) (lf 26941055082509)) (node (lf 7896134315035445444742) (lf 9150638997438796218412) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407411962027) (lf 1117019159478976596) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 101715094462613) (lf 10201653324) (lf 936849888703545382) (lf 101715094462613)) (node (lf 1466419) (lf 981890282084319296) (lf 1466419) (lf 1466419)) (node (lf 13893198023) (lf 900819986133090358) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 1103469879971020826) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597579) (lf 3195149) (lf 7231916385199915925512) (lf 1597579)) (node (lf 106113677910169) (lf 1053942377423388726) (lf 106113677910169) (lf 106113677910169)) (node (lf 105016045559963) (lf 864776895462899740) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909840411) (lf 8265042170506912530496) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 6346382602072256233604) (lf 3424567) (lf 1071957875780075532) (lf 6346382602072256233604)) (node (lf 15503646887) (lf 136348770959436) (lf 15503646887) (lf 15503646887)) (node (lf 5033746499) (lf 8264961094718503436332) (lf 5033746499) (lf 5033746499)) (node (lf 15369543845) (lf 117653516222540) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403111059) (lf 3391851) (lf 7010483408616565243930) (lf 10403111059)) (node (lf 8707709976289488486540) (lf 1053928084913078300) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12101460473106039095364) (lf 900818887158333492) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 62129856929871) (lf 8486511200076538052698) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 85232590957989897410068490) (lf 136349643530360) (lf 1071957877793341482) (lf 85232590957989897410068490)) (node (lf 6863008549520194945170) (lf 125354526933068) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132506252353743) (lf 981884780365381686) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986798679) (lf 1103490771363348516) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 9463472261) (lf 3227927) (lf 891787499318853640) (lf 9463472261)) (node (lf 8265006124671624741008) (lf 1080966174479351866) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12685058221) (lf 981870486714155036) (lf 12685058221) (lf 12685058221)) (node (lf 630813) (lf 1053947873035190336) (lf 630813) (lf 630813))) (node (node (lf 81605370723245044590002182) (lf 3342661) (lf 7010483405318030360596) (lf 81605370723245044590002182)) (node (lf 1351817) (lf 131950455947348) (lf 1351817) (lf 1351817)) (node (lf 46734412161093) (lf 9150485875051465343020) (lf 46734412161093) (lf 46734412161093)) (node (lf 127008828350631) (lf 1080983764853276748) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 99516339626131) (lf 3473779) (lf 7305676353091263610912) (lf 99516339626131)) (node (lf 12819243183) (lf 963869286505037876) (lf 12819243183) (lf 12819243183)) (node (lf 120410416439491) (lf 1008905279020630068) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175194319) (lf 8855491123045232099428) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944730714125) (lf 981870490002604060) (lf 891820490707484740) (lf 15944730714125)) (node (lf 9002857885867424645268) (lf 1035945572240769110) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107586627) (lf 9150566945342316298294) (lf 6107586627) (lf 6107586627)) (node (lf 25233924184) (lf 134704134553680) (lf 25233924184) (lf 25233924184)))) (node (node (node (lf 1122439) (lf 3195173) (lf 7305577262904345001996) (lf 1122439)) (node (lf 8338730055520019054755) (lf 109956263641099) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953575583) (lf 8265105201110486532124) (lf 12953575583) (lf 12953575583)) (node (lf 6510223393) (lf 8855491103254022799424) (lf 6510223393) (lf 6510223393))) (node (node (lf 1187857) (lf 3260753) (lf 855765298966937620) (lf 1187857)) (node (lf 102815948431523) (lf 1035947770123173978) (lf 102815948431523) (lf 102815948431523)) (node (lf 125357748953220) (lf 1116987273641623596) (lf 125357748953220) (lf 125357748953220)) (node (lf 1876169) (lf 1117010363385823316) (lf 1876169) (lf 1876169))) (node (node (lf 10256777044239291965446) (lf 117656804573195) (lf 855785095276511268) (lf 10256777044239291965446)) (node (lf 11216124835161333678096) (lf 1080963976328511542) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 44535388872717) (lf 8855473082258443518004) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248952559) (lf 1103496267042521096) (lf 17248952559) (lf 17248952559))) (node (node (lf 720662262378037388) (lf 1008900880973791243) (lf 891817185730150462) (lf 720662262378037388)) (node (lf 105015642841239) (lf 1117021360649863274) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761367) (lf 8043681238323460374586) (lf 1761367) (lf 1761367)) (node (lf 17181819070) (lf 134704133767248) (lf 17181819070) (lf 17181819070))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 675614716802023432) (lf 548899)) (node (lf 12819095707) (lf 100064618446902) (lf 12819095707) (lf 12819095707)) (node (lf 16711622837) (lf 8043600157037493141532) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882121) (lf 9150566947541339553850) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 1155211) (lf 3178801) (lf 7453232280287582666764) (lf 1155211)) (node (lf 8412526040113556504708) (lf 123154631229516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557105825) (lf 9150666010240467468316) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007363) (lf 8412679177889687191624) (lf 15504007363) (lf 15504007363))) (node (node (lf 14027202705) (lf 3490145) (lf 1071957876451164182) (lf 14027202705)) (node (lf 97318390292645) (lf 1117019160485757030) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486466157489704943750) (lf 8633895980591412068404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071986469458493610) (lf 8265123247394833252438) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 88520954912905) (lf 119856969113690) (lf 855775194571587622) (lf 88520954912905)) (node (lf 3959873587) (lf 1080969473886650432) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434569) (lf 8486403093894271664182) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023603) (lf 134702523695130) (lf 2023603) (lf 2023603)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 891813890416492552) (lf 7158066364012550996100)) (node (lf 123705863938201) (lf 1116992772475125814) (lf 123705863938201) (lf 123705863938201)) (node (lf 102816351084699) (lf 8265006121918684200988) (lf 102816351084699) (lf 102816351084699)) (node (lf 14698496154) (lf 981890277923455040) (lf 14698496154) (lf 14698496154))) (node (node (lf 774704907278172292) (lf 3473723) (lf 7453376395475658784780) (lf 774704907278172292)) (node (lf 11208532105) (lf 119856096297044) (lf 11208532105) (lf 11208532105)) (node (lf 15235326147) (lf 837764094328520748) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219142) (lf 126450682986572) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 14161240211) (lf 3260783) (lf 828755800259641370) (lf 14161240211)) (node (lf 3288719403) (lf 837764098891923500) (lf 3288719403) (lf 3288719403)) (node (lf 14027399367) (lf 8855337974269622157364) (lf 14027399367) (lf 14027399367)) (node (lf 61030076833871) (lf 8855464095949909688410) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 120407060603027) (lf 819740903416971292) (lf 891813893100847152) (lf 120407060603027)) (node (lf 169328347856916) (lf 136349643374668) (lf 169328347856916) (lf 169328347856916)) (node (lf 1080987069898670280) (lf 1053942375477051446) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16712130775) (lf 1103490771497566246) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 10000375941) (lf 3162395) (lf 74773099642888) (lf 10000375941)) (node (lf 2885984291) (lf 105558217064459) (lf 2885984291) (lf 2885984291)) (node (lf 35738356244535) (lf 1053928081825824796) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913153249393756520526) (lf 8412679173491640680512) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 1433745) (lf 3260743) (lf 7305649324896429572116) (lf 1433745)) (node (lf 1515657) (lf 136347495596043) (lf 1515657) (lf 1515657)) (node (lf 55531042021381) (lf 1008900880974053420) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805189808295) (lf 1053965465221333068) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 99516339626117) (lf 3424633) (lf 909828290536620064) (lf 99516339626117)) (node (lf 16040452267) (lf 1035926880543096884) (lf 16040452267) (lf 16040452267)) (node (lf 981897982089117834) (lf 1080962874132299828) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943791) (lf 1103458883646619656) (lf 16040943791) (lf 16040943791))) (node (node (lf 2214830093) (lf 1116978478823964700) (lf 936857586492899398) (lf 2214830093)) (node (lf 34638307581975) (lf 1026940572009267290) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134467) (lf 9150593966940080570422) (lf 14430134467) (lf 14430134467)) (node (lf 2105533) (lf 1103489673596534846) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1122313) (lf 3162407) (lf 666609716973174796) (lf 1122313)) (node (lf 29140078338053) (lf 109960491597896) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819325087) (lf 9150548916650155622428) (lf 12819325087) (lf 12819325087)) (node (lf 17181712592) (lf 981894675969966152) (lf 17181712592) (lf 17181712592))) (node (node (lf 5435957261) (lf 3342675) (lf 7674737328758622568468) (lf 5435957261)) (node (lf 129204361715875) (lf 1080983766665396314) (lf 129204361715875) (lf 129204361715875)) (node (lf 98530627489893313900199942) (lf 8265123224305089069100) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664420122824) (lf 1053962166686400596) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 100615985504407) (lf 85772108652572) (lf 7305793448880598712356) (lf 100615985504407)) (node (lf 16174686383) (lf 102264782618682) (lf 16174686383) (lf 16174686383)) (node (lf 5436465223) (lf 8043618185729653817398) (lf 5436465223) (lf 5436465223)) (node (lf 132507057660081) (lf 1103463281961631756) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 846764701413179532) (lf 1053936880133685292) (lf 891820484265033796) (lf 846764701413179532)) (node (lf 9076653869361651925142) (lf 8043555121041219354652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 963872580610654266) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105569) (lf 5460866824533992112136) (lf 2105569) (lf 2105569)))))) (node (node (node (node (node (lf 90117) (lf 17248952545) (lf 6051198663690790535176) (lf 90117)) (node (lf 6375612447) (lf 98965106819124) (lf 107758448476228) (lf 6375612447)) (node (lf 12416639157) (lf 8855211860285916020764) (lf 12416639157) (lf 12416639157)) (node (lf 135254360342726) (lf 1116994970222952506) (lf 135254360342726) (lf 135254360342726))) (node (node (lf 1188989885118226438) (lf 3326247) (lf 7305586270103599759372) (lf 1188989885118226438)) (node (lf 10773348927598900822020) (lf 1026930675263766600) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 35738356162593) (lf 9150566931048665137180) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 1117002666804346952) (lf 1859683) (lf 1859683))) (node (node (lf 5436088337) (lf 3227993) (lf 693636812295585814) (lf 5436088337)) (node (lf 8633913991695816810634) (lf 1035951068658057312) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 118210990497987) (lf 8412724198492798189612) (lf 118210990497987) (lf 118210990497987)) (node (lf 1630363545428901930) (lf 1053965465221333076) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 6715326495144419672198) (lf 98966248185908) (lf 828755801064947750) (lf 6715326495144419672198)) (node (lf 106114751766673) (lf 1035930179077980218) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449731147) (lf 864791189650931766) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 1103472078591655956) (lf 974947) (lf 974947)))) (node (node (node (lf 1335429) (lf 3178761) (lf 7231862342004387381256) (lf 1335429)) (node (lf 10625612834976808796176) (lf 963870384875814966) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9150449853405433594008) (lf 8855256896282189807644) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12691792317210438565960) (lf 9150611983537613340730) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 80999653353768227677749252) (lf 3375413) (lf 792710506137124876) (lf 80999653353768227677749252)) (node (lf 10847144912192639614982) (lf 126453166161996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9445602264933595480224) (lf 8486313016404165951532) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1876069) (lf 9150566955237920948296) (lf 1876069) (lf 1876069))) (node (node (lf 5570207763) (lf 3457381) (lf 882787996242837526) (lf 5570207763)) (node (lf 130303739125901) (lf 774704908015599644) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933703852103) (lf 8264979113515059462196) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726061) (lf 8486511197877514797142) (lf 15906726061) (lf 15906726061))) (node (node (lf 828746454143238280) (lf 126454038847590) (lf 936839987864404006) (lf 828746454143238280)) (node (lf 12148170915) (lf 1008916277895102536) (lf 12148170915) (lf 12148170915)) (node (lf 62127843385361) (lf 1008906378532192310) (lf 62127843385361) (lf 62127843385361)) (node (lf 2040053) (lf 1103489671583268896) (lf 2040053) (lf 2040053)))) (node (node (node (lf 4630585349) (lf 3326223) (lf 855758701897170952) (lf 4630585349)) (node (lf 123705863905425) (lf 102263910203450) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953559227) (lf 900805693018800156) (lf 12953559227) (lf 12953559227)) (node (lf 745549) (lf 1080969471202000960) (lf 745549) (lf 745549))) (node (node (lf 253963) (lf 3440961) (lf 8781559983183671934988) (lf 253963)) (node (lf 1515687) (lf 125351037141003) (lf 1515687) (lf 1515687)) (node (lf 15235375299) (lf 864785692092792876) (lf 15235375299) (lf 15235375299)) (node (lf 16577847527) (lf 1008923970718318668) (lf 16577847527) (lf 16577847527))) (node (node (lf 29139004465157) (lf 3408241) (lf 855768597904474138) (lf 29139004465157)) (node (lf 4228243499) (lf 1026915283241828396) (lf 4228243499) (lf 4228243499)) (node (lf 13490495625) (lf 1026919677798481972) (lf 13490495625) (lf 13490495625)) (node (lf 13503521126143398363182) (lf 9150666044325327929434) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 8043492070650799079562) (lf 85771235721244) (lf 882802289893998640) (lf 8043492070650799079562)) (node (lf 103916265447573) (lf 126454038577236) (lf 103916265447573) (lf 103916265447573)) (node (lf 1080987069898621072) (lf 8486466144289054965814) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16577781975) (lf 1103490772168654896) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221798021) (lf 3326235) (lf 6051198665889813790732) (lf 13221798021)) (node (lf 12013838499) (lf 963875879145439239) (lf 12013838499) (lf 12013838499)) (node (lf 11732412989545260630046) (lf 1008892084881096732) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913148743045081579550) (lf 8634058116775067467840) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1302663) (lf 3195211) (lf 747678907909849108) (lf 1302663)) (node (lf 58827831894059) (lf 1035945571099918422) (lf 58827831894059) (lf 58827831894059)) (node (lf 125907571876035) (lf 963864884029325356) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892581) (lf 1117021358502264908) (lf 1892581) (lf 1892581))) (node (node (lf 810733704834072708) (lf 3187075) (lf 891800693055733792) (lf 810733704834072708)) (node (lf 35737416622125) (lf 100065759297590) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388921925) (lf 9150548929844295155764) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856716849) (lf 1103472077786349576) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86322065875085) (lf 94567060308012) (lf 111063023206474) (lf 86322065875085)) (node (lf 101717107957927) (lf 1053965468308422752) (lf 101717107957927) (lf 101717107957927)) (node (lf 5704933445) (lf 8855491097756464660534) (lf 5704933445) (lf 5704933445)) (node (lf 17249001711) (lf 134703328460868) (lf 17249001711) (lf 17249001711))))) (node (node (node (node (lf 155655) (lf 3187075) (lf 7305577260705321746440) (lf 155655)) (node (lf 4228112407) (lf 98965375320116) (lf 108857960104006) (lf 4228112407)) (node (lf 12416639129) (lf 810733700471226396) (lf 12416639129) (lf 12416639129)) (node (lf 135254360244374) (lf 1026922976333430842) (lf 135254360244374) (lf 135254360244374))) (node (node (lf 13490135177) (lf 3260715) (lf 7231817308207136849932) (lf 13490135177)) (node (lf 12148121765) (lf 5637767179) (lf 12148121765) (lf 12148121765)) (node (lf 106115691421881) (lf 9150593952646429409308) (lf 106115691421881) (lf 106115691421881)) (node (lf 7181492323) (lf 1026930672914825288) (lf 7181492323) (lf 7181492323))) (node (node (lf 11879456909) (lf 3277149) (lf 828753600967917590) (lf 11879456909)) (node (lf 26941055131685) (lf 1117015861950873696) (lf 26941055131685) (lf 26941055131685)) (node (lf 127007486173379) (lf 8855464070661142249516) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407546245291) (lf 1080989262411497556) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 7896026205551422750854) (lf 105563317338123) (lf 882806693175001126) (lf 7896026205551422750854)) (node (lf 16174686353) (lf 105563317436480) (lf 16174686353) (lf 16174686353)) (node (lf 14027448523) (lf 8486367065097252634678) (lf 14027448523) (lf 14027448523)) (node (lf 1666396739890462770) (lf 1103489670777962516) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 1597575) (lf 3293449) (lf 7305658325498614562824) (lf 1597575)) (node (lf 88521357631641) (lf 1008906381418037302) (lf 88521357631641) (lf 88521357631641)) (node (lf 1414164371814629402) (lf 8264979100320919928860) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6107586635) (lf 900825484228100160) (lf 6107586635) (lf 6107586635))) (node (node (lf 81000834017453136196747268) (lf 3522869) (lf 909828289194442764) (lf 81000834017453136196747268)) (node (lf 15503515811) (lf 131950724382796) (lf 15503515811) (lf 15503515811)) (node (lf 4765294659) (lf 819749695819005996) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 9150593976835685220424) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10403094675) (lf 3424615) (lf 936831191771381782) (lf 10403094675)) (node (lf 6936768500368374268044) (lf 981870490875019292) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120437257) (lf 8043645206227906461748) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080994218402152620) (lf 8855464093750886432854) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 50031738724379) (lf 131951596986480) (lf 936849888971980842) (lf 50031738724379)) (node (lf 12282388627) (lf 117657945423948) (lf 12282388627) (lf 12282388627)) (node (lf 101553901350691461298454544) (lf 1080963973643862070) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147495) (lf 134700912590880) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 2483200005) (lf 3277077) (lf 8781532959386884407304) (lf 2483200005)) (node (lf 8264866511433774596240) (lf 1026922976333217803) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953559221) (lf 9150485866255372320796) (lf 12953559221) (lf 12953559221)) (node (lf 794653) (lf 1008911876090396736) (lf 794653) (lf 794653))) (node (node (lf 385055) (lf 3178821) (lf 6272586620770541846548) (lf 385055)) (node (lf 1450149) (lf 126453166162004) (lf 1450149) (lf 1450149)) (node (lf 55530236715075) (lf 900814489111822380) (lf 55530236715075) (lf 55530236715075)) (node (lf 15503777959) (lf 1026940568519524428) (lf 15503777959) (lf 15503777959))) (node (node (lf 10182981059645083369476) (lf 3539313) (lf 7305649331493499338784) (lf 10182981059645083369476)) (node (lf 7449600047) (lf 900818891721736244) (lf 7449600047) (lf 7449600047)) (node (lf 99739700883462732043010058) (lf 1116991671688069172) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192090831) (lf 9150639026026098540640) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 18143888236565) (lf 85771235786780) (lf 891817192172601406) (lf 18143888236565)) (node (lf 9002857885867424759956) (lf 981902376712224854) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107619411) (lf 8486484158687564480566) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161176) (lf 134703329247300) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 188423) (lf 3277089) (lf 828743704692031500) (lf 188423)) (node (lf 15235080355) (lf 1008911878976176192) (lf 15235080355) (lf 15235080355)) (node (lf 12953575611) (lf 1080949679992766492) (lf 12953575611) (lf 12953575611)) (node (lf 53332689952801) (lf 8855446067257749012544) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695903) (lf 3178833) (lf 792714904183635988) (lf 1695903)) (node (lf 90068884532267569981440010) (lf 1008926172627337306) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1026930679425286276) (lf 1035922479140995116) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175112393) (lf 1026938369496236116) (lf 16175112393) (lf 16175112393))) (node (node (lf 10256632915856606773254) (lf 10201653259) (lf 828755800930730020) (lf 10256632915856606773254)) (node (lf 62126769446929) (lf 1026920780799967286) (lf 62126769446929) (lf 62126769446929)) (node (lf 42336231399437) (lf 8855419039062914973748) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194349) (lf 1103486371437723656) (lf 16175194349) (lf 16175194349))) (node (node (lf 103914654638229) (lf 94567328809004) (lf 130854232637528) (lf 103914654638229)) (node (lf 101717107859607) (lf 1080989265095950436) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 8265006138411358617658) (lf 48933972254741) (lf 48933972254741)) (node (lf 17181884654) (lf 134703462678598) (lf 17181884654) (lf 17181884654))))) (node (node (node (node (lf 548875) (lf 3293443) (lf 828744803935240200) (lf 548875)) (node (lf 10805829783) (lf 1116991672695062580) (lf 10805829783) (lf 10805829783)) (node (lf 106115288703129) (lf 819740899189112860) (lf 106115288703129) (lf 106115288703129)) (node (lf 66526426882133) (lf 8265123232001670463546) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 221195) (lf 3440941) (lf 7305631306099873546252) (lf 221195)) (node (lf 15369281669) (lf 123151745384455) (lf 15369281669) (lf 15369281669)) (node (lf 106115691323553) (lf 8634112140179386712092) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 1117002666804412488) (lf 15369789635) (lf 15369789635))) (node (node (lf 14026940553) (lf 3277151) (lf 909828289865531414) (lf 14026940553)) (node (lf 1351106279510458404) (lf 1080989262411497483) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8486430125394151096454) (lf 819754093328646196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411765419) (lf 1080992560946430036) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 88520954929289) (lf 10201653332) (lf 101166210547750) (lf 88520954929289)) (node (lf 3691421747) (lf 1008911879848591424) (lf 3691421747) (lf 3691421747)) (node (lf 16040714443) (lf 900819986669961270) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 1103472078994309146) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1335443) (lf 3244301) (lf 7305703361494888349704) (lf 1335443)) (node (lf 123705863954585) (lf 1053942377691824182) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911276715) (lf 864776895999770652) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 9150485886046581620800) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 702640716170477700) (lf 3522871) (lf 855760900920426508) (lf 702640716170477700)) (node (lf 8486322024707295297670) (lf 117656804573268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13356277955) (lf 8633895976193365557292) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 119852807913548) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12013723795) (lf 3441003) (lf 7305631313796454940698) (lf 12013723795)) (node (lf 8707709974640019669132) (lf 1080949682677350428) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614661) (lf 7896107282434980642868) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856929839) (lf 8634085152666482901082) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 102815008792731) (lf 810733703893778460) (lf 8781505956480817807402) (lf 102815008792731)) (node (lf 1482805) (lf 126454038577228) (lf 1482805) (lf 1482805)) (node (lf 132506252353737) (lf 1008906378532257846) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986798647) (lf 134701180977188) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 10000343173) (lf 3277079) (lf 8781541966586139164680) (lf 10000343173)) (node (lf 8265006124671490523280) (lf 1116994971229945914) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12685058205) (lf 1008892084881031196) (lf 12685058205) (lf 12685058205)) (node (lf 12839366270349736509468) (lf 1080969471202066496) (lf 12839366270349736509468) (lf 12839366270349736509468))) (node (node (lf 1187979) (lf 3162439) (lf 6125057704176870785044) (lf 1187979)) (node (lf 12416589961) (lf 131948912214027) (lf 12416589961) (lf 12416589961)) (node (lf 55530505183301) (lf 94563637755948) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941383) (lf 1117012562409111628) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 86321931657349) (lf 3252619) (lf 7305703374689027883040) (lf 86321931657349)) (node (lf 16040468655) (lf 981883685014552628) (lf 16040468655) (lf 16040468655)) (node (lf 129206509461699) (lf 1026919677798547508) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175194287) (lf 9150639028225121796196) (lf 16175194287) (lf 16175194287))) (node (node (lf 1946378261) (lf 1008892084880637963) (lf 909834889216999492) (lf 1946378261)) (node (lf 1499191) (lf 1053959970750283862) (lf 1499191) (lf 1499191)) (node (lf 6107586579) (lf 8412724203990356328502) (lf 6107586579) (lf 6107586579)) (node (lf 1153058410315284664) (lf 16443179096) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1237127) (lf 3227941) (lf 7453151215494289850380) (lf 1237127)) (node (lf 1351717) (lf 109960491532360) (lf 1351717) (lf 1351717)) (node (lf 105015911309487) (lf 8412679153700431380508) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332287299617) (lf 9150639008433912496192) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1140957193) (lf 3342673) (lf 7305793440084505690132) (lf 1140957193)) (node (lf 129204227498147) (lf 1035947770391609434) (lf 129204227498147) (lf 129204227498147)) (node (lf 1630279) (lf 8043744281021662281772) (lf 1630279) (lf 1630279)) (node (lf 2040049) (lf 1008926169741606996) (lf 2040049) (lf 2040049))) (node (node (lf 84023517546408279781031942) (lf 123154362793995) (lf 909828290805055524) (lf 84023517546408279781031942)) (node (lf 11879702701) (lf 1116992773347541046) (lf 11879702701) (lf 11879702701)) (node (lf 5436448781) (lf 9150666023434607001652) (lf 5436448781) (lf 5436448781)) (node (lf 16175194321) (lf 134699301928968) (lf 16175194321) (lf 16175194321))) (node (node (lf 846764701413228692) (lf 1026915279751708683) (lf 891817186132803646) (lf 846764701413228692)) (node (lf 105015642742935) (lf 1117024659184746608) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775721031) (lf 8265042167208377647162) (lf 52232775721031) (lf 52232775721031)) (node (lf 16510730430) (lf 134704133816400) (lf 16510730430) (lf 16510730430))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 675614717204676616) (lf 77978150488493595035746308)) (node (lf 12819095703) (lf 100060658843659) (lf 12819095703) (lf 12819095703)) (node (lf 12953526425) (lf 8264961085922410414108) (lf 12953526425) (lf 12953526425)) (node (lf 53332287332425) (lf 8412724206189379584058) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 1269899) (lf 3211569) (lf 828755799320117260) (lf 1269899)) (node (lf 1368103) (lf 125353386082380) (lf 1368103) (lf 1368103)) (node (lf 141300197630113) (lf 7379508371979579588652) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 9150548940839411433544) (lf 15504007331) (lf 15504007331))) (node (node (lf 7674638256168252833928) (lf 3514795) (lf 7305766419586253045782) (lf 7674638256168252833928)) (node (lf 97318390292621) (lf 1080992560946429963) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 9150404814656219037748) (lf 1646665) (lf 1646665)) (node (lf 1062978719843958954) (lf 8486484176279750525014) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 101715631349909) (lf 123155503964256) (lf 7305793449980110340134) (lf 101715631349909)) (node (lf 3691405347) (lf 1116998270905679936) (lf 3691405347) (lf 3691405347)) (node (lf 53331750395977) (lf 8855337975369133785142) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859795) (lf 1103489671180615706) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1089541) (lf 3211535) (lf 936849886690279432) (lf 1089541)) (node (lf 106113677893777) (lf 864793392365174842) (lf 106113677893777) (lf 106113677893777)) (node (lf 855787295844221098) (lf 8412580074508629049372) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 120410617757850) (lf 1008911876090331200) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 139275) (lf 3244351) (lf 891789697939456012) (lf 139275)) (node (lf 1368229) (lf 123154362794068) (lf 1368229) (lf 1368229)) (node (lf 13624729795) (lf 8043618180232095678508) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 128649974677580) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7453250302382673575962) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 900814493675225132) (lf 3288719399) (lf 3288719399)) (node (lf 114912455614601) (lf 9150485879449511854132) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076833839) (lf 9150612001129799385178) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 120409073885339) (lf 837755301926486044) (lf 936849889374634032) (lf 120409073885339)) (node (lf 1387137825643986964) (lf 117657945423956) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008921229322158224) (lf 1080963973643927606) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130743) (lf 134701315194918) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 11074117765) (lf 3195163) (lf 1071931485487562760) (lf 11074117765)) (node (lf 2886000675) (lf 105562445021248) (lf 2886000675) (lf 2886000675)) (node (lf 35738356244527) (lf 1080949679992700956) (lf 35738356244527) (lf 35738356244527)) (node (lf 105784551419033653416149022) (lf 8486466149786613104704) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1695889) (lf 3293511) (lf 7674584206371291693076) (lf 1695889)) (node (lf 828759099600830600) (lf 136348770959444) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 97926090784102505085681668) (lf 1035922479140929580) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 1080987063388209228) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 6641530511650192507012) (lf 3449251) (lf 101165807894560) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 1053941279052611636) (lf 12819226791) (lf 12819226791)) (node (lf 1053955576127045770) (lf 1116991671688134708) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911055) (lf 1103463281693196296) (lf 16040911055) (lf 16040911055))) (node (node (lf 1946329101) (lf 810742494416699403) (lf 108863999901766) (lf 1946329101)) (node (lf 65424633159703) (lf 1035947771264024666) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 8634103147273783115830) (lf 14430134419) (lf 14430134419)) (node (lf 2007277) (lf 1103490773108179006) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1188959098322862084) (lf 3211559) (lf 8781316788803793485836) (lf 1188959098322862084)) (node (lf 55528894341157) (lf 963880280480464968) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819292335) (lf 8265123215508996046876) (lf 12819292335) (lf 12819292335)) (node (lf 15101198496) (lf 1008916274136842312) (lf 15101198496) (lf 15101198496))) (node (node (lf 2214731785) (lf 3391829) (lf 891794095985967124) (lf 2214731785)) (node (lf 129205167055019) (lf 1117012563415990362) (lf 129205167055019) (lf 129205167055019)) (node (lf 98531217785703672605851654) (lf 8412697176895033917484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 1080983764853276756) (lf 1925227) (lf 1925227))) (node (node (lf 118208171548823) (lf 94568201642028) (lf 882795692824231972) (lf 118208171548823)) (node (lf 132504104607919) (lf 963872585039921210) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376005711) (lf 8412553067204515938358) (lf 6376005711) (lf 6376005711)) (node (lf 17248952529) (lf 1103466580496564236) (lf 17248952529) (lf 17248952529))) (node (node (lf 1302559) (lf 1080958477897957420) (lf 891820484667686980) (lf 1302559)) (node (lf 9076626847213796245654) (lf 8264916049926136627228) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641372183) (lf 981886979388571706) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105537) (lf 7231754255613330292744) (lf 2105537) (lf 2105537)))))) (node (node (node (node (node (lf 155653) (lf 17248952513) (lf 6124985639985762959368) (lf 155653)) (node (lf 2080595991) (lf 98961147199499) (lf 1071964470836396100) (lf 2080595991)) (node (lf 101717107974297) (lf 9150359765465805717532) (lf 101717107974297) (lf 101717107974297)) (node (lf 118211594469526) (lf 963872580610719802) (lf 118211594469526) (lf 118211594469526))) (node (node (lf 10268778629) (lf 3162411) (lf 6125012663782550487052) (lf 10268778629)) (node (lf 11611185315) (lf 1117002667811340360) (lf 11611185315) (lf 11611185315)) (node (lf 175926223028272) (lf 8412724189696705167388) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 963880277192114248) (lf 6913040483) (lf 6913040483))) (node (node (lf 5436219409) (lf 3277145) (lf 7305631311597431685142) (lf 5436219409)) (node (lf 8633913990596238000266) (lf 1053965465221333003) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 118211393167559) (lf 8634085127377715462188) (lf 118211393167559) (lf 118211393167559)) (node (lf 1630361895557480490) (lf 1080987063388209236) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7895918115861830975622) (lf 100065759780918) (lf 765703202024013862) (lf 7895918115861830975622)) (node (lf 132503030833297) (lf 1080966175351767098) (lf 132503030833297) (lf 132503030833297)) (node (lf 6375989319) (lf 7896071254737473241142) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 1103473178103300116) (lf 974899) (lf 974899)))) (node (node (node (lf 1597573) (lf 3211529) (lf 7305649318299359805448) (lf 1597573)) (node (lf 10625756950164884652048) (lf 981884783385329718) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1531963) (lf 837755297698627612) (lf 1531963) (lf 1531963)) (node (lf 12691900403601495457864) (lf 8855491099955487916090) (lf 12691900403601495457864) (lf 12691900403601495457864))) (node (node (lf 81000833945388945089052676) (lf 3391797) (lf 855785093665898508) (lf 81000833945388945089052676)) (node (lf 10847144912193109417990) (lf 128649974611979) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 9445602264933327044768) (lf 9150395803058917769260) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 55531981545509) (lf 8412724213885960978504) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1812127763) (lf 3539301) (lf 7674737329858134196246) (lf 1812127763)) (node (lf 97318390243469) (lf 900805697582202908) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453641) (lf 864790089602433076) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177957) (lf 8634085150467459645526) (lf 16175177957) (lf 16175177957))) (node (node (lf 828750302635278472) (lf 126454038880358) (lf 792726998811541546) (lf 828750302635278472)) (node (lf 12148170899) (lf 1035937875659374664) (lf 12148170899) (lf 12148170899)) (node (lf 101553310987325458780586000) (lf 1026920777310109750) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007269) (lf 1103490771094913056) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1409392645) (lf 3178773) (lf 7305793433487435923464) (lf 1409392645)) (node (lf 123708011454617) (lf 963872583899070522) (lf 123708011454617) (lf 123708011454617)) (node (lf 12685107381) (lf 8043681221830785957916) (lf 12685107381) (lf 12685107381)) (node (lf 745501) (lf 1116998268757835840) (lf 745501) (lf 745501))) (node (node (lf 385035) (lf 3473729) (lf 936825694213242892) (lf 385035)) (node (lf 1368201) (lf 125353654517844) (lf 1368201) (lf 1368201)) (node (lf 8338874188302428700867) (lf 8043645201829859950636) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911047) (lf 1035945568885194828) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801187861) (lf 3441009) (lf 7305793443383040573466) (lf 46732801187861)) (node (lf 7449468971) (lf 1035922482496585772) (lf 7449468971) (lf 7449468971)) (node (lf 14027399305) (lf 1035926877187440692) (lf 14027399305) (lf 14027399305)) (node (lf 13503516619794991923246) (lf 9150612004428334268512) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 8043618172539944263818) (lf 85767544340487) (lf 7674737344151785357360) (lf 8043618172539944263818)) (node (lf 101716973625493) (lf 128653061865556) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 8855401025763917086774) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 134701986283568) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7231862348606289805445) (lf 3178785) (lf 6124985642184786214924) (lf 7231862348606289805445)) (node (lf 15235063971) (lf 963875879145439243) (lf 15235063971) (lf 15235063971)) (node (lf 106115691405495) (lf 1026906483659014172) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 8855419045659984740416) (lf 1843297) (lf 1843297))) (node (node (lf 1433735) (lf 3244363) (lf 6494019607249497178132) (lf 1433735)) (node (lf 58827831861283) (lf 1080981567373705302) (lf 58827831861283) (lf 58827831861283)) (node (lf 125907571875973) (lf 981879282807242796) (lf 125907571875973) (lf 125907571875973)) (node (lf 1974503) (lf 1117024657037197388) (lf 1974503) (lf 1974503))) (node (node (lf 810733705035423876) (lf 3219847) (lf 936836689329520672) (lf 810733705035423876)) (node (lf 62126769446959) (lf 100065759363126) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436448843) (lf 8265123228703135580212) (lf 5436448843) (lf 5436448843)) (node (lf 202317723713616) (lf 1103473177297993736) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 103914386186389) (lf 94563100622859) (lf 114361558040656) (lf 103914386186389)) (node (lf 101717107957911) (lf 1080987066072694880) (lf 101717107957911) (lf 101717107957911)) (node (lf 5704933397) (lf 9150639002936354357302) (lf 5704933397) (lf 5704933397)) (node (lf 17249001663) (lf 134703328510020) (lf 17249001663) (lf 17249001663))))) (node (node (node (node (lf 548871) (lf 3195139) (lf 7674512142180183867400) (lf 548871)) (node (lf 6375596055) (lf 963869285364187188) (lf 1071965570348023878) (lf 6375596055)) (node (lf 16711622839) (lf 8264952078723155656732) (lf 16711622839) (lf 16711622839)) (node (lf 1108003719927611542) (lf 1035930175722389562) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 7379382255801213173892) (lf 3309867) (lf 7305604284502109274124) (lf 7379382255801213173892)) (node (lf 15369347237) (lf 9328820300) (lf 15369347237) (lf 15369347237)) (node (lf 106115691421857) (lf 8486529180390187106332) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181459523) (lf 1035937872303784008) (lf 7181459523) (lf 7181459523))) (node (node (lf 14026940557) (lf 3162463) (lf 6494019608349008805910) (lf 14026940557)) (node (lf 26941055131661) (lf 1117015860944044043) (lf 26941055131661) (lf 26941055131661)) (node (lf 127008023044291) (lf 9150611975841031946284) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307900137643) (lf 1117018059967332436) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 88520954929301) (lf 109961364430920) (lf 891813892429758502) (lf 88520954929301)) (node (lf 132504104607889) (lf 105563317502016) (lf 132504104607889) (lf 132504104607889)) (node (lf 14027448519) (lf 8633941017687197483062) (lf 14027448519) (lf 14027448519)) (node (lf 2023669) (lf 134702523662358) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1204363) (lf 3326217) (lf 747672310840082440) (lf 1204363)) (node (lf 106113677910173) (lf 1026920777309929483) (lf 106113677910173) (lf 106113677910173)) (node (lf 1414162721943142426) (lf 8412553052910864777244) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6107586587) (lf 7896107289032050409536) (lf 6107586587) (lf 6107586587))) (node (node (lf 95118293082253) (lf 3359031) (lf 936849886958714892) (lf 95118293082253)) (node (lf 12282355879) (lf 136348502523980) (lf 12282355879) (lf 12282355879)) (node (lf 5033730115) (lf 7896026213243641315372) (lf 5033730115) (lf 5033730115)) (node (lf 195719848296484) (lf 9150611991234194735176) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 12013707411) (lf 3457383) (lf 6272613645666841002010) (lf 12013707411)) (node (lf 8707709976289488486564) (lf 1026906487148806172) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166948361) (lf 8265006135112823734324) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 8855491115348650704982) (lf 1957999) (lf 1957999))) (node (node (lf 85231410240267290920763402) (lf 131951596797963) (lf 101166478983210) (lf 85231410240267290920763402)) (node (lf 12550824099) (lf 119856968712268) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573321) (lf 1116992771199696950) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147479) (lf 134702523777060) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 4630683653) (lf 3162391) (lf 7674737322161552801800) (lf 4630683653)) (node (lf 8265006124671624773784) (lf 1053944574500093963) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953559213) (lf 85767544733724) (lf 12953559213) (lf 12953559213)) (node (lf 696397) (lf 1026926274868314176) (lf 696397) (lf 696397))) (node (node (lf 647199) (lf 3195205) (lf 7010456383720266088468) (lf 647199)) (node (lf 12416491657) (lf 128651921014868) (lf 12416491657) (lf 12416491657)) (node (lf 55530505150531) (lf 7896107278036934131756) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143526599) (lf 1035947767908483148) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83418980840616371454885892) (lf 3359091) (lf 828753601639006240) (lf 83418980840616371454885892)) (node (lf 11879702699) (lf 98966247669812) (lf 11879702699) (lf 11879702699)) (node (lf 99740291179273090748661770) (lf 963869282075836468) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192090799) (lf 9150666047623862812768) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 18143888236557) (lf 963856091224653852) (lf 909831590682116158) (lf 18143888236557)) (node (lf 9002839869819446395028) (lf 1008923974476496982) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839151171) (lf 8634058111277509328950) (lf 5839151171) (lf 5839151171)) (node (lf 25233924214) (lf 134703463465030) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 319495) (lf 3326241) (lf 7010429357724455305228) (lf 319495)) (node (lf 12013887651) (lf 1116998270033264704) (lf 12013887651) (lf 12013887651)) (node (lf 12953575607) (lf 1116978477548601372) (lf 12953575607) (lf 12953575607)) (node (lf 6510288977) (lf 9150593972437638709312) (lf 6510288977) (lf 6510288977))) (node (node (lf 1695919) (lf 3211601) (lf 891813891221798932) (lf 1695919)) (node (lf 102816082665643) (lf 1026940568519524359) (lf 102816082665643) (lf 102816082665643)) (node (lf 1026930679425286276) (lf 1053936877918912556) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1974501) (lf 1035945568885194836) (lf 1974501) (lf 1974501))) (node (node (lf 10256777031044682629126) (lf 109960223064075) (lf 765702102512386084) (lf 10256777031044682629126)) (node (lf 11215908654132681342992) (lf 1035927980054724662) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5167996941) (lf 9150566944242804670516) (lf 5167996941) (lf 5167996941)) (node (lf 132507192107217) (lf 1103489669972656136) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 103914654638221) (lf 981879285827190828) (lf 130854232637534) (lf 103914654638221)) (node (lf 135802102669479) (lf 1117018062114979940) (lf 135802102669479) (lf 135802102669479)) (node (lf 5704818709) (lf 900822185156345914) (lf 5704818709) (lf 5704818709)) (node (lf 140753999085758) (lf 134703462727750) (lf 140753999085758) (lf 140753999085758))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 7231799291609604079624) (lf 286739)) (node (lf 12819112095) (lf 1116991672963498036) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184565) (lf 819740899725983772) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332287348809) (lf 8412697184591615311930) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 352267) (lf 3457325) (lf 738667310608580620) (lf 352267)) (node (lf 125906229502117) (lf 123154362794060) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744801) (lf 8855491083462813499420) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789603) (lf 8043744296414825070664) (lf 15369789603) (lf 15369789603))) (node (node (lf 11879587985) (lf 3318163) (lf 101165136805910) (lf 11879587985)) (node (lf 1351106279510458380) (lf 1117018060974129252) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8486466154191170060422) (lf 819754093865517108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1071986469458690250) (lf 1117021358502264916) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 101715631349911) (lf 10201686100) (lf 101166210596902) (lf 101715631349911)) (node (lf 3959857203) (lf 1026926278358106176) (lf 3959857203) (lf 3959857203)) (node (lf 16040714439) (lf 8043681236124437119030) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 1103473178505953306) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597587) (lf 3260685) (lf 792708307113869320) (lf 1597587)) (node (lf 123708011454623) (lf 1080963973643681803) (lf 123708011454623) (lf 123708011454623)) (node (lf 105015911276699) (lf 7896071240443822080028) (lf 105015911276699) (lf 105015911276699)) (node (lf 14698561738) (lf 105558754033728) (lf 14698561738) (lf 14698561738))) (node (node (lf 774698310208405636) (lf 3359035) (lf 7305793435686459179020) (lf 774698310208405636)) (node (lf 11879637157) (lf 117657073008724) (lf 11879637157) (lf 11879637157)) (node (lf 13624713411) (lf 9150404810258172526636) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 123151745450060) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 3457387) (lf 7231862351899992031258) (lf 14161207443)) (node (lf 8707709976289488437388) (lf 1116978479696379932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490512069) (lf 8043681235024925491252) (lf 13490512069) (lf 13490512069)) (node (lf 62129856897103) (lf 8855446081551400173658) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 120407194837147) (lf 810733704162213916) (lf 882798991359115306) (lf 120407194837147)) (node (lf 29140480991253) (lf 128653061865548) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085524113) (lf 1026920777310175286) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986667575) (lf 134702523793446) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11074084997) (lf 3293463) (lf 936823495189987336) (lf 11074084997)) (node (lf 1335331) (lf 1116994971498381370) (lf 1335331) (lf 1335331)) (node (lf 12684992669) (lf 1026906483658948636) (lf 12684992669) (lf 12684992669)) (node (lf 53332690034775) (lf 1116998268757901376) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1187975) (lf 3211591) (lf 6272631656766815633428) (lf 1187975)) (node (lf 1515697) (lf 131950724382804) (lf 1515697) (lf 1515697)) (node (lf 55531042054213) (lf 963864884029259820) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941351) (lf 1026943867054456908) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 99516339658901) (lf 3375481) (lf 855785095008075808) (lf 99516339658901)) (node (lf 11745452199) (lf 1008905282778824756) (lf 11745452199) (lf 11745452199)) (node (lf 129207314800843) (lf 1035926877187506228) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943847) (lf 9150639029324633423974) (lf 16040943847) (lf 16040943847))) (node (node (lf 18143888187405) (lf 1008892087766876188) (lf 936856486981271620) (lf 18143888187405)) (node (lf 34638307680295) (lf 1080981568514555990) (lf 34638307680295) (lf 34638307680295)) (node (lf 102157552558725185994768402) (lf 8634085132875273601078) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105589) (lf 16443179102) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1368199) (lf 3260709) (lf 7674512144379207122956) (lf 1368199)) (node (lf 29140078338083) (lf 109960223162440) (lf 29140078338083) (lf 29140078338083)) (node (lf 12819325111) (lf 8486466129995403804700) (lf 12819325111) (lf 12819325111)) (node (lf 12986944728738332016672) (lf 109956800544840) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 2214731789) (lf 3195219) (lf 7674728321559367811092) (lf 2214731789)) (node (lf 129205167038635) (lf 1053962166686400523) (lf 129205167038635) (lf 129205167038635)) (node (lf 56630151028807) (lf 8265105209906579554348) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974473) (lf 1026940568519524436) (lf 1974473) (lf 1974473))) (node (node (lf 100615582834835) (lf 136348502523915) (lf 101166076330020) (lf 100615582834835)) (node (lf 132503030849709) (lf 864793393237590074) (lf 132503030849709) (lf 132503030849709)) (node (lf 1695823) (lf 837769591349788726) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 134699301978120) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 846764701413228684) (lf 1035922481624170540) (lf 104459913592894) (lf 846764701413228684)) (node (lf 7010591510958326464662) (lf 774704902915325980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775720983) (lf 8855337977568157040698) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105593) (lf 16442441816) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 693629115311538184) (lf 1106053)) (node (lf 855771900802187414) (lf 100064886882358) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 16711688377) (lf 8412535038512355262492) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769429) (lf 8486511182484352008250) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 1400971) (lf 3244337) (lf 7453250294686092181516) (lf 1400971)) (node (lf 56628540203047) (lf 125351037075467) (lf 56628540203047) (lf 56628540203047)) (node (lf 7121298999747529801888) (lf 810742496027377708) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15772442819) (lf 8265123239698251857992) (lf 15772442819) (lf 15772442819))) (node (node (lf 1204243) (lf 3375461) (lf 855766398478565398) (lf 1204243)) (node (lf 103915460059301) (lf 1080992562758418538) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535120453701) (lf 7084387492795500675124) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071985919098699946) (lf 8634058128869695373398) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 6789122479188201341064) (lf 125354527219812) (lf 882796792335859750) (lf 6789122479188201341064)) (node (lf 3691405331) (lf 109961363947592) (lf 3691405331) (lf 3691405331)) (node (lf 62127843418185) (lf 9150485880549023481910) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859763) (lf 1103490770692259866) (lf 1859763) (lf 1859763)))) (node (node (node (lf 872488965) (lf 3244303) (lf 101164197281800) (lf 872488965)) (node (lf 123705863938193) (lf 102259682131979) (lf 123705863938193) (lf 123705863938193)) (node (lf 855787295844221082) (lf 8855301932278463594524) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 120410617757850) (lf 1026926274868248640) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 253969) (lf 3350935) (lf 891789698342109196) (lf 253969)) (node (lf 12416589991) (lf 123151745449995) (lf 12416589991) (lf 12416589991)) (node (lf 14161600707) (lf 8264979109117012951084) (lf 14161600707) (lf 14161600707)) (node (lf 13208400238163494748198) (lf 131948912214092) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1220629) (lf 3309935) (lf 855785094605422618) (lf 1220629)) (node (lf 4228259887) (lf 94568201224236) (lf 4228259887) (lf 4228259887)) (node (lf 13490512009) (lf 98961684267060) (lf 13490512009) (lf 13490512009)) (node (lf 13503521126143666995246) (lf 8634112174264247173210) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 120409073901723) (lf 864776899690758172) (lf 101166881636400) (lf 120409073901723)) (node (lf 169328347742228) (lf 119856968712276) (lf 169328347742228) (lf 169328347742228)) (node (lf 1080978823360086160) (lf 1116992771199762486) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023655) (lf 134702523826218) (lf 2023655) (lf 2023655)))) (node (node (node (lf 13221601413) (lf 3244315) (lf 5534689831825006821388) (lf 13221601413)) (node (lf 6644097059) (lf 105562176651328) (lf 6644097059) (lf 6644097059)) (node (lf 35738356211759) (lf 1116978477548535836) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913153249393756520478) (lf 8855401031261475225664) (lf 12913153249393756520478) (lf 12913153249393756520478))) (node (node (lf 1302667) (lf 3342663) (lf 828753600833699860) (lf 1302667)) (node (lf 1400875) (lf 981902372551442443) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 1053936877918847020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175128805) (lf 1117015860944044108) (lf 16175128805) (lf 16175128805))) (node (node (lf 702645114753925252) (lf 3473785) (lf 101165807943712) (lf 702645114753925252)) (node (lf 16040452263) (lf 1080962876816883764) (lf 16040452263) (lf 16040452263)) (node (lf 1053962173398212746) (lf 8043744285419708792884) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040911023) (lf 1103464381204840456) (lf 16040911023) (lf 16040911023))) (node (node (lf 88521223397525) (lf 810742500255236140) (lf 108863999950918) (lf 88521223397525)) (node (lf 11437512784544503578662) (lf 1053962169773539418) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569923) (lf 8855464076158700388406) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 134702925807678) (lf 2007229) (lf 2007229)))) (node (node (node (lf 9740205138888510980100) (lf 3227943) (lf 6051207673089068548108) (lf 9740205138888510980100)) (node (lf 55528894275589) (lf 981894675969933323) (lf 55528894275589) (lf 55528894275589)) (node (lf 12819292319) (lf 8412697168098940895260) (lf 12819292319) (lf 12819292319)) (node (lf 17181712544) (lf 1026930672914759752) (lf 17181712544) (lf 17181712544))) (node (node (lf 3288473609) (lf 3359063) (lf 7674755343157132083220) (lf 3288473609)) (node (lf 129205167022243) (lf 1117012563684425818) (lf 129205167022243) (lf 129205167022243)) (node (lf 98531217821732469624815622) (lf 8634058105779951190060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076604459) (lf 1117012562409111636) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 118209782161559) (lf 94568200896523) (lf 7674737337554715590692) (lf 118209782161559)) (node (lf 12953460909) (lf 981886983549435962) (lf 12953460909) (lf 12953460909)) (node (lf 7449747535) (lf 8633913996089433210934) (lf 7449747535) (lf 7449747535)) (node (lf 16174948529) (lf 1103469879031496716) (lf 16174948529) (lf 16174948529))) (node (node (lf 2214846491) (lf 1116987274648551468) (lf 8781541999571487998020) (lf 2214846491)) (node (lf 9076653869361651826838) (lf 8412490002516081475612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511405016791359471638) (lf 1008908577555447866) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17249018097) (lf 7305541231908302716936) (lf 17249018097) (lf 17249018097)))))) (node (node (node (node (node (lf 286725) (lf 17248821441) (lf 828743704423596040) (lf 286725)) (node (lf 4228112411) (lf 98965106884660) (lf 936857580050448454) (lf 4228112411)) (node (lf 12953526455) (lf 7379508363183486566428) (lf 12953526455) (lf 12953526455)) (node (lf 135254360342678) (lf 981886979388637242) (lf 135254360342678) (lf 135254360342678))) (node (node (lf 10268844169) (lf 3195179) (lf 6272586616372495335436) (lf 10268844169)) (node (lf 12148056227) (lf 5637767175) (lf 12148056227) (lf 12148056227)) (node (lf 175926223028256) (lf 8486511165991677591580) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181475939) (lf 981894675970031688) (lf 7181475939) (lf 7181475939))) (node (node (lf 9731940489) (lf 3342681) (lf 6272631657866327261206) (lf 9731940489)) (node (lf 8633913991695749628042) (lf 1080987065200279648) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 127008023060679) (lf 8855446056262632734764) (lf 127008023060679) (lf 127008023060679)) (node (lf 13355938164155175485482) (lf 1117015860944044116) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7896026202252887867526) (lf 102264783036474) (lf 828759099599880230) (lf 7896026202252887867526)) (node (lf 12953460881) (lf 1116994972370796602) (lf 12953460881) (lf 12953460881)) (node (lf 7449731143) (lf 8043645207327418089526) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 1103478675661520916) (lf 811059) (lf 811059)))) (node (node (node (lf 1204359) (lf 3227913) (lf 738665111585325064) (lf 1204359)) (node (lf 87046201075363972919820304) (lf 981884780365135883) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 34638576050203) (lf 837755298235498524) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900407449987498056) (lf 9150639005135377612858) (lf 12691900407449987498056) (lf 12691900407449987498056))) (node (node (lf 81000834017446539126980612) (lf 3424565) (lf 882806691430170636) (lf 81000834017446539126980612)) (node (lf 88859811120685952352403462) (lf 131950455947340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9445602263833815416992) (lf 7379517379178834346028) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 195719848542276) (lf 8634085142770878251080) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 5570256915) (lf 3359079) (lf 891795195497594902) (lf 5570256915)) (node (lf 103915728511117) (lf 85772108136476) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933166964745) (lf 864790090139303988) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177901) (lf 8855446079352376918102) (lf 16175177901) (lf 16175177901))) (node (node (lf 828750302635262088) (lf 128653062103146) (lf 855785095679164458) (lf 828750302635262088)) (node (lf 12550856883) (lf 1117002668952191048) (lf 12550856883) (lf 12550856883)) (node (lf 101553901283135817486237712) (lf 1035927976699068470) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007221) (lf 1103496268653133856) (lf 2007221) (lf 2007221)))) (node (node (node (lf 2483134469) (lf 3195157) (lf 7674728314962298044424) (lf 2483134469)) (node (lf 123708011454609) (lf 981886982677020730) (lf 123708011454609) (lf 123708011454609)) (node (lf 12685107373) (lf 8265042150715703230492) (lf 12685107373) (lf 12685107373)) (node (lf 794709) (lf 963875879145603136) (lf 794709) (lf 794709))) (node (node (lf 647179) (lf 3522881) (lf 7305586274501646270484) (lf 647179)) (node (lf 12416589989) (lf 126452897726548) (lf 12416589989) (lf 12416589989)) (node (lf 1613893) (lf 8265006130714777223212) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1080981565829988428) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801122309) (lf 3457393) (lf 882790195266093082) (lf 46732801122309)) (node (lf 4228243495) (lf 1080958478770372652) (lf 4228243495) (lf 4228243495)) (node (lf 936859236700815496) (lf 1053941275965358132) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507192090855) (lf 9150621011627589025888) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 8043618172539877081226) (lf 85770967351324) (lf 891809489148756016) (lf 8043618172539877081226)) (node (lf 103915996881045) (lf 131951596798036) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 8265123229802647207990) (lf 5839167571) (lf 5839167571)) (node (lf 16577650871) (lf 1103512762401538096) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1105927) (lf 3211553) (lf 6272559594774731063308) (lf 1105927)) (node (lf 11476983971) (lf 981890281211904064) (lf 11476983971) (lf 11476983971)) (node (lf 106115691405487) (lf 1035913683047972892) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690018385) (lf 8412724209487914467392) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1695879) (lf 3260747) (lf 7305703368091958116372) (lf 1695879)) (node (lf 90067113590792198824411146) (lf 1117010364392734806) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 125357748953282) (lf 1008900880974118956) (lf 125357748953282) (lf 125357748953282)) (node (lf 2040039) (lf 981902372551442516) (lf 2040039) (lf 2040039))) (node (node (lf 1237015) (lf 3416479) (lf 828753601907441700) (lf 1237015)) (node (lf 62126769446957) (lf 963870386016665654) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388921869) (lf 8486484157588052852788) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317723713584) (lf 1103478674856214536) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 103914386186381) (lf 94567060373548) (lf 1071971072872398928) (lf 103914386186381)) (node (lf 105015777091751) (lf 1117015863091724384) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973385285) (lf 864793388137316410) (lf 5973385285) (lf 5973385285)) (node (lf 17248936127) (lf 1103512763743715396) (lf 17248936127) (lf 17248936127))))) (node (node (node (node (lf 155659) (lf 3227907) (lf 666607517547266056) (lf 155659)) (node (lf 6375858207) (lf 1026919677798285323) (lf 8781587038866296668234) (lf 6375858207)) (node (lf 136901614297241) (lf 8412526031313100505116) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287348821) (lf 1080966172667183162) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 1138699) (lf 3375405) (lf 6272613637970259607564) (lf 1138699)) (node (lf 12148056197) (lf 119852807847947) (lf 12148056197) (lf 12148056197)) (node (lf 106115691389105) (lf 8634103132980131954716) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 1053952271081701448) (lf 15504023779) (lf 15504023779))) (node (node (lf 10805715081) (lf 3211615) (lf 855785094336987158) (lf 10805715081)) (node (lf 24741897609229) (lf 1117015862219309152) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023109831) (lf 8634112148975479734316) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407411962059) (lf 1053968763756265556) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 84122774184073) (lf 10201169927) (lf 909828290939273254) (lf 84122774184073)) (node (lf 8855301943827497320592) (lf 963875883574804544) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040730831) (lf 8855301946572114755638) (lf 16040730831) (lf 16040730831)) (node (lf 2007267) (lf 1103490770423824406) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1335435) (lf 3178765) (lf 765686709349597192) (lf 1335435)) (node (lf 123705863954589) (lf 1035927978913873974) (lf 123705863954589) (lf 123705863954589)) (node (lf 105016045559979) (lf 8855274910680699322396) (lf 105016045559979) (lf 105016045559979)) (node (lf 6107521051) (lf 8043681241621995257920) (lf 6107521051) (lf 6107521051))) (node (node (lf 95118293049477) (lf 3408183) (lf 101164465717260) (lf 95118293049477)) (node (lf 15503581351) (lf 136347495530507) (lf 15503581351) (lf 15503581351)) (node (lf 5570601027) (lf 8043600165833586163756) (lf 5570601027) (lf 5570601027)) (node (lf 15906676933) (lf 9150666034429723279432) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161191059) (lf 3359083) (lf 828750302701420570) (lf 14161191059)) (node (lf 8707655931444491223180) (lf 1035913686403563548) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933703852041) (lf 9150449850652492824628) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856929895) (lf 8412724223781565628506) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 85232590831888008332066826) (lf 136349643497592) (lf 101166479032362) (lf 85232590831888008332066826)) (node (lf 12550824083) (lf 123155503644748) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595529) (lf 963870381587464246) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121147447) (lf 1103489671851704356) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4630814725) (lf 3211543) (lf 891787498916200456) (lf 4630814725)) (node (lf 8265006124671624773776) (lf 1080966172666970123) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953559197) (lf 963856087936237596) (lf 12953559197) (lf 12953559197)) (node (lf 696349) (lf 1035933474257272896) (lf 696349) (lf 696349))) (node (node (lf 647215) (lf 3227973) (lf 6272613642368306118676) (lf 647215)) (node (lf 1515685) (lf 128649974677515) (lf 1515685) (lf 1515685)) (node (lf 55531042021443) (lf 8043681230626878980140) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143526567) (lf 1053962166686400588) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 99516071190675) (lf 3391859) (lf 7305658338692754096160) (lf 99516071190675)) (node (lf 11879702695) (lf 98966247735348) (lf 11879702695) (lf 11879702695)) (node (lf 99740291233317385788735498) (lf 981883680853753908) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 9150621013826612281444) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214830107) (lf 981870486713761803) (lf 104465953390654) (lf 2214830107)) (node (lf 9002857884217955877012) (lf 1026938372986011734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839151123) (lf 8855419040162426601526) (lf 5839151123) (lf 5839151123)) (node (lf 206716307161176) (lf 134703731900490) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 581639) (lf 3178789) (lf 7231790286609372577804) (lf 581639)) (node (lf 15235113123) (lf 109960223096904) (lf 15235113123) (lf 15235113123)) (node (lf 12953575599) (lf 8043744272225569259548) (lf 12953575599) (lf 12953575599)) (node (lf 6510288929) (lf 8855464081656258527296) (lf 6510288929) (lf 6510288929))) (node (node (lf 7600842271574581133446) (lf 3244369) (lf 101165002588180) (lf 7600842271574581133446)) (node (lf 129204361732267) (lf 1026940568519524363) (lf 129204361732267) (lf 129204361732267)) (node (lf 125357547602052) (lf 1080958476085788716) (lf 125357547602052) (lf 125357547602052)) (node (lf 2040037) (lf 1080981565829988436) (lf 2040037) (lf 2040037))) (node (node (lf 10256777044238822162438) (lf 9060319243) (lf 792723700276658212) (lf 10256777044238822162438)) (node (lf 11216124826914795126800) (lf 1053942378564239414) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436448837) (lf 9150593965840568942644) (lf 5436448837) (lf 5436448837)) (node (lf 132507192107185) (lf 1103490769484300296) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 103914386137229) (lf 981879282806915083) (lf 7305793463174249873470) (lf 103914386137229)) (node (lf 135802102669463) (lf 1117019161626607718) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544182333624451366932) (lf 900822185693216826) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17181884606) (lf 1103496271471706186) (lf 17181884606) (lf 17181884606))))) (node (node (node (node (lf 548883) (lf 3326211) (lf 7305586267904576503816) (lf 548883)) (node (lf 10671579287) (lf 837769595577647158) (lf 10671579287) (lf 10671579287)) (node (lf 12416622745) (lf 7896026204447548293148) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769431) (lf 8855419042361449857082) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 614411) (lf 3522861) (lf 828753600296828940) (lf 614411)) (node (lf 125906229436549) (lf 123151745384459) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557171361) (lf 9150638988642703196188) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772475619) (lf 8265105225299742343240) (lf 15772475619) (lf 15772475619))) (node (node (lf 14027071633) (lf 3342687) (lf 101165136855062) (lf 14027071633)) (node (lf 1351104630041640972) (lf 1117018061242564708) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8486466157489772093574) (lf 8043600170231632674868) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1071986469458690218) (lf 1117024657037197396) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 101715094462601) (lf 117657945825366) (lf 1071957877524906022) (lf 101715094462601)) (node (lf 3557187603) (lf 1035933477612863552) (lf 3557187603) (lf 3557187603)) (node (lf 1712209) (lf 8265042165009354391606) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 1103478676064174106) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1597603) (lf 3326221) (lf 882806691161735176) (lf 1597603)) (node (lf 106113677893785) (lf 1116992772206690358) (lf 106113677893785) (lf 106113677893785)) (node (lf 105015911211163) (lf 8043645193033766928412) (lf 105015911211163) (lf 105015911211163)) (node (lf 14698561690) (lf 963875879145537600) (lf 14698561690) (lf 14698561690))) (node (node (lf 774704907479523466) (lf 3391803) (lf 882782498684698636) (lf 774704907479523466)) (node (lf 12416508069) (lf 119852807913483) (lf 12416508069) (lf 12416508069)) (node (lf 14161584323) (lf 837764093791649836) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 125351037141068) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 12013756563) (lf 3162479) (lf 828753601236353050) (lf 12013756563)) (node (lf 1433647) (lf 810742501127651372) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 8265042163909842763828) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856897071) (lf 9150593986731289870426) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 102814874558611) (lf 819740903148535836) (lf 891806190613872682) (lf 102814874558611)) (node (lf 169328347856932) (lf 131951596798028) (lf 169328347856932) (lf 169328347856932)) (node (lf 132506252353681) (lf 1035927976699134006) (lf 132506252353681) (lf 132506252353681)) (node (lf 2040055) (lf 1103489671985922086) (lf 2040055) (lf 2040055)))) (node (node (node (lf 13221568645) (lf 3326231) (lf 936823495592640520) (lf 13221568645)) (node (lf 2617548835) (lf 105562176585792) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 1035913683047907356) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 8043744292016778559552) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1302673) (lf 3227975) (lf 6493992585651732906004) (lf 1302673)) (node (lf 1450121) (lf 136348502523988) (lf 1450121) (lf 1450121)) (node (lf 55531042086981) (lf 981879282807177260) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 1035951066443415628) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 99516071190661) (lf 3408249) (lf 891813892027105312) (lf 99516071190661)) (node (lf 12819226795) (lf 1026919681288339508) (lf 12819226795) (lf 12819226795)) (node (lf 129207314768067) (lf 1053941275965423668) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943823) (lf 9150666053121420951658) (lf 16040943823) (lf 16040943823))) (node (node (lf 2214830101) (lf 1116978478555529244) (lf 107764488273988) (lf 2214830101)) (node (lf 30239992635415) (lf 1117010365533585494) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698602707) (lf 8855446061760190873654) (lf 14698602707) (lf 14698602707)) (node (lf 2105581) (lf 134706147819630) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1630343) (lf 3309861) (lf 666609716570521612) (lf 1630343)) (node (lf 55528894275619) (lf 109956800512011) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819325103) (lf 8855401011470265925660) (lf 12819325103) (lf 12819325103)) (node (lf 141302345375905) (lf 963880277192048712) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 3288473613) (lf 3277139) (lf 882786896731209748) (lf 3288473613)) (node (lf 102816082649251) (lf 1080983764853276683) (lf 102816082649251) (lf 102816082649251)) (node (lf 56630687899719) (lf 9150548925446248644652) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040009) (lf 1035947767908483156) (lf 2040009) (lf 2040009))) (node (node (lf 118207768879251) (lf 85772108619804) (lf 1071957877390688292) (lf 118207768879251)) (node (lf 12953460911) (lf 102264782553146) (lf 12953460911) (lf 12953460911)) (node (lf 5436465227) (lf 837769591886659638) (lf 5436465227) (lf 5436465227)) (node (lf 16175177937) (lf 1103512759717183496) (lf 16175177937) (lf 16175177937))) (node (node (lf 846763051944411276) (lf 1053936877918584843) (lf 7674737355146901635140) (lf 846763051944411276)) (node (lf 9076653869361651925158) (lf 774704903452196892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 102260219150394) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105585) (lf 134706147213400) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 7674566185375712411656) (lf 1138821)) (node (lf 1318945) (lf 100064618512438) (lf 1318945) (lf 1318945)) (node (lf 136902151184537) (lf 8486322014807327686684) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526426865737) (lf 8855446063959214129210) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 1663115) (lf 3260721) (lf 765688908372852748) (lf 1663115)) (node (lf 10846928735012479320070) (lf 126452897726540) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9445602264933595545776) (lf 810742496564248620) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15772442787) (lf 8486484168583169130568) (lf 15772442787) (lf 15772442787))) (node (node (lf 1543675923) (lf 3391845) (lf 855766398881218582) (lf 1543675923)) (node (lf 95119232770189) (lf 1117021359509012586) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166964805) (lf 837768491838160948) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177963) (lf 9150566962934502342742) (lf 16175177963) (lf 16175177963))) (node (node (lf 720660063086346376) (lf 125354526933003) (lf 7674737338654227218470) (lf 720660063086346376)) (node (lf 12282405043) (lf 109961364013128) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 100061195894838) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 1103492969715548186) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1409359877) (lf 3260687) (lf 101164197330952) (lf 1409359877)) (node (lf 123708011454621) (lf 102263641767994) (lf 123708011454621) (lf 123708011454621)) (node (lf 855787295844155546) (lf 9150449837458353291292) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 794715) (lf 1035933474257207360) (lf 794715) (lf 794715))) (node (node (lf 385041) (lf 3375425) (lf 909804096448970764) (lf 385041)) (node (lf 1450151) (lf 123154631229524) (lf 1450151) (lf 1450151)) (node (lf 15235342531) (lf 9150422824656682041388) (lf 15235342531) (lf 15235342531)) (node (lf 16040911075) (lf 136347495596108) (lf 16040911075) (lf 16040911075))) (node (node (lf 29139004465171) (lf 3342703) (lf 101165405241370) (lf 29139004465171)) (node (lf 7449485359) (lf 963864888458526764) (lf 7449485359) (lf 7449485359)) (node (lf 14027399365) (lf 981883680853688372) (lf 14027399365) (lf 14027399365)) (node (lf 110620845065368920025317422) (lf 8855491117547673960538) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 120409073868947) (lf 900805696441352220) (lf 1071957878195994672) (lf 120409073868947)) (node (lf 101716973740181) (lf 123155503644756) (lf 101716973740181) (lf 101716973740181)) (node (lf 1080987069898670224) (lf 8043744286519220420662) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023639) (lf 134702523875376) (lf 2023639) (lf 2023639)))) (node (node (node (lf 11074183301) (lf 3277083) (lf 5682263784414951669772) (lf 11074183301)) (node (lf 11208532131) (lf 105558753935371) (lf 11208532131) (lf 11208532131)) (node (lf 35738356211743) (lf 963856087936303132) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913153249393756454942) (lf 8412697187890150195264) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1433739) (lf 3457353) (lf 7305658332095684329492) (lf 1433739)) (node (lf 58826892337187) (lf 1008923973335646294) (lf 58826892337187) (lf 58826892337187)) (node (lf 97926681115941660810297348) (lf 1080958476085723180) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16711999717) (lf 1117018059967332428) (lf 16711999717) (lf 16711999717))) (node (node (lf 810733705035423890) (lf 3506553) (lf 7305766425083811184672) (lf 810733705035423890)) (node (lf 16040583343) (lf 1116991673835913268) (lf 16040583343) (lf 16040583343)) (node (lf 1053962173196812426) (lf 8265105214304626065460) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8855513644349823500462) (lf 1103466580228128776) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88521223397517) (lf 819749693805658123) (lf 1071965575314260038) (lf 88521223397517)) (node (lf 11437512784544503578646) (lf 1026943870544150624) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569875) (lf 9150611981338590085174) (lf 14698569875) (lf 14698569875)) (node (lf 1941693) (lf 1103490773510832196) (lf 1941693) (lf 1941693)))) (node (node (node (lf 9740205138888510980100) (lf 3260711) (lf 6272568601973985820684) (lf 9740205138888510980100)) (node (lf 10773132750418740527108) (lf 1008916274136809479) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7084410014100092207262) (lf 8486484144393913319452) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140752589553824) (lf 1035937872303718472) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 5435957257) (lf 3178841) (lf 936830092259754004) (lf 5435957257)) (node (lf 6862972516324592599178) (lf 1026943869403299936) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 98531217821735768226848774) (lf 8855419034664868462636) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098570) (lf 1026943867054456916) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 118209782145171) (lf 94568201674796) (lf 891802892078989348) (lf 118209782145171)) (node (lf 11879686289) (lf 1008908581313708090) (lf 11879686289) (lf 11879686289)) (node (lf 5302214727) (lf 7379562420672666271798) (lf 5302214727) (lf 5302214727)) (node (lf 141303419117745) (lf 134702523580428) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2214846487) (lf 1116987274916986924) (lf 909834882774548548) (lf 2214846487)) (node (lf 9076653868811560468630) (lf 8486276978811053899804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 1035930175722324026) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249018081) (lf 630578720528236552) (lf 17249018081) (lf 17249018081)))))))
set_option maxRecDepth 524288 in
private def p37690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23a645e88e890b3258c42c535b812203dc188804701454d6603a821307d6060a9abc21301dd4bde0ba813aa46f4bdc175522d813a48b241fc057246d0a8603682a081a320fc068535580a2041c9665353823216340775351806a13ba425c93b1095169e3b185a6a69f120c111534d91a6208a9a5c94b1192231c244534990b623529a3c0750a721b2c28b53458ec216f29a1c53f0b794d0635c894f12514b4e96980d0a53f0d0494f533f823220e299ec8d511c725944714839813a0d34077407f80d2034441c8963104601fc00392a2a6770e1407752d581a24b540b64561813e158299cc075069e03ba99bc52b0b494cce103809326654cd61ec92aea66704941ec92f2a66300f4053532f8cca1982996c0690a4a13ea417c82f0145210e42180d0a65701a40b653298dfa153a91fc66b247d4c9e41388eea64b20e406853238712128a951d2a30541253e4b3894f0f154c76034931ca643209c44e531f81f6020e0348082a63b010403d531b81f60cec95752dd8cd616aa957c06925ba2454440829f002a001c95752dd80d220ac42a92dca5a74b4c15252b381a24acc114531990a2217295bc01b01a24adc406488d922a2232467c953119d4c5e09492f891bb22f446e4861922a2182417c82f01a120ee41d80d0a573109c06892b9035948fe06885ab247e20e298acb5b09114c4e97a8222a62301a407980a300fa4c3e413883285cf025417348b792ce22da986c85110d14c2e49d888aa61323cc45e883696b725644614815902a23ca598cb5b178a05145985307911a006c48a8812928f03444a3807ca60b14e42de495992b62562420c84101a123ee4b388fa916b0e541dc4821890a208445a42b5856a0fda981d293076d4c0611f84a2a5ff0e541db52fd8d0a48a2423c84712ca209297dc58f01dd30460838c10a5f301cc10d83e903054bc61ca92f0a5ef034495b8886910b258c442487d92a621f297ac869104f254c41352eb80da4baa979c06b01a24b540b952f1876e09ac21552ef92d222d2976d2930f99497e029925ea5d700fc03d5295a52a1f32418c96510614a7694e836e816b026405a52a78f164a9c48e52e1812a01b412d92e105d221ec974c965110d4b4e969887ca5cf08fc25340b5821a02d2972c06d25c1157604f855c905f20e44b1882ea59f03dc188836e9823026402880b097ff2ffc608827b191921e6028805303ed206604f858b0ab9205606888191085202e43c88811016205441188db259d20f641e80d0a59f4b3c03f48d792a6235a971c881122a236a970c25b05414b7e25885fb0a014b7603d800502d54b6e051836d1062226e4b2889aa5b3027c96bc58b01dd4b4696880d090a3254c42852d590a24b4e4a9883ca5a320fc92d816a9143205445052cf801213ea966c099016921364b1884ca59701ac02080fb259301ec963c0d1128f251c41152c59276217a961c53309d54b0604c80b2a5574aac43c52bf840a05aa95ec96310f1216e4b2885a91a7258c46952bb81a24ae642d92b792ca20ea95ac86504494ace4a38864838b026c0e252b18252060a429c853127621fa957c16b00f64ab642692ab92c6208a954c965108d4a9e4b4894ca543027495052a5902a2202498c96712614a8e44080d1102a2102950c3570605071e04d81c6a53f096c14f41c78262071a94ec0d11132251e4b18838903b20744a3528b852249b2459c09b038d207e40f88b284d74a2c45a426984d209ac3d0529b82fa0fea94cc7ab0f954a1694288b4a52f1f3c94ac3b92527255c452c967114922fe3d388be9037256440d88c309094a4608b824ea51f114c3f048bf873e0f2a132c2650071208641088bea51b121c1ef88bf115b25a445648a7914e121c40d88c2a51725a4451528987260ee2681cd030c8e33a2943c7b70fd94a164b48954a50716dc3405281847e1a0247ec96911f949fe21e843f075a0c021c6c95b114d0dee1c6837b01dd49f63b587e0a4f700cc01a86a0a4f30d5c17f527786aa0c022e9c5c90ba6170e26d801b1196258c40445b98b72036c2e15275804200d427450b7a16e0c448e1527384c609842205271887a110404e826106ae0c0218ec261063a0bfa91ec4bb247949be04f859109761582936c7a70822112c1e4526b831a04a40ad5269888e1102933c7fb24cb11343f0526381b603ac125526180ee144c3e18510a4bf01c408781990119497646c925b9276214a92cc51324af1b0436487a0a4ab11141d083c8a4a70384073803884cb098c13287a08c0b1f0c30280770b22144a928c0770b221442927c10f0426064c124524d825e1782925c7950f36181a924c5770b51243608782130326092a129c9631219093612980d70499491e3d187b70fa5491624c9243822a0e3a920c5a511a648fe4b188eaa47b027c2c885588c17182c3cb86048cef19dc3f0523b900e1f8291ac09f096a48d291cc58d00ee14cc2598512a46f01c40898541011948d62c58558a46717642ed879f0f220f24918c297051200e2917c44f0fc148b61ac8302a457099c17f52298f9a1aa4913c957123f259c48f52258f3e1e5c20582b107f5488e2d685b501dd488609c81c29e4f488478286131e4d488630b861d1ddd487e3d787cea43b0d9c3b4521b87321164214521984ce0d54159521786ce0c4a90ac59d0b423b72909c4f70a61) (ReplayFast.packedGroup 6 0x1f28e0d41b238e14b48e0541b8a42149c8e150c3a1861adc85c541986a61dd4a0bc58f0ebd4d9e0989366a82b085c09881c0a787028c9e18224a827120c100807aa823102c0c5540f84160f640b552e181fa0d0412d92e0a81b175c31a540b825608440ee81c0a81303e40248571014d4efe39093bea80f07040e281390c69501602e92cca807010403e536b8d3e4daa369c6cd0da61e82a00c7c10fd512fe25f84bd0f414ae604a834325714ffe22983c8a46f02541a18427246d4ff643b8812a7f74aac15051cd92121982889d1132399126e99984e88933126c24c87e0a7f3163428953f786524b329fac5f502d94fce3a887eaa7e3195411253ef80ee03ba9f6c257263a4aac14f53eb873e0f229f4c5350a254f9e2bd891aa7cb01cc10d80eea7c7016496653e18f7e4f7e3fc87eea7bb00f4295857127b701f4987d30f01494f660ca8248a7af1d5c3f553d5891e11fa9e9c01d25814e4e1a0825b012a01b441e884110fa22349c9535780e64d5a3bfc77f0ef21f829dac0f327694f4631481b0a79f042c02d8325259911a623480eea5bf096417492df05014f360ae8165025a0f229e5c6970e354f2625584f8a78f04a40c5536d843601cc9b653c5830a00d428853c39062219a9e0d33309d94efe348871aa77b212441953bba5ea08929dcc57101494ede1e9847ea76b00f49b053b38b1a14429d8c3b7114a230424253af8ce608929d6c16d24b620429d5c58d0b754ea63bd87770fc14e9e25984e8a74b14bc041530d8cd217d4112930d02d94e8e2fd8172a56b246c95a53a182a20a1c01c539f8bd6052298cc16d263206ba9ced38308fd4e6e0a49399909620429cbc71b0d221a7c14c539584b64af44429393853e0bac1e99391884a11fa970c30d007a4b829c7c5ff24b14e362f886b50a314e2e21281aca713209c03e53878b2a12cc28948a391f2228a9c2c47f0f7e4e0e1af87eaa6570fa49955381895613ea9bfc72306594df610d832f8252060a195c32f0fbe0caa9bdc10925994de6019813307960a629bbc5e902914dd6212848108fd4dce05192d310654dc625984eca6b3016405c5353821a16f299bc72306614cce25c84b70f414cc6104891aa65b1fd4923532ba5f206240998441265311fc1af93258ff24c6e3df87eaa62322b445152e185d24b4c44452df90e6222296ec33b259703dc023831125950ff602f81608167016405943f587ea1e641fe52dba5c613ea969c82726c14b2e04892daa54701b495145d380da4b4a2e8c5d10ba5496603b9258901701bc405496983fe4b2a302c6050c0d259e07f933692cb15ec96e4963812e4ca24adc5890cc5254e1a3933292a3160496f494d81224c424a4c07726a524fe0ff932a927b07fc98d493b8af24cb249bc091266124d61a092e0810301a4040407d80d201f20d6c09303590a7e036829e814f024405340ab812202aa174c09505d106be04981ae8363024c0d844fd80de13f227dc06f09f5028e04880a28a9b025c2a644f980de13e2280c06f0a0113fe03784fe854701b415142a780da0a9a152c06d054905ce035817282db01ac0b6416f80d605ba0b8c06b02e105ae035816a8a97025c2a540a581220292054c09101510bae04a82ea8a9f025c2a7492f832a4d62495c95b125522c64ad88b09243256c490489192ce2242407c953101d240e4a9890290e7254c439484992a6212248dc963264920264b1880891c3258c49b48c992c62382463c8c9118d22ae46488aa912f232444b491992362462496c9491269249e4a4892c91bf252446f49239292248a47cc96911f1245e4b4892e917b25a449345d5917a175248ac8bd127d244e45e8916920f22f448348f3917a23ca468c8bd11a1242e48a893c90ef245443b48f7927623da47ac93b11e9242649d8912920b24ec482486b927621aa40bc965102d20364b2880c919b2594466487192ca21c23c5c9510f1523e64a6878a8ca7242432948f79216194a2eac8f90ba923d647b85d4902f23d42ea401b902e006a409c81300352046408801a901f203c00d480d901a006a404c809003501ee07d806900f54a7e036929ea57f049403592bea68f16349a35277813a49da93cc09d24f10c7604e831c8ab3027c2ac40b9813202e21e6c7a707990f3e3d383ce8ab7027c2ad455f813e157a159c07505650c1e04e830685ff027417f4301813a0c02181c09d060548ae04e922a860b0274182451380ee144a0c1c073030506260398188831701cc0c5408d80e20232058c099016102de04c80b6830f01cc0c3418580e60612359c7a50d650f2e3d383ca87a31e9c1e843c98f4e0f223e9c7a30fa5488604d92208387026c0e141c18136070228ac0770a29145e03b85168a2301dc288531783224c5a92ac7a724a9494625d9250a43301d490c40b383d202ca9b7c7f90fc14db61af92faa62701cc1098195030501ee989807aa563084c039818d25614dae34e8038912b252444a536980b24b02975c0fd25d54d9e03982130326060a44dc33d0202120c1b648879136221a9b2c051020e4b02059c099021202ca9b1c6b109d54d7e049935ea6c301a403d535d81fa4d7228cc0770a3122ee42888baa6bf06c442f82eaa6171d24440c7f70fe1217e985885e90c3045c2de44a590c2220224ec4a50fb21272889d18f07b2444a9aec20b255d)) (q (ReplayFast.packedGroup 6 0x2752535c8b10c8a19044e54a43805a007c3d38162942f116450b4a39813e026c89e4a1d8ff626f250bc7fb14cd22c64dd802d01ba060c0c581670132026c5218a39143a29ac45887d9142d29ae01680dd0306037c04c809b08fe296e227823703e929263d7839907724c441ef4a2b9572187457548b19162113c11b84a0943b026404d87df142f285c0fa48b191621e9c94748b1949222c422a89dd14563f243f049dd8132026c11c81f49163027c50e88b1281a299c3218a5a91631ebc1cc8099013a026c22c8a3b234e42941ef821f115e22c40f888a5118604f424283b9061a277250ec09f281a28a43218a1c945728ac30e8a6108b22882515ca6b08b228aa524c09d013644fc8d68427239d28ee3d7839908b24a3251cc02d01ba060c52189bb0316037c51d87df0fb21154227845308fe28e2521c099013606540c881f09473027c04c801f013a44bc51c8a6d13fe11648d390a505c20c3c590939722e128ee04c809b1402285e95881f69403026404d81f4937700b406e81830316026404d8a3b137629240c892b11402295489787d903e9280651d89bb14924ac404c809b03ea28ec4dd802d01ba060c52481551402285c1c9813d0316290c06f844f077211fc4558961243e1874a8a4a49805a03740c18a3b1376290c04c809b03e208e43238a48a25f1ee43e94a3ba25e28ec3fd80dd005a062c8978a3b2a2619f4524915d14aa545ca8cc099013644fc85781cd22b5544e06e802d0316060c8978a3b22ba295404c809b048a4ac452495132a2f1874521515d8f7220043e9512f805a03740c1841b225d456686681d5211145560e581cd20d944be06e80df08fe00b40c593e10c962922523c7b90fea1f4a51dca3b142e00b406e818b01be11fc04f809b225e291c89ec5d70c7944be0e480dd005a062c06f847f01a64f841274a47813244bc8aa8459227a291a8aad0a5039a455289ed12f013e4f84524822122b218c48ae512f813644bc89e822108b254569f08a48aa2743bc89f81d1215d09be136826f0f41544604a83391081543e05a845525810c8608c85be83cf079c19080b8aa1b01b412b8808a7d312cc9f4550b8b0612c435b8500aa13049496a5507a91a1582a82c0970b02246aa81c347041e20f2a80c25704fd53fe0ab83d0a9fb199c33054fb82160c6c96654f9843210dc0e054f7822a53d610a80eea9e7475c29591e4a9e3165428b54ef8efa53b62c685bca9d708541a8849308fd53a602a808c9e8719047a154e78c823ceaa72c6ad29c7489c3e654e18ff219e2a6fc5030071531603994c4a953175ca2f53ef8d0e1aaa995d4b701de026c2204a83950629bc26a8a9a9507135c2688a82a653159c2b1906ea62f4cac21194a9042a0924229825126520b3c1e7931703ba110404e87bf0ff24fbaa6ecef929b7190c75d54d98c823d02a6bc64d1da55356a1b8700a9a71d9ca66c81d12b9530ea25921ea9531e641d094a8a657085412482510f721ffca5487d30892530ca66879f265553466dc86411b99533e3208b64a99b530c3dc94a9042a09443ff824908921f4c220809b036e4c4c9f754cba83a13e2a64c5590e39531e313890710594fbe23b87eb0cf2182c2c793eea987085412887ff0f7202743f5867926da530ca62c0770c15530e3fa87b9042a52dc30585950fd5530608b810920e952fe01e8567014952f6318854aa9771b5c15954a9842a11fca5480d904a152e63cc879f0c0d06b6102812503594cae21a932b0c0d4e7e026939ea96f02741ab80eea96b03f49b054b38bd6188a423c52d0bd6211c03e54b1823e049482f4847908e0522a57c13711654b5603592d4a95b0c3412d82e6a957096418782e6a95311fc1af94a78ff21faaa52c6990f8a1e82443c33906da221c17354a38672096418582e8a943085c098818aa9131644a44549f873e114c1e5549d843210dc1ab847ea93710dc93c54998652042c96654978d0a1aa2a4ac1550795524e16881a4a9230a2c1e4548f90021f82a46c5d70c6d059609581c082bf0594010815ea9171c7c3f054898976144a3fec921126513c63fe87e089cf139c01284f0a90f0174a42c4b509d1520e45583b6a9031e74359547f87421102a3ec091012a0c52a3dc295079d51e620983d0a8ef05f43e3860ca8eb112c14883d0a8e7201c33c547190061f82a37c8030b661a02a36c44b0fc151ae1cf83cca8d3112c1e5488f922e223aa33c2f524d151963488714a8c708fc25054618f8e05f4303545f837618daa2ec8050712129aa2dc9570f9d516640287e0a8af1a543498038a6771e5c31a4703812e0254381437586ea4ceaa2ac4470fc1514ea24867ea8a31d4c3a880ef28924a0aa27c75301dd51363d687cf28972d6c2435449847a08bc0774ac9843e19fa18ac36706292a865648aa0a88f0d7c3af4ac98c9a2b22a22c2910791510e22b8486a8830bd438b543f85ea10eaa1ec395085950ee1308300a873025c04a9432a86f2564499543586fa127aa19c6870e0950c62c9875ea85f1efc3f9542d80da236c46b92a5107a0044150542b812e160c48d5429813204240775143821a440e02e92c0a20344041029428a203440c880820d2285440e1058207041e440aa14c209040e447aa13c83111a9509603585fb12a249740b9542383aa028aa10c6970e29507e27d941da69a) (q (ReplayFast.packedGroup 6 0x278e32489e2a7a7566c28d80e701aa569c03b959b0a36039c06a852727a5569e2dd91e4a3ab14848ea559d8a3655e29e9c5bb23b14ef606a93d2a26707549de508da11a44cc0e89092a11b07540e5908cab37569c295852f2b3a166c2d0851b00ee47e4015801d2b362a9aad3c4f52b4e56a6310861b15ad569eace807100ee413aad2c49104a155ae12b956aab3b1684ace859b154d568e015801d0e4a13aaacec51d0a4a148c038959d20915686073802b2b21567e258854aaa130814a84445b88b610a2acec02b003a146cacdc6ed09d927f64fe8a1304f62c52accc8a5076d565e34286a694cf299c3e8559584f61ab2ac9c6af09d54ef605293bd0291564638f855aab1f55fc81c541f8032001ca0f558d808601f4ac5c4dd119a2092572c6f315c955fe292852b23a1509ea1380a493371ca43f044f5aafe13d4ac586f3133616844d5558b8dee55fc4c653b187264ec2815c07700ea01c4291852f2055562645183b689eb4cb421084f4ab0f44f4a4b496b80ee01c482d86b7209d13d6ac0932d01ce038c06a807700ea01cc03882510dee0b5416786e70de61704ac390552256468c903918122ca47244c6833b12d6268c27a8968ab0f266c4c6861b132556164cd898d0c2a265aac1c8cd09b5560620e932caaff1084996501b80ee01cc0389059203617dc828557d854e214c0b9557b81c60354128844f049555e607380d50b7555de9d485c0aaeb11240dd81f2aae71ca414a9481a9020f22ab8c07500e60e7c1fd508f81ce0354847556f80ea01cc23683f4aadb20a446c852509f2002403e556b86764a8a405c80b05414a361028207251955a63cd879f04e1559e223843caacb12ac28f84f8aac7095cab0c3490541557e2d29389a71223baaaec051020e0232aadc5770ac6152c26d88cf11c955669298512aaaf165428955558d2e1c729f9c7f727e5554e25a8558aaa31f043f6554f901e2224174554d867e03dc41e554b8c6206c2231c20f0696118aaa4c205024a05caaa3c06b041a2102aa2c5d92a87130c3d05541831a0612a9fc341054d54f6105817286d3025c37e825b25460a8449a888306d2245439f553ba8961f42a97c1e502c954a6a9795292a73383c3268e00aa5354a49f087af08ea54e461194a92a5954e6a9487af27c211d43278dbaaa6f19e4a629222aa6b1154a99c1f503f204ac459552f884a54b4a9487a913a2175ca469325281a164ca9755318b261c3c261855aaa5f4f84992835f0ff219f430394c528925052a96d52d0c86190475e552d9df654ae3268ed0aa531eb4777864d1d8d549e20384a0aa4b06a42154b5796ae2cb40a28bc0aa4725dc4c98145130154864ab891f0d4d547e22187e0aa3b1d3ca8dc7bd0fd554663e387a0a4cb201c932440d8f7610343e9551789aa545634386a6aa271f1c303546d880a527a9fdc7c108da3f22949c4d30d4d0eee9fd89230d521e0c3c387cd25260eea9fdc8a912ba0eec3c287cca6031f7c3eb9300a7c71f7c0fa93e303e54f2e3e38602a72f1a1c48e89170dfd1396397868b0dfd138e27184e500714d4620b808b03454c460109350a51f017405c51a7813e02749e55171a052462c290918ca2b3460c8c786fd232d45564908944a2831a1c354913da9062492898c099013a1ca414a8332a25b026404e837d21e30a2c19550d185160f42867d3fb00f9433622b87eca197112c1e4509189624ada847c7730b81422612284a694d7193c847497994d625e44e19089211f1944546508994d625e432789c3939619344e1497993062afc3268978a10f1c943f04a6b8c9629aa54cc27b25fd29ae5358a5b0c8e2652535c6471395296e04c809b14b5299e4ab88a51169291e45589610f9d28ae3d7922894531aa450ec9231151285e04c809b03ed260e22780990136260a1c6c38d25fd26ee17089ba93a3027c04d86389377027484389bb039a074486749bba10e026404e90670396423a4c1c23f03e925e654c8647151922c64bc8983028a265220fc0dd005a060c20f841b083e037445889d1005a062c51c915d13b2191457e441f883e2744458802d01ba060c0c580df08fe285c4dd842113b11afe35f87a0942f291c4ec864514722bf24eac451145526ee0ca819113a9107e4dd80dd005a062c0c189d11452285c4588645083d26f62268099013a29aa4dcc92d1171107e4dc89d908b226f450e841e945300b406e8a390315107e20f912e942f2bf45148a1708b244bc20f8a66a10f026404e809b210e44b40ea90ca903f0f7c40f87cc94d70df41984a3b8d0e1aa2515c28b0665275604c809b212245624e8c0dd005a062c51c88b11376060c0b389d514d628a44e883991476422422b90b314562bae3d78aeaa1671fec122867ca1130374016818b1472060c89e8099211242441228a2b21e207448595091a2aa43440e89090a113026404d9141219a422451581d5048a44c251dc9bb1162274451487af0732059c06f80dd013211fc533845914760f7c8aa842b116e22ba8acd159226144f601680dd0316115c852c7bf1f931fec3f74aeb87be1f3c40fc81f12c129b63d3946c93ab0374016818b147222c40c180df03224ac4536847f0ff619f4575864513a92bae4e88a2b2a3129b601680dd031628e44588a6d13a24f843258aea94db00b406e818b116219149f089d58c7e) (ReplayFast.packedGroup 6 0x1dc03894c500e6413482790170cce17d456f83dba36e19ea1e3d01b298a01dc03983c707b614bc89285f5132e10840cd8ae70cf6188456f43db80ee40ac0399207238e449c07f857b0676083416790f700820f6c8be91630cd625cc4b443db81c6035403b80670cf219ec403819b049207240f490bb01220c4441743c7a98a01d403985270a4a468c8958ae523910f0e28d80e701aa01cc80083c72b3a0f0c2908527207e0f6c80490c887b714c41e1851b12ea40041e3959d0a42149c1ed94c50ef62b94875477b8a36149c290903f20090f6e81f80e701aa01d480490e287870f1cace851b01ce035403b80750786437c7dc900887870f1cace851b01ce035403b807307863e3c80490c6878725d480083c72b3a146c07380d500ee0f6c87391c11f860f0cad187e10ef616f2804c3c321d10f6e19d900101fa14c410683c72b3a531495783db07ae40242fa89970842105c57392951419402628d807721f63fac802c3c30ff21f843bb95a695cb1614033820d0bf625c4571c0fd0676246c96a8823000a4d821e3d0010a62531428d80e701aa01dc03983c70b82423c5718527222217d45724ae3a98a01dc03a807323b644548c991eb0bf61adc3728ae2878f400403b89750a3601d4038802b003a0f1c8ed852123ae4d8c16d43c780ee14c4a62851b01ca038c03a807300e214b429391d121da46e4888918d1f9a568c07e820d0bea0cec9579335132e0b6c1e991cb034a0914358847f0cee111c1e350018a62531428d80e701aa01dc0389001207240f42f9851f206e16f403a8071205201dc81c802b003a1dcc275901320814006ace9001078656a4401867d033643d49d443c38fb20f0c33e50018a62531428d80e701aa01dc03980712016400480785fb0a3e40242de807100ea401403b900b005600743b984eb2022404e36e902095cb146c07380d50b822b7c3b0862115ca2b9a803c8070fc2125c33e497580e225d480982d5200d404e4ba90130a4e0b54877501380ee0b54876495f80ee257c87090f292bf01dc038895f201525d64ba901305aa406a80fc669203d408635b8ae2a0271f6428d80e701ca0354013801d0efa170433e81eb248a11440b149758a62531428d80e701aa01dc039807105aa406c8109039202640f47b4851f0efe40dc2e095a30cee06944ba5021a036531428d80e701aa01dc03980710efa1704abd91db22223f3429685f520424742abdd01b298a146c03980710a42149c81f911523ae17ec810d5a30cee06944cb501b80ee55ec80d85270a4a479280dd1db0a5e47627f8cfeb0a5a3f7a7f6d4c500e601c48109055203219ac2fd8ade93fb0b548eb453193fa14c480d8fed1fe2149c3fc95930cf956ae12d92a2ab270f0c8f443c7803a00a41e382989fe3146c2908527207e1fe4ac98ff0a07f40fc7f155938a36039c06a90e89fe3149c29085250a3600ac00e8ff12b264802972c34125c9568e07380d52b4616f27f6d01b0a623fb44fe55a781aa569aad4c0d50a36569e07385bca41329741b38ad09fdb1fe428d80e701aa01dc90591dd1fda14bc904867d078643a2ac9d5930fc10f0e0cd8027003a0f0c0f5815aaaf701dc0389039207a148c81d501b93fa406c298551f89d24112819c51f20654f4e39387e0a5bb21f415052118f5e415e9769288a07f00ac00e87a509d9406e28d80e701aa01dc0389059207e414429190572036200c2de501ba036531433e91b78336265a87ac027003a1e9c0b04b0383760e9c21e4aff95062a242698ac092d71ddc2de4675a7764c72298d1b70a6213d4585851b01ce035403a80711576187c33a902d201a412428e84d520aa2bfc2e0908f0dba25ac58146758a6213d45858abb0c3e46dc28d802b003a13a429085250a36039c06a80752402467433a90f50b8146de29884f51616146c07380d500ee01c48068abb0c3e413c8fc852b09aa481c57f86ed0b8145f607180d500ee066c1258251039207a424092dd217543e64ab88a5251140ae03b8075234240ac8cf50f7a2fe14bc8be50f3a1f214bc87d49fd80e201dc4fe900b0a3643ec2968b1f21e543d635b86e516054386293852521fd27f628d89fd0a42149c87050e9a75216f2870c02b003a13a487b49fd80e227f428f9009201b146c58fc02b003a13a24fec071201d278e47c895492eb17dc4cb495fa01e148c8064919843e067a298c6650a6213d4acd95a90a3601c4abc90548a63566c28d85310a4e039c06a85bb24211ce61a393348ceb480484792048a6313d4ad493d313c64384acd851b09ea039c06a807700ea481c7f591a10b82423c3be920d238e0d242988b19059e1bb48bf867522c6066cabd93a88ceb010403b8075234225d407e834900e6449c07280e303fe24f44b489af266a4d841e987390836105c8f88823163e4e544fe847f05ea46da298c07700ea4684903877d238e03f403991271fd6039407187d112ae25744af88a511be24642988675008607fc49e864b266a0f4c1eb93a900f647c41dc83c3090211fc22489b2a1c3566c28d84f501ce035403b95a9240e1b942e050db900a547a4f1d59b0a36039c06a807713c616ec87c49e3a7a6566c28d802b003a1484abc90f509d601d487086a30d62436c020825713c60c241408871104a0b54a5a90e893c7035400e92cd20ea278c18882d521d1)))) (q (q (ReplayFast.packedGroup 6 0xd44a7b54018ff219f29fcc04528454f7607c93dc92cb040c4b249638b06258a4adc20f12b525460378950929b00f44a650398aee40e29fbc4532929403e022900ea7eb084caa053d386ba52ea9e3c10d2a1d4ef62089474a77704349fb493781e624da8a4c7fb229145161d09144a6e71c84a32431d86ae0c72898c451226144be3ff912ea6c70554a3653178fee5472943c7f5250d48ae1aa922a952f194454b52eb8e1a0c8c9014abd952e193455e455f8e4e1c7c90192eb01b602dc96691c5004a157a975c7270e3e480c2ae855b238a009405c5203a33e480c9665273a4e6016c14c52778dca1bd42895245a35e292a905c55d0ab600dc260945f0609480e0118025060203b42ad51fb8fae1fac3f88797086e18da8f7c6b71015478e0dd8638a38b1f7c8dcc1bb236f18dc3cf8440a35f024c04a943ca33f036406d8301006e156a8cdc35901dd45f63cc843aa2c709ec18b5161a2c227cc39089f6a2c31ca43918b10a2bf0bb40775157874e0fda8a9c64d140945462cb8680a29f4f2c9584a09940a1934504514b88d61fb28a4c46d2aa14516222843aa26712fc9fc5129a86e1f3a893c769224b53343e8512181fa202a882c79f07f543ee956807ca1ef124498b50f5807e504a879c3a1088a10f2876c4ab09f943ae0c493c7034d439e08680b6a1c70c2c44d50e18b260d64389875e9017507c40550df84b654fa864c7bf0bae180a628c05f02c52c5e3208b168bfb184c2e385fc962f193c3268c50942b285458b89d91562051426b8f8aa18f2ca4592861f166942f684790938c8219345d6508f977a1914594508d88820c64938501b807a406a841c257068e0a7a82cc0530252063c0ae505197ea2ff426b8bf6a0871a6c01c503f89664eca81cc4ad0ac6152a815c6c52aad40863899506a03f044c2a2808ca03b099c93b501b81e64dca80cd40108fd405e2289572a02b115440193d2a02700fca5a425f84be0aca808c2f506590a0e12b829f050621c443d500d80ae150c046500b8f561a14a9087cc963f278c3e643c38d6e5582072c3c301ca01cc58f85270a4240348914b1f80e601c428d90190a3e2c7c80a40a383aa028a804c1df0385401e31b856095cf075c112431d885e0c72572c1ff02024b524fec3d329390f0e80694c507860394290852700ea467490189fd15ca506a1edc0e701aa55da1e1c3c301ca17dc1ed896f298a1084573861f201125be03980770c16265a1e1c3c3027a146c039807112de067c58f8993209213444c8496f80e203944b790550a3a4034824496f8a36039c06a83c301ca25bc2dd50018fee1f824b7c11f01c603540388027003a1994a629059041a16142fd8b0b132e215c11c8913139a196c31481c3203a07449608ffe87b701c44b780e5201a0f6c81e4ff18b7a543ca38496fa01a25ba5add1ed23c61bf48d74b0b841a2b7e2fd816c92df0394290852723ad21ce5ad87d081cb0f0c039807701ca4444038813d23b6068ca62900b23b9039680680e489930c4412b833b2596028c240883310e621f4a80829f07660f4c21140a38622028a072c4c916160f0c03b80e512dd25ae32689908caf0d9c24440e58a36039c06a896b2b3a01dc7f8900705aa01dc28d80e501c601d40398067238203f47f88adf224e468408f92eb0676208c4268859281e47c4abc86772002482c8a4820901264afc48d816d07a6195c23f842503612b7e03b851b01ce035403a80730a5a44848cd811f25d6208c42685bb00ee01cc89080752336503c8f78677200247ec8a2820927e925be4b7852f0a5a47da4b7d1f90a56481a27ac1ed0fc1132603b84f522ae132416a915289930f0c03b807309ea441408f8075229e455c58580e3004e4bac19d8823110a2134a07915f099207244b79093211a53e40e09151084a52b24b7c3c3161613d403b91572022132603b8073220a047c03a914f25d6208c41292a9007e146c0a48b1f22c2134426482cf229625bca8644f5961601dc03990172026406c27a81ff224a14bc89344f596160f0c07d803f00ee01d4039901f233e44948e2811f25d6208c56f884d0cca24fc27a9206a03f2c2c1e180fb007e408456f501ba0262c2c07d83c3007e01dc039901f20420b5480d9110a0431994acd407b83fe01ea80fd01700ee0b548ec501b83fe2b7a80bc07700e6405c0ff82032251405e28d80e701aa16ec58583c301f600fc80b92d310d1405e3328b0b01f60894809c3c32022075409e807300ee420c03890bd033e42eca62900aa02307249de500b8bea265a585c07700e20f0c585900b209d403e0ea80f50149402e28d90090056007403b80710bd6547a804c07700e6182c559500590922172800c0e3004e078421881c09fdb011407a9132961701c403b8073202e41442fa904e89eb185430c84f516152bfe28d8afe9f1f53343b2493d87b224f256fd3bb26c125d6411936092e71c242ad49718622029a4b4c95d0fa1205640a85a892bf095c14f482f83be4b023bdc2e1243514c61ed90390a5a47421edc5270a3e40da1e3c7ad0f9d0f0e29894c500ea01cc03889750786406c4af83c70ef616141ed903520aa40648168105067617ec4b882cf2a8e409c9528257053e0f6482194e101c603547f6819b2b490f6e3bd94c50a3601c429185f307b6561456f819b203d0f6ea6283da8ef7) (q (ReplayFast.packedGroup 6 0x302234ac695060158c66d8863f1b6558be672863f19cd58b63218c4cac57367c3218db0ac53172c6715627ac4e18fc3228c62ac4f3bcc3258c609037206c3e655779c92352e3218e3482a7054cabb8d4aac2f3bdc3218eb8ac233bd43218eb69a97352c0a99600a9c7538ca8a560f8c863afab00d6010c8618fc75a56079d72192478056019d66192477955fb9a9e190c69e55f18c9e30eaaf6c5c71e3d31ee3278c7aabbf19043268ecaab271934ac955c5abd61572aa6c6410c9a3b3a34ac6952a99568632086471e6531ee320864718f5564e3208cd69a97054c6a5957790325712764c6411d91516e1c9894f28b5543e15895769d93193469f4d4b82a6157a6a1c6470c823cda64bc6410c8e35922afc6410c9a191c764415382a61f5c3ed87270e4a157c98b95dd2a1e47146a58d4317ee302c6328c67182a325c6364d4b99da355c7848f0f1b723c5413d87b325f9350eafd96112be1325e3d99600992719446694c599a7a1944605455f82a61c9439387db0fae4c5ca8791c50abe193c6478c59192e577c649455f82a61c9c8e287d70fb6543c3278d431a96157c8fdc64d18b9157e3eb95dd262e157cad0809f2b261a1c13d864d2bd947168e2920b0b2647eaaf6cc572c1e304aac9c7d72bba1c943ef95932c15352ead0809f0c9a1c9c5fa8d4b0c8e3362ac9c1bb295207dc6a5813d1e4257b26a1c7d70fb6543c98b87250a92350a6a5c7d7037a4714a2891fa9a87350c3268d4a9a87350c3268c092c0e47144ab82dd2c2d543e3db950f2b261fac2ad9531098218dc21a87a0ac4b193462c56238c9e2fd2b10c64d0c9e30226a1c64d1a85587627b86192c3906f60de84790c6e1e5c3f74c1b8c8e306ab0ed61d0f9d587e45e8954ac3b257449386b8a887087ca21561b8d0a1eac914561987261ecc47c5617926250ca50eca1d077958563e283faac2703a4124560984f65766aec921ea6070e4c98187ceabf31f3c4ab891f114a4fbc2f683bcabdb191c87c8dd2ab0b11240dd95f89803087c2444a298c3e487a0a9c1530fee4c5caee95850dda3004af68bf718d2319c60a8c65181609ec3458a292bf9580e3db87eaabdb054cac286ed1802580caf687f72bba1524b08960d0ca21a1c6698d9f2c123afab08d3172c1a1a1c3288cd31d72367c13d960f8f6648a2b06c6511d6d580e3768c012bf7194469e4c0182a656143fb95dd262e193cafd960318b230046498c21191e135c13d8685072644f435556038a921fdcaee9585262e580c3fb960b0c9a1a1c5fa8c1318ba582613d83930f6e58241db5603ac161934b0187ab18ad582e3268c54abf756143268c08ab0b1124afd958524155826454892d0fd61cb437f56079a8a58163d587ccac07193c3268bf52c0309ec3439228abff09ecafec393076d57ee22491b8aa871304aa14f218c26187479055f98c6e1e443f0557b8b2603baabbc7c522ad0cc63cb863682a7111c0a987f72aee55eca2a84770f2218dc21b833118a7314cafb8c4d0c92318aafbc64b0ca23ad2629c64d0c8e193c62955f580b64b02af9cc6d2be3194475f55ef9c6a194461955ed9d761944634557986c20cb2198c09f2b0a156c01580ef06ea16dc19894292af157ae2c58678abd3043496044c389861a82af3c457090957962c585930f01578e2ef81bf0c6d57862c5855aabbf135c80555dd88ea556e3e087eea4a712ec2c8855a82a7111c0dd8637236e1e442ef84c105e2556ca2a855b1006036c0759253015e07dc0fa815304a1550625a9540a2fb45f43f755db8c2631c2aecc3932605453e8a7860aabaf1efc3d0554b889a552a490c93312425452a61c459298557563fa950e950b039454255d3806600d418380ed0ac156ce07480eb2b6557460d4943cab9f00d40128160ab9b00cc45955cb843e121aae4c7a30ffe1f82ae3c5d900714c5698a87ceab8b200c33c4917922e2502ae1c7af0f9956e623a95b8ab831fe4a8d55bf8b2e1d92adec7fb0fd556ee34587ab163d56e63e087f2ab6f164c1ac95b2ab6b1ef436d55b3860e00dc2b051298f5644a42724ea78c3a187c7534ea98c3a187c75455b18f361e5430143f987f256be10b95ad8262070aad4c1170b81569e98187d0ab4b185c3108e8490e721cc24455a3a49a1e82acec039075e566e2ed87a0ab271edc9f947fd8d0e1ff4a8b5585a7e61fdcab9557b88f255daa79d4f3207913c63d184f0aaf3200c33f55778fee1fbcab9c78d0fc155b628390c8a1d743ac0d2556187060cd2a47c7a3291d09aea1e826b25fd1ff63fe8704aabf13dc35c555b889a5162aa6c2610d65552e1be8334a1f343e490f4c999932051478b5547842203baaa0c28d0d6554fe30d861d1d5954860728a74aa3f022c0cf551d84ce0d54183550f8f6e1fba74dc61b0c3a183c74d550d8c36183c5d055038c2e2eeaa80c211049d3eae1bf83349f533ea433386731f553ea67d4866b1fe953f630d861d1a7553de07f955ea78703d49e153a1851e4e82986c20326194ae610392b8a46f081c91b537982524de2810c5932041028e08080a2a9df03fcab654bb895a556aa5ac5d728c152b6048954ca92b01b4a81547581f60892a36c57b29f9509610694248bfb1eb42fe50118e4640424b8c04712e15196104954aa84708e433e541f808254029dcc0f92771506e08c94eea827) (ReplayFast.packedGroup 6 0x3ba47798db30d0e37042e58cb1114635423dac6470f693c963d7945a9a830b7439687009a0b160c2a547b58d1a112460081bb19621ed4682966c881311ac22487c1036e102480e4d059a823414b214d418c7e3b9a682c7ad0c2e341413d96c49a0b18fc6724cb18d1a11ac1d091452d4e098493647b588923004b5e967e8d1b467c34696bd08924c0c3da8d41200232c46828f251baa09ec30995d8996337043438a1d04f633d465886130b8e516a50ed5f90bce17a450e4d41ad7a467c3468d4126051ed6b5e84491e9634247948d6f04f61ed48008dd8a6073c0c7838ce71aa25b1c774500188ea1f040db840b20391a36323919f2d7a400434694832d9218fcb36962f2d723b9c13d87af0c2e4c0ab64c7f72bb9520e22481bb2ca21924b278d9f1d620e4c3d786170f9e2584669827b29051a36b5e919f20021a3431f966d2c8658bc77396c784f61a1c3d692288d1b5af48cf9001089206ecb28868d2c9d59fe0dd967ead8b1f2cb61d22714752f363098bcc9a875af46a1519f8abe0e8422481bb24e211041e78155233d5b063248ba88f6b0e4c34385c70f695afe3268ed4ab130344484865aa03b0e9c80e9156914709ec1c995888f6b1ed445195fcad7b1e8c2d184492c9b1fd4b2656bb835207cab5cc6472c615ade31f864719c95ad63438700912f225c51d440f881e1f4aacac27b2b2a0c5c44bc897124959de3239676ad670e4cb58c27b22814d2e9a58768918b0d9c90e88c509095abe0c8819503e55ab6282860aad1f191c2d1968d8c923adab3dd5ff19a5599e3fa87a3089259363799202a88b12fc28c52038e561f8234ac05902c1168e34a92030b46354422483a10abe06ec93883cf02aa2efa901c5a32406593a905d68d173d480e224855f03760e8493883cf02aa30048cf84408d2b191c34a85a31a813b76b478ba28d2b191cb2684490abe06ec1d0948d0d2a191ca2286f10dc61934b3d8ec31dba3b5c73d8e9b8f5a3a6a8cfc6392416480c8cf80eb2ccd5aaeb218f02918b207446256a981d616eab53c46b228a5a9c18046958e4a1bac34a56a786b25a963fd87f0ad471ef43f656a1822e094407585bead3f115c943569d8bb2575ab4dc41727ed5a661d0928aad2f104c9fb544588325112b4ac5d90f415a4e0f183cead234aa446a568f8c222f32b46c6151775168e1d985a2ad1701740fb494186ce1d9a45ec8bd128159ee78292978c9a3b6a2d1c6ef252e168cb27c6470c9234f294bc5a324ff35446a0c64d1a812af694b8abc8b47157c22481bb0b463006235927e8b47168c60092978c8e40063248ebe9803168c55ecf070c9a3b7234ac441087a0d5c34a468d8d1a185c3248eb08d1b06ec224864919a638d475e8d9f06ce0e4c3d7868c8b4711242af81bb2ca2523480086f10b451a363e7929712c204f44638c0103e5168e74b85a30c8e593a2d1cdc10f9e257440e967b12c2231c4ab88a5157a193476c8cd9152639ec71d8edb1d86368c1b385c7072657f490e8767091212144a7929704f209d42cc85a3069608043468141256d59ee7448ce71d6a392c782859d06ce59eab27d6850c9218846698e352c9e3af2b44c6491d755a1e20d81a6a6f707cc9bd81f68d2b1a541809601804600dc274455f8abe5802b42ce750c923a22b41c36710355a0630e861f17455356a6a87ccacfb19043238dc693c71eac34589e3253153f63d787ab1b6d356e6ec861b1b3934eeb3e8e4a9a6f34dc69d8d6f0c36356a69bcd3729fa18846984d379a6e187c6a8567d8c4238aab3acdb30c3e365aad2cbe7174e186c5e44e9b8d161cbcb0e498d81ca263274bce971d365694b3a56778c7e3bea014c02904e20bdc0774e97acfa3a5cb3b567f8c7e3bf2b3ecee91e0e1864744567b8ed23c1274bc6130c3e3a5ab3cc09b005e58ea9aed115232640f48de91cf068e0f649ae56779d56184479456759de218547494a8181ca29bc3248a808abb15742c99602ace71a2c3978700ace3128416384a29acb59b46b2566f842a07cab36c6490c7e34fa500c6170c422e821d7c0d301ba094450041b7889259440db83ae87ff2e8c30c8bcc875f1124b2883ff036606121d6c3ad075e00e2b35c7cf2cd31ebc3d68d84accf09440fa527f887e10f404e879924fd599623584a0acc707cc0fb810904a159861a68300a4ff1fec235927f087e597e1ac87ec9b831eb43d78dc087ff0e9c23a87c1203a0ffab2ec7d70fd9596e3fd846b0fdd40063d287252001596625a855aacaf08ec251565588ca0e9c1ff915708120612b29c5950a2133e667c864319b159461d38475087953961d3847508750eee13d94e50bda0eeab27c3670b42449ab26cf030c9a3b62b01c7f52c05592e1b3827b2761566691489570f0e5662a72c27b29ca565489ec785227959260ee81c2ac8f22444ab564583061832799cf332c87192431f8ece9e673ccc3218ed89e9f1c9ca2a4f378d163d3a769ced30c8618fc76e4ed39e6e192476956418f8a58fe34d87a0ac7b016408580b09acb35043218d64a03b407421d563b888210f41ab8300ac731aa4b1bd2270f9558d6345961c99171f0c3d04a1d943a4fba62ed63518ba192464556358ca2192c76e4c85990a19243258c54987358d471d8651187158d6324864b1861321676a8651190958ceb198d410ca23032b19c6490c96))) (q (ReplayFast.packedGroup 6 0x5b8610b813103055b7e25096dd843222cab4bc3a12d2d5b6e25a80389be75b346f9861f1c115b3630e96ccadb3047c0b656d796fe18745bc44c189821562b3ac3fb07ee086c0c24d97acea18846cb48a7914e0edab6ac4532da954262fd9508abdb0e7ca8c545ba8b657b477e4d9d836a18da6cbcd931b2e18746ce56d5a462564c0a883caada700fc03e4a018966564a1ffca0107fd5b363108deead970fecb61c1350f415ae63e3959a8e9b1c6c3a682fead1b054401c559387460e9401c4d098752564a668ccd11a12186c6785593875600e25d1cb9f0c3a2e8a1b4c34906d12b8e0368ae2aa1b564c5cd529b8f8e176c1d587a09cdb07e40fb822b116538ce3e3929a9c6340f480d90ae9b7b05541e84d5b9ab636f269dcd3b1c66395430d8e6c9a7734ec30f861d1c61482ea86920aacf301842748161073e4ccab21c1b50c7558be096812f0f4158260998608a46f096c91b55e78b36579aa9ad44901de02b4a9a51b98bbe18da234c45505ea46e423455e789a2186c90055a7910a2192aa0c7a524cd11a617a86910e461c6c38b85932a821562233c46708d151be11c946eab272e343098b8e97972ef43098bcaab0b13bc2a35527a8be478ca6ec5dd0ab52f4e5e2861317a518463088bc8a6572cf430f8b3aa647187c5dd5283805a5ae259fcb3d0c262cfa666d1c50c3e184c66651c599c6186466551779c5618647234e95a2ee187c3098e94a2ef3b9c30c8e86a2e752840cf4611974e18445eb516b8d0e4a4a892d4a103e53ca60dd863a9cc70c4480d4dcd821a50126b3c7631029357611c86809aaf1fe433c876d0fd5345e2b194f6944b45ac8bb86fd22e5287625985148edf16c42db932a88cb1a1c37f41b7836e289423281b7144a355c68b876f143a590a68bc409100e11246ae879325061f82512c1b71b9a1dbc20481b7100e590c2248d171cc63ca46ae8a248edf10240db8807047e11246b387930f321f843b78409036e201c2248d671cc71e4c90144658812201c11f844908ca4c8a6e6c409100e08fc22484652a4d359e20481b7100e590c224846b08760b743e8895712625ad439687f09abb06ecb464d57881206dc11f84491a2e350e208945c9a2f06dc2048ced900e0eee3958a6c836f0eec0db83a70742590c4f68a1d943a345c3208cec9a2f19046ab43bb877606dc1d383a12c8627b47648d171a6b09ecac94d17abb233f63208cf38c9a36824f6c79f28bd0eee0db83a707421e7cb2183bb0d0e517c69a43bb9aba5b3a0dbc3bb2c8647140db8e631ace27b4512c641143b37346b449ed9cc606dcb1791c5089259e432086870812287465089ed19fa33ca50ec64d224a345c512827b19fa350c50e5125a43e255c45295ff1a7d359e1dd8e632c8606dc6b38f299aae33b667696091b71359e8e283bb1cc6359cb684e638812200caee4d67ac860eec8e281b70d0e34d46aec6431a7a09ecaec8d9e9a6b353cb668ce4836f47140db8d352a9a19043268da1243e255c48f95170dea39e269ac1b7238a537469a86432d362ea269ac6871d6636c490f8957123e4a4c37a8e8699fb1efcafc43bba38a5b2cb218409077654a4b618d3519fa190479f4d358c8233fa67ecf290c8235aa1ddd1c52d96590c73191251a6a19046b483bb19f934d6320864d19ae1a1c1b396cd0c8210243fc84492cf23574ac295dd1a6a345c26a87af29c5357620487f91aba1eb43e5895d12c2207446387670e5a1cbcaf38d66a24b44946ab8ced04f6569c3c387b4a24b4494b68cce52d9f190c66951258d0e0d9c89296cd84f61ed2892c4092d9a4c943969124ad9b10243fc8d4d0f5a1f2c4ae8961103a231c3b3872d0e5e3554af3c7bd2bce1fb2731d643238a5b2cb6786411a56398cb668cc4ad9f349c7288cc32d9b09ec34656cb88121124b64c7a72d8f1cac9b756c39df6190c75e56bf99620f222e4c5c90b8e395a892d1250ecd06de204847527c206dab14c4d72c514a0e11f880303764a0c9f1476f88d6128c3b787ec9adb19046b656bd8c9a355aafdcec92bf55ae600f8161142d557e397955ead4f11ac9f0558588921fe4b1795852a6d42de85b917aad1f08e487b568d8812201c11f84492c7607d401180b50d013b3e76794db8c82536a767cecf0c9a3be2b3fc6431d6159b615d83faaccf1054250565f85ba5ad2b21d1c52cce583ea6b86412c1d535ea6b8efcac5f112423c81b3087958a626a8e82abf31fe4a2887eaab0b11dc21d83590fe1520e2e49628a8b717242e58ef0836f4d8c0db530388ee597c21d51c588121fe48f191c52b09467e30b8eea9b4736cc3268da29b9b3734b048cfca27b191c3248d9ea08744f435450018f861e847a5c69920853ca613d8a1c8f6b1ed43544cf399ca32bc67985c71e493c6630b861d1dcd3bce30b861d19c5371e1b3921d0ce212226dfc4750f8240726a1c7ad0f5e36fa658c287051e00e2600c41b28b9168e2ec94a48813102460085a3192f5afc77f4c0188125a3a4b4c6472d19228e98485a4912f225c90b47b5924625a2204c4092952157a346d6c30fa1102645184490d1a30040dd87b50812190478c44098d1a10243da8449180206ec4518d430c26171c64b8cb10c82371a658cf250d0e568264bc8a30d1a112460081bb1962325a451c4490d1a30040dd87b508125af47818f0719ce) (q (ReplayFast.packedGroup 6 0xb74abc57ebac5e00e2a1ac7fb089a11b4a1a57e988d6127aa87c4752a1d5f9e22b8428a19b121439690ccafcb09ec82157e381fa4c728a4c75522912f365e68bbeafc32ebc3268bbeae075c0c01c57df8f7e1fbabeec5d70981089e3358226afb701a407e833901a14b2e241833d25955f663ef81f4af575eac98e57d78c86313abead5170c3e58da3a3c6970e8d5f4e3288970afa304ac0978636af9f100c9f557cd813a0d64519508583aa072c84257cb868e0a92be4d27906025b8c9b98298a3df161c8f7558b808612b42b5958b2f8f03cc03e57c586b20c1abe1c58d0a2d208690d845910415f063fd970f0fdd5efe33c81170cf93df67be8f9103aa3dea7bec1d103963df2bdec8070cf94b6e2c384ab0a3e4b6abddc51f0956096c2c392daaf7353343b4489f90d6227abdbc85b035d2fe63218bf8af6b04940b657b3824a06babd8c44f03e95ebe13782feaf5b09bc93c57aba6420db2959c33d25655ea6299903eaf4f00f403e57a581ae03ac2de57a38b165962bd0c39908555e7e42d8866910f09641858886af3b095c15051cba31a0f648e5579b91a220dabccc4550e465722bcbc10f042609429d7c103275d598eb31821303e55b9e09896e6af2b164425d8518af2750b427d979180265e3e00c92a2ae971c84ba5578d8b121d121f0c06b00da0f82bc5d55d05b50f7642683e107ba01ac2e6880883230644bc4c129030d5e1e10d8188af0b57ac31a57838886119c8a28839093d56660be81a4a08756643c19042ab3356643e65781846e113c600577f99b25df63238cd2aef7564c01c814f07955de622283ceaeef1e6c31b43dd87ba0f84105816c96832d0430e8b3caeeb2cfc5a457738cb606bc42d890eabcb1674269876522aa1a9a3a5d5e50e961c52bb5c44b2ed55dc622582912ed55dbe2ab8634aedb100445f576b88024faa55dc687124624b455d86a8aed3018cb6d520f8b0215ec2c4920ea2430cec8904e679cce191c72657678b1a180a17dc2fb05da102296bc2110136045c96b5765842207022d3c1050b4d5d8e256804f1021251e0348946aec35b8c93c575f807e04840e580fb035e5bfc03e575d841a17d4b6c575b8b0a5592bacc09d06aa03bababc57f096213e2baac12103fa06ba9edc52d0ad64f6aba9c669040651d2423c58b21ce4b04012805b2022156a24ac03f108d123624a848d0fc14e8e10693a2aea312ac28f974f8bd6136aba6c10d0b164b040128558ae971a4438b5733ae662302ba4c7490e2d5d1e8c983d9239d5d1607e807cae8720a403e57418d2e5102b9fc163033d5cf63cb945eae771164b964a2380ee01cc3058a22ae730a7435d57378376112421e57358e26156ab99c8b72e595cc6323864b138d5cbe0a29288ae5b0e54215572ba5ea01f2b94c8b708515c9eb918a94ae4b2a54323864915115c8e3238ad6ae43106c0d2571f8c8e2a52a66d4cd0f995c761ca88f8ae37131c2cb8546a44f525c9139298a99717eca6557198fee5542b32c39908b20f7255dd6b504e60b741964a95952a193455d543f888e50faa20c7232881028e02280a2ac4f1fecb3247478e3e1d1a6dec4531b79350e2258d42a503201c94055f78c9e57da63dcc7b2c4d56de38995b6a023111c808497181ee25c2a11c7ff2845506e29c941aa7f303d49fc56e3888a5b8a9fac12927e9103e3dd87ff081d132607984c8942b1e9450a54518fee5142968c06b25a14a360fe928ca72b0d049ca467581f619d296dc6b725b60f0ab8bc1ff2db15c56295804300f953be43f882926c2001c15054cba9de149492d893f002e0014a6557138ff219fab88c06124ea0572a48c0530119515622894908ebb1ef43ae87ec946328c4a005419a8321fc2923c113011616f26d4cdb90c9a36a26f0c72d0ec9376e3fc92469b1b11443f04d7d80c213a2610c3a507952dbe10a835f0cf228ce08b92fa946330849ef82150ff21fac1af8a3314622dbc12180ef0b1e19e268cc1170cf132ce123970e984332cc6f197151b7222045198a310ea21d4ca24864f184132ce3db8de52e2236343de8de10f521e3410f87f90f9a255c4b088a5118e195c6598ddb0fc21154a2a8451184235f468c88b5028a36e26edc7291bb636a4b89900aae2b1edc6f297111b1a1ea410f84572897512c3e6571389ae36e2a27c751289d5c4611f8c210ca236a2b87c47108de03bab32c4432cc95c36045970b82fa068a753cea71d1e18847815561815a5582b84c09b013e18eab83c17f0c0d5c168f485fb23b55c0e68496b8ae0305d41fd4d4b9a9638e43268e48952319043268a9095fb0aa41384ab19562190c57e56ff90b6209236ac6d50f415bf6227823f03f1365eb4286470c9a39ea6adcd971ab55bee10888b2adf30eac45956d5874e38cab4ac7c72d290a5e14b96d486270b841895177a91a078433e4e2da2ee184c30f8e2c9a9719046a556f786161212692cd270c9a3492b7ad6f51c26190c6fe56f58c7e19246fd47478e8e1c5aacdc7c32b355bce04d809d08815bc63ec81f8ab9b573417f56db813e5b6a851d6f1234a428c187916eade35bc41858311213d5bc684a830d22d95bbe32396ed8c9238d28dcc1b923710c0e1a68302aa33175ca8c56eb869a0d4c38b56e9869a0bfab54c0d72d515b9e10b8184a77301249dc56e584c20c12b71c3a10795) (ReplayFast.packedGroup 6 0x3f2a110c13d034e087c0a08379005201943d287a30f4e17ac2968e851d2634c47158e8b01025ac441186f91b26410c46992bd0d6a3a9413b90ed08ba3f3415086cb1f690506014814104423da47b685eb1ec60de43d287a30df21ad43ee87db05860b547b28f670676095c150887b10fe220c418890511ba125433a85291ee222bc7ac8335062225c42698ce8915f16349a946758f4a1e8c37c86c51eee3d9c74886230ec619942dc8f70892b3db47b7965f21d90886014976682830b3c7b440658f4a00fc02697fc805304f404588c3034e0b3c014803f00963d8a014c08b06f2230c09e819f034e102cbf9802905860b3c16a8221092a1ba445780650a8e1e9402e851b09de30d40a086731fd23dc47f7934d010105060458379118604f40cf81a708165fcc01482c3059e0b5411084950dd222bc03285470f4a017428d84ef09521e8c3ea86810f4e19d47838b0d1612189c6b78f451e8e376448081410726203413b95868ceb1e9433a85e91dfd19d680585e91e01019629a94611f463ebc7f28065040619d2457c7a30faa1a0409e819f2fe601cc0d387a50fba1f6c3d384c70bd6151c0328ee918c636cc7838eff1c963544bfb850529fa5f944578ce71c120cb4056915e80cb3ea40328fa6892b146c08685390a7e2ffc026849497ff3db47d18fb71f823f7c07d833b23de43d47f3936d1fb112562f58bff1ede3e9404080fb104a20a424a88cd120a005c26d86490c452ffe2f5810d17fe02047b08f651ec63d9c12b92db02023ddc9b6858f1ed616fc10084830cca088c311890710d92ffe411882911a62414ab286230aea226e33285be8443022c09e88c3034e00a416a82cf05861ba4205819f0a360de45ff82210a7e226c7d28fa31ec201340408825119a1944ba8489b8392146c0e5810d0fba1f6c87392c106120cb401d8f7d1f363e547c98257113602047af489b904620ac46988a111365d5c7cf90e125b63e827bec10d042e5284a0a95ad108e5032110c8c317fe088244dcfc31f3a226ca4e8fda9ef715e49209756986b01743d28fa51ec200fc040882311a63fbc27742218faa1a040e4878d0f22180c61a8a0d04423ea47d34bff8a721f5434095f680cb19a43398ff28053022c461813d034e00a43ee813d03f21e943d187db0f4e3d847ac86e9059e0b540ea8f63066a3d9c5ff831117fa30145fb85eb201500a6045813d1186069c205819f0a3600fc0408825106200a47be8f7b007e146c0408825255204849bb40298fba04f40fc97f300e61e343c882172942505409886030a0a140c3c787930a6a0b0c16782d500ca14e408d802900713dee7c88f7b059e0b549fc8f9306223e5abddc6852c31509e07c97570ace509a7f7d757095212d427c85791fdd54fe15982daa8c314d47b648c39186022c28d878d0f22180c303819528c23da47ea8539007e02047e888290cce241431154618bd6358e29a8fca918717a43d1821f0f1a1f547238ef10dd23bb4b028961118e230c2434c0181fe5c5253dc7a30f4e358a4e6c5e90c45229e2b394f688e75fd44e643798fba0de43b786f508e51dbe1228c0088e711cc1bc878d27bd11ce1bc87a5114e102ca308a7b08e61b943b780ed06ae0d6c1af85171f6a3f5c7e684e72a7d1dbebdd87d50cf21dcc80c447386f25eec3c987dd0faa11cc3b78678a8c31e44a3048a786f25eecbfd8a7b114d5fee3c987dd01be5bcc23f57bb8faa4e0e119867c94f70394bfa8a7a914f0de4453878d0faa19e42d8938301dd5d9e3d284e6acbf597c7ef8fcb0a4e0b647b6565f8a3e14b47e682d91edd358eb2f8d62ae17513c992565f8f463bc40a28c7886f31e343d187910dea3a5c1bc86069d4b1ebca254cd18f1e1f6c38a8fad1f7a3f3c7eb8cd10dfa3a9a69bc19f05b206821bcc78d27e6229c3d18e971a6e1e8c74b817b2fea03bc1bc8ea4aa7f3ef4bdd8fca9d4b1e8c74b817b2fea1f543ed944f0b761e0269bc78d0f2200c407092770c1205f4bf94d29aff25fd43c687912ece03ba453cd290dea229a694c7d5157716dc69448a78fba5c2c1c58087027a1e8c74b8d3b2d62356c55d821f0212229c3c687d51187115c3f748a78f4e1e8c69b83930fba1f6c24388a7118609cc4ac83352b8633463d387a31a6e1e94668827b1e1a54fc7a24abb95761e8c09e80871d2e5ac46ad87a51d4a597c30f98029d4b1e8c55e4abb810e04f43d18e972d62356c7528abb2ff55c2e1208c00ad63102cb854ea58f4a1e8c752953f1d152aee3d787a70f4634dc1c9838b010e04f43ee87d50fb6597c08b87810e5a1d2475387cd29c65ac44ae85eb1576332ab2fc7af0f4e1e8c69b83930f1a1e4c3ee87d51802067c69d81670f9a255c4aa8931115a0f7c22b84590fda37cc39687490876597c75358038c423bfac00c05726e15ffe3d29370affb139c7b657fb8f4617a474957f98f1a1e441098606916304f43ee87a7142e22c2b9dc61d17c95abe3248eb8ad0f08dcb4348af88b20e4c3ee81672d5e0f7c0d488af116e5ceabfbc78d0f2205ec30357f38f261f74bf957f58f1a1e4403980770c115fceb79841e9a53090c3404c718f462ba430e8ab4941b1e9c6388d5f028a3ba24e6c7a7156627340a28a0c986b1e9c7238d29028a30d2bf8c2e108595356345872f29a95fbe23595d4afdb116490d84852af3))))) (q (q (q (ReplayFast.packedGroup 6 0x3fbe161906a9fd3086c7f38183004241dc291852720ea407c7fc4fe7a0d6065e0cb8fe19ff23f7e29390769f8f3f1c83093131fb704c47ecd05f1f9f082483c4fc7840641e27e1c3c320e124e616c906a8e870d2c2be85110a2617c435a907920ee083c3a1946d121224e27dcc19720d53ec62f8927720f217042c4820f265d3ea63f386789f4f0c946e646bf8d861afa7d2c53520553e8e22a80ad03f13e869f980ee9f3f3e7c824852524013e7e28e852120a93e76ad28ba397465a043108bbe9f370f2445f805f02b93e663228eca9f2f5814b0f86850d79088e07d82229a5f34bc187830b210134be83e830d221130fe72a8c3f028a34ba7cacb4116912cde30087a082f705ec0d14b23967a2c8c0a28b369f271fdcbef4f919f2243f42b590749f2315c42b190729efb109c175487583fe17dc0b8484b909621d27bbc06102c53dc6102925b258a21ac0b693f1035d3dae07f852f271216aa7b0c05d2ffd3d7e00b84f8846708cc33d4f47826e07027a2c11329213c662f5851f173d3a16742864d1ced3c1e0728dd9aa4219345374ae18c9e194475c419f834e50440cf4abf82aa285a55acab50c2618745704ab5956a185c55f4ab98f3e18ea535d21f250a486a4eac099013a27524e1ca6b13852a465488ab90c862a3257ccaf90c822b526b7c6411589358e187830d21ad34a604f809d2aa92086170882099a315fc84840df81be03744bc847e98e320145364c35839a0892615c09d0136110c21f4b1d813a026c222947e94a325449a4946493f727ec58e82e114a130a61458dbc89e31c9c2784c118f7a58fa5ffcbff1856191c6134bff8c96193c7044b0dac6e5452584cb090c8a19046134b099852193c7034a7b813a027c9df4a3388a20a2c1964397872e04fc1dc4a2b89ae5452506c7a50f1e1e343d186f9057e1b6a458c31b182121fe08794e8902f1b6c37c48098392509a352d32106e119d63d792ed2bf917563c383b689db234c47f40298bd200a2239c08107bb4d34bab43b5821a0de62c585bc80530de401496c086f30ed41bc8029177d0ed6bfa8ab286f300a44588bbb06d34f8499294e128020d7cbfc8a3284bb08fc33e4221895e202400d88cb0baa190c26d41418baa006a042d2a70d4d01963288ba8805304f4014841b00ca022c0d181a70482021412e822106d21f743ea86e9057e127c1ad814105650da612e82210052106c09e80650116068c3ee87d507e60afc24f425d8052106c09e80650116069c12281a32d0e5fccb868c711419088603280290836022c09e968708e6069c12087dd0faa088407683772e1e127a110c0650052106c045813d2d0e069c0d18085048209143d2822105b609742a3806306d212d427743698052106c032808b027a069cb4381a304261e343c88369281a18eca5081312caa50521b4c065011604f401496870836069c1228c7a84bb11cc10980ef0f2234a42c58a0d14f618d431f8f18844300a420d813d00ca022c0d382412d0e11cc0d1821301de0214122878d0f261e4424983f70442162c31a8c7a844304f40d181a70a8e084c3d2878d0f224c44301818a8283084c3d28023006600dc0c58d292b09021603285390052106c045851b1ac63da47e885eb009a020441489050c46199c7ea40658052106c1bc87a50f1e1f743ea87a30fb6019403b8085010e42cc74b86f90d8a0b4416b850f094e127c11894b7065a1c5c9298cd0810b106c09e87a32d0e068c0d38213048a090474b96b102ee5fcc3d18e9700ee1e943c787dd0faa1f6c37c86cb0d8a1ad4287850d0b8203bc1bb849f296e119c38b81c12a0e3f547da8fd71f7e3ef47cc8fcf241e08241b440658052106c09e878d0f461e4403281a7048a180c74b406588361f743ea806505ae129a032c78d0f461e4412281930c123a5a014c065005202140a097ff0f4a13b425a82d909520de43d186f905a20b1416b86b51f5a3ed47df8fcd1f9e095c19d857f05424b8c280414180ca0b643d1802906f2019404381410f4a1be41108fcb0f4a17ac77584d31d6108867e5851f0a523f347e8850f0b790506032814105b23f2a0a0c06500520de43d287930f461e9c2f58e851d2634c4745904304ee1a941da82d90df20b1416b86b51f6a38cc7df8d9306761ebc15087cd10f621fc4ab8905129e188c31f8123095e205a032c14106f200a403282212ece097451580811052241441192bd11a6102c3d287dd0f461f6c3d386f905860b3c16a86b50cea2c242f58e931a6238ac7458a771b26188c3d783930cca1f3482197e512ae25544b082770d4a332c45b8931115a231c19697ed05ba5b348088ea72d6a253cab1812307b92c2635a8fdf1f6e3ebc3628b0d2f3928ae296852f1fc10976014814104425d9c1bc87a50f462c2412e852d0df21b2c36282cf05aa1ad47db8fe71f5e3f04ab192ab202509760a08379005201940408829120a208c95e8b0904425d9c3d287a30df21b2c36282cf05aa1ad412e8fb70bd6188c33285b884bb1e943d18b0d05420a9412e82571f5e17ac7498a2b1d152c361a4833b1f8d2c26014814104425d9c1bc80650f4a1e8cb2f80811046234c95e86f905860b3c16a86b50cea3ee47d88fc31203095c461c33b054119d687684ff09fa3edc06780190541088601482210ce922be29384e71fbd19d63d2849589ce) (ReplayFast.packedGroup 6 0x80c82e905f20c204c4b8a882d11e61ce47c885f10cce15ec43a97151046094c91e86290cb13e4600a938903093df6034857b10ea20f441397149ee3080c91f49538afa161c2c1907520e241cc04f8948920f120c959473990ea165c8398f910aee169214ec35325f507ee07d807c802b5fdc00a873920ea14bc83b40158e7241d49bb873920ea21d40fd895320c20054836821b04324174a5890790cd641dc2fa930d02da215c483864f0c45005639c907510ea0a747b88ff9002a254c8308fef20ca01b40fd834701a221ac83c866b0452120c98840158e7241d443a8fef20ca024c062905f042e086482e906d20f25d4400a4f718e7241d443a8fef20ca3dc40498003001e417c10b821920ba41b487d940e9ee3254c830873920ea21d414e8fef20ca07ec03f9079068e41b410d821920ba417ca5880831052073c7b849538e7241d443a829d1fde41940fd8939042208547fc905f20da024c1a3807e90eb03fcbfb429dafee21d47f79065068e0a7483692ad2ff121d635a887520e203ac4a98adfa7d241ba4a9c0432ff924f628e93c890eb1ce483a857910ea417410b905f012607ec7f7906500da084c8308103043641b41a380d1121241e483b85f328d921d683b873920ea15e47f790650bee21d48308939042208547fc905f20da03fc4a948758bee1ce483a85230af2040c339887510ae23cc48385a50c9a188a43acfef20ca21d456f93d08e735fdc7f7906500da07ec39c906d042a086c10c906120ba417ca58907901f6024c7be97ab20e224f4bff925b127e41ac2f882d5207e41a4837833b00864b22bffc73920da41e410d905d043252c410a906101f63df4bd59071127a417c0498fef20ca01b40fd8829263a418cbff80d0927b16242c0907b127a41cabffcfef20ca0cecbff57ab8e7241b410c905f0126085483080fb20f2086c82e94b11fde41940fd85850bf62c2c571925b20d220a498e90829efb146c29f853920de41c402190fb16151ce639c9680927b12ec81547398e724174109906101f641e40fd8483127a08a43349076927b1ce482e821320c203ec10b905f012641e47f79065068e01b40fd886710ca21ac974891b29de59542c286b520f63df483847399fde41941ec83470e725eac83080fb127a4fb4c0150838596418a39cc855254a3fbc83283d903f61ce484180fd3007418cbffc2cb20d11dd63ba85c0a55b4ab404157fd9fde419403681fb2592024c82f821704325ff2137c26f060d5ff683e906ca7a30f648365021860e158421293d09efb03040678fef20ca07ec075858120e612ecbca907d042e417ca8390210df6419c12d8f7caff703f4bfb4adf83f6086c10c905d29622b7c83c57ab84260844bd557f984360864bd5d7ab20b94a16942906ca1db43b483757f792723fe2bf9c90911b15f2e1619064af574afc82f579d857a41aaba8c5f520ed5c3607f8946ad9b165428c56c38436062ab60c11526ad5ac615f906885830b048355681a0d255f616a906a8e8741ec3b180ed0a0e1d0a00ac20b00d60f64abe883d25e621f400a82a6aafb003c008957c8e8714343a15549866e0d3c1a8906520da096c1ec82a710a65522b2fd07b2cab162483c563f82665b0ab0fc11926ee41d2ad6c5f120c256ae83b867320f215ec1018660a6eb0ce418597ab26ea0b9a2d3c5a71ff148fe2bd923eab4b146c0789075022655960418ff8aaab0c1c3919266a7ab4f548355521a0d60adc83154958df60c1a848d09120c5524602b84e8a8ff236446d925b254a05b4a30c01505414fc6038811101dd004e83c92a720f23f9c469817901e213e4009800920d601f41f583e9104e4194a4a906c833f02541a1883c82f305e40cf9389832a41aa99fc5790aee15f4838907320f61b14bca4fb986760d04834933f20cd05e60c9937702f241d20cfc1a707d641947fc817d07a603042ba90771ef2069c1f783e507d241b40bc90750af214bc8388083288a208c35a93f082f305f40ba81791f72044c0cf4fb982fa05e403983d320ee3de47dc8ff9034e0fac1f783e520ca4e2483884bf282314e49d953f1a57a5f2a9c4c0c1019e15d4293857f0b0e41cc83d809f01de0d64833825b25570a7c9558082a6ef15ec83c5367a0d60fac832532f84ae0cec2bc806f020a164c83c9073012e4cbc8308203107a235c9769376a65f025c2bc806f25da4cbc46d88d7254a20f414f820d04120f4c82e936720bd169e9769069020a010403e882311a6169c83d859320f241cc9bbd2a72ead4d262c29078a65f4cbcbab53358bee41da997d2a720f14c8607f807ca62341a4169906aa5db148c83b4f4f86b2164c38990e10ab61fdc01b83071e9e0c02971c7f71e9d4b6e1f5906aa54f17cc83b529da88a41c2942c3e720d51cf60368843254623a400c854e863b10cc06d831d06ae0c64846838f0df61d5c3b0873d20f5483e04a95aaa2bf419c4bad49d20bd0a9615285d3257a000c4ba50cfa1fa433a884c019078543f608283490a4a47ba87ac33b00da4a8c420956b253a095412d890b20c60c24833873f063a526c93c86fb086658ea867cff921230b34835508180060044867507da66a4172824c44903f1404e7e3906a8b4f41a419f81050a4a47bc83285a71fe70adc83545a7a0d214943b18579020a418c020807d105a23cc2d386490b55)) (q (ReplayFast.packedGroup 6 0x41ecb2a813120be07f42a7858320e60dec83d802d004e00541ba80ef01e20b04832806d0126033c08e80350066034442092c51216483c3a290670df640822a7c54f20e20dd4098905f0126033c01a86b50a264fa429c853d20f241bc83a8f7d1ff1153e1bd907b005a009c00a837501de03c4103906d05824194098905f019e1adc2c3854e8b070dec83d802d004e00541ba80ef01e2081c83682c120ca04c482f80cf0b061b3c83886b70a9f1b4483081fd0a9d1b46078893929824bb48f78ff88d9f0dd409a8133006a3de436792570a311b3e1bd907b0b0600b4013801506ea03bc07882c120ca01b4098905f0126033c2f89079041218c406889090cc5153e04985d32f260f4c7f4437b805a009c00a837501de03c4103906d05824194036813120be024c09a8133019e047401a80331ef21fa43d0907904121b3c83985812a0a18c40688841108622649628909254a23a4a328663084a17c42a7830720ce483c94f86b507a61d7c23f876109020dec1b890688a9f1bec34b854f2d9a12c483846cf8e1e401a27dc3e920d50dd6160906509f60dd4833825b0aea081c836806d0262417c049813502ce033c08e80150db241c42c8859520f218f4839907b041218c4a1586fd1082210c368882326be4e4c95288e9253e1b3c9de86ef1ad229247a046d98582419427d837520ce15d4036813120be024c067811d0db241ec2c9907920e6082431884b101a2210c96288e9035e19442a546d98aea04c482f80cf20f21adc104920e89f724e47fc80fd2d010dd6103906d06ea41ac1f48fc686eb15d4160906500da04c482f8093019e0344420883d10864b1495288d711d20dd483d86d90b22162c83890750d6e44242ba92ed09f51b66098905f0126033c2ba82c120ca01b406892c5108623a41ba811d006641cc3688307084a519483c46d1a0e615d404980cf00da210c474883d104e1bec9b986cf0c6241e2367c575006a00842a784b1095a41c483784eb0a3614dcab243758aea047401985950b2641c483c90730c62519425886ce840f0b04832806d0262417c0498133019e04740198457040e1b4436a8863258a0dd42ba85950b26210c838907920e623a431894650962109c36c854e86eb218c96286d10daa04c482f820708ae0b048328093026a04cc06780331ef21c4435a86d320e2256c83383750df61c4c83c90730b0a18c439e495b840e033c08e803504b6109c90792e5036215fc43d862920e64ba42b086fb05d51c4636886d50262417c04980cf040e0b04832806d006a04cc09a895b108623a443192c508ae04740198f7920f22cdc839863128ca109c83383750e221bec3d0854f096241c430096cc966f417c803806d0df61c4c91b906692b73de483c85850b0241c4839888bad9a43ec59b48638da21b54098905f040e0b04832806d012604d409980cf006a009c0168015105203442ba80ef20f23de42bd858520e21b4cad295568dab009c016801501e221d4077858f20e91b46098905f05824194013802d002a41ec36880f110ea03bc83a858d0b1641c483c90730c624a9c36a46d98df60dd483346d5aa165fcc4ad46d1a0f604c482f8207058241940368093019e1b54b2a80d1107a242446b86d10be21b6483886b72f1e140236cc5f10262417c83c895b0c5218c491e90728da304c482f8093019e081c160906500da595442188e91082242c01a90790da21adc83897950a2a5044839853520ea18c481c906e8da3033cbc686fb0da11b563de86d48da304c482f820708ae0b04832806d0266033c01986d08dab1ad483d813120be081c22b82c120ca01b409a8133019e00cc7bc87a10d2e1b461ba906704b6109c36882eb0dfa41cc90780350aea156a368c093019e047444592e9258a20ec0d885870b0618a4838926f20e50dd6183956706010b0696d8135026600cc7bc82b3058241c436886d90f410b0609a813300660acc098905f019e0b047fc86d51f9e0dd236ac0fd2d611b3e2a7842529290dd67bc837505823fe483d858700de024c217d2c900825482067c337085e41ec01980cf0d9e1b1c15946cf819e5e74834833d25091afe01a803327a61b5c38783ab0d7d10be21780ce8d7f5ae4b66442f867e5ac21c5c38b0ebd0dd636786d4819f02fc19b811d006a0084013802d006600548328349068e0cec1a0907b20da41a483392ad27e23fe491f8425075a10dc217905f019e0c04846837520c61d7c83c86bf0bbe1584839931d2dfe519235fcf790d7d033e83c90650682419c1a4907b0e2641cc37d834720da48fc21b905f084a0cec8348015005a0cdc95693f11ff2009ca0990611f7241d406780cb023a00d4335863128ca2174431882711d2244c2a7865b001212c42f890712ca6146c0fd523fa0ca0cec8348015005a0cdc95693f11ff20d1c8368027282641840778fb920ea0d04833834920f6033c05f803500663de418392790e220e0c23f83ab2d7248fc3aa9079026a5b3482e94cb20e14ab6832834920f6164c839859520e212c483c834120ce0cec834834720da03240628337023a00cc3ab8301060e0c64212843720c6417c12b946510ba203c02097f69f730d2483d80150b1e3ee291fc7e90e221e8287dc5930e1e541a7c8c20f1f8e0fa483647398cce15ec489923d0a6a18a4837865b0a36199c43a820d0412) (q (ReplayFast.packedGroup 6 0x4174102807f20e2033c08e803501da0d7c1ac906d20ce0f6421384a5027206c42bf862920e61d642b042a79fde4194103905d040a01fc83880cf0d6e161c15382c720d25fec18e83d9071641b2163c2a700fe41c47f790650d6e081c82e834d20ce4cd4aa442a780fe41c47f790650d6e081c82e811d004e00b400a82a7058e03c443a97fb02de03bc83a906907b2162c836906b20f241cc247939114a10b1e03f90710b0e3fbc832820720ba0814049806b019e210495282c720d21b441e185831ff10b1e103905d1fde4194835807f20e2161c10280cf012601ac42092a50d6e0b1cab19062863b01fc8388587040e417410280cf01263fbc83286b70ba50a9e03f90710b0e3fbc83286b7040e41741028093019e0f4c2e9816f80fe41c4103905d023a009c016801501e221d407790750b1641e4a12907282771b1c83d413980fe41c4103905d0126081408e80cf266a4bca03fc16f054e081c82e854f006a00b40138021040e417409c83d920da033c0b786b5069e24e47fc838b07a60054835837120d2123c23f83ad129241d443a806b241e419ca4e905f0276024c2ed92a300fe210412b851b1216418c18e851086e3081c82e89391ff20d3c0b786b5019e047401a97fb06e21654a77925b02da17c4288851b210201fa1b8c0cf2ff60d3c0b786b5241e419c103905d02720f64836838b07a641ec35f90f506e2024c24089748d7f05bc36486c120f604e41e980350042009c0168033002a3de43b190752822176cace847f2aaa5eb21b8d7fb21ea0dc400892dd11390e2e1a8835720d2419cbfd920e869f5fdc1c580c1019a15d40b786b5040e4174067811d006a020c28d85110be20d3c0b6438b819a081c82e811d104621340b685f107164cfc83a438b806a15d408e80cd040e4174411884d02da17c429c851082df00d40b785130da641e443a803502de144c103905d041a15ec1c5853d1ff10e2e01a816f0a26146c28c85f1040e4174067811d02da4b5492d80032e8505be103905d019e04742ba85910b1a41e48399075041a025c43a92d5040e4174ba890788273081c82e80cf023a04e42ba85910b1a41e48399075041a025c43a975125e504e6bfb813920d25fec01a86bf0a261ad428880cf02de0d3e92d94ef054f1b2c8324139854e41d4013802d002a04e408c829d2cbd0a9e01a86bf0a261ad428880cf10ea41dc49c8ff9071605bc297906910aa496c1a792a51052419403e8007054d0e2e01a86bf0a2241dc0b7925b0a5e20a41c546bf8a361afc92d882912723fe43679065069e41a41c5d7fb01050d3e01680151ef204e41a793391292254c1c590748d9f24e47fc86bf24b620a442a92a50a36033c36b86cf20d2030409c46cf8a36033c367807c8daf5d14367c007053d1afe35f86ce8da714e483a416f840e417408e85f102dd1b3e103905d023a05aa0b9d0810ba504e6103905d00d6033c08e803502720d3c1a8834d20ca41b4833820b012a05cc41e887520ea14e428885130be21ad4a9e837b90a6437a09cc20720ba033c08e8035004e00b400a8f7901de4fc407881151ff241840ff816b25a2496c04980031052417c03e813702720dea35fc20720ba153e1069078871715dc83d90730dae1afc1c5417390a221f40b9938d21bd129642e887d04b60f6414f4207819e047401a8f79026204cc09a905f0126081c7ed854f20f60d4c1af835906ba41a4836906720ca5fec213806d094a1b3c8389079111641cca32858125751b3e103854f20f60d4c834813120be0d7c836835920ce109cbfd8fdb023a41ac16c8ff90d9e065c0ca808320c2208c414848310b221ac114863f03611b3e103854f20f60d7483286cf06b2419c06c835320d20d7c836929f20d60f4c098905f084e5fec00a8189059e418c443848109064f8412890608d9f081c2a7907b06ba4194036813120be0d7c836835920ce109c12d835320d25fec7ed80ed0126033c08e803510f621f4974885b107a0bac0d8857f0df61b3a252c2070a9e41ec1ae906506b2419c12d835320d25fec1af906d01da04c482f81350266033c7bc86b50da641c44ad84a50541153e103854f20d20d341a7906720ca1c4443d873d0d6a4b9239ec71110f6081c2a79069069e41941a6906704b63f0c103854f20d20d3c832806d1fb604c482f8093019e1c44b2a883b10ea41d407680350a72144a388c13120be081c2a7906906a241b41a69067084e0d3c832825b1fb603b4067811d006a4ba442d82eb03621bec37e86cf8c521584839454f8d9e41c42a7906512723fe4034813120be081cbfd8fdb01da024c0678035055e5954289883d0a361b6641380828d9f153c83289391ff201a4098905f040e0d6c836835520ce109cbfd80d9023a00542c392b903921b3c240848320c24f6483546cfaff6221ca90454faff63f6c10380ed0262417c049803520f216242a78ff90da241c436786b50a7a144a367d7fb0d9d1b46bfd86b70d9f55ac848454f9fb601b4098905f0126033c42092a50a9e41c41e18583800e4b222a7cfdb0262417c04980cf040e03b409a8133006a3de41ba837b8a3649621bac07f128e1ad40218ade85833f7c8f742078262417c7e7802d004e00541ba80ef0b064184a60837b20f65b0483487630afa03c4103906d05824194098905f0126153c87a458386f6) (ReplayFast.packedGroup 6 0x41d40b7907100ee5a0400a83750a02144ca5b80ef0a2241b41ac87428a030dd40b790710b2241cc04b85010a2a1ad42c145018be25a047f7906506765fec49c8ff900d20b040b790710b2241cc04b8843122641e4163907528da41da245c2c720ea0b040b790712d023fbc832833b12723fe4bfd8069012a483ca88883d0d6a242c4138c0120de12cc1ba94892aae41cc83d86fd0ec61d021bac9391ff25a0428d837a858f0b1c0b7907112723fe4b4097fb0ba61ad491c906f00860dd496988e486eb14040b790710b1a174c35a85130952122c839907b002a01dc1ba85a7296e419c03f8f7912c618a42de93ab0eee41e4101820920c2417c33b81e10385174e245907320f605bc838858d002a01dc28083750b4e52dc83386fd1fde4194160968106764b944418915268a1cfa1bac48b20e6025c2c196811fde419419d97fb091641cc04b89391ff20b040b790710b1a0dd435a830720ed160e16096811fde419419d89391ff25fec03485832545169e836820f20f114060b7853920e1122e0b790710a0205bc83886b50a7241ec245906d02de41c492896812ff63fbc832833b0976163449c8ff929de24247d8448b82de41c42c6807712723fe4b408fef20ca0054a5b90670a72522435a848b25ca41bc95e804310465d1429690768a0314e4a4444a58a724942160d0790af61624160907484171adc160416f82de41d410582c1858e41ea105c9391ff25a047f7906506765fec160416f89e65a047f79065067624e47fc97fb002a43f40b785250af241ec40586b50416419c04e835901de01cc82e854f094a025c4b690730dea4382105cfef20ca24e47fc968121fa41ec279816f041641b41af85010a9e41749f2809b1fb114067f79065012a15e449c8ff90a4a5a0419d97fb094b01a4252420b9fde419412d80950af224e47fc85252d020cecbfd80690416129648d84a4841724e47fc85252d023fbc832833b2ff6082c95544a59046020a105c20b20ba0f4c809448ba6861d1cbd14427884e41aa231c30906dd109e7c8820d20b90fb6292932087cf095c020932105020f8e43b882a871715e428e938082df41c4832816f20c60e2c83d90fd2fed05be43a90cf20f6164c839907925da24e49538ff902de5d5a1c5c361265e169a12fc2b720c620ac4508823110a01fc1c5906d07c641741f5892f04be080483043e3904622141c5906d056e418c41588a1109a036c7bc820b04be0f4c1f683e302e217c42fb929c84bf03c406c825f24324ddc83394c121c641821c5c0d9056e418c078801507ce0acc90c825526ea419a1bdd7fb0db10dc625997fb0b561d8c7d2907a86a320b4a4497950be21ce483c434fa0ba082c83e43078a4e14b4838923920dd0b4e34886b2858f41acbe5957d20d241ac16390612ff61dcc00a806d06760b641678ff920c6095c83b93ed263a0f4c4118829110a4af443582a1060e0b4c35a906d26ea41e4833829d21c241ca183d7fb06be41b4169c201090619bc11442c7a0ee045cbfd87730b1e0b4c1a7906710462214183906506ba0b1a1a7c9391ff2163c041852d0a4e41bc83886c527d10c1e03f8015257a4b9494f86b507a64c4c82e83d920da0d7c248875f0df64e52169c9391ff2045c3b9858f002a02741ac97cd26ae01dc072905d20e241dc2fb8083269a5d5c83990e10e261ad4bd190ec858f005403a86c72eb20aec3af906720c61beca5142a789663e9212fc0692432097c8339063012a0d0c02092c8853b080ca824207890608a2067c119053901fe03f90712692033c83c416f91ba20b404140cf819e04e67f79064819f04e4830830720d201fc83882c720f61adc103905d019e41ac0b780fb05a505be10685fb036104e6183906900fe41c4163907b0d6e0d3c103905d002a04e4153816f07a60f649ea906c869f01fc838820720ba04741a6835120ce41b41ec837b274504e6163907b060e41a403f9071040e417408e842502720d4483683d908c622ec9d1413980fe41c4163907b0d6e081c82e820d0bf604e482f80cf004e0a9c43a907525ae41cca3f8950858f0c1c834820720ba083403f90710bf6033c08e83530daa4b5409c905f006a00cc04a809720ce0b1c83942d385a63fe218ec7132f890c1ebfd82a7840e4174106807f20e217ec09c905f019e00d401981b10d6e41ec1538095012e419c8398359058f164c3898307037e1582153c20720ba033c106807f20e217ec08e92d4836350b4bc88500827304e4153907b040e4174049807f20e2033c013802d002a0d4c36a81b101de046483a85792a1241e20d8c2a720f6081c82e8205012601fc838806b019e15d42c9858f108641cc83c907511ba06c209cc2a720f6081c82e8205012601fc838806b019e41a4bfd82c71086237409c85930b1e41cc83c9075036312c42fd92ed09f104e683497fb040e417410280cf012601ac1638843122620ec9748fef20ca04e483583d920da0f4c0d89079063a419c7f7906504b601fc838820720ba17ec153907b040a033c01a80151ef21f9c33186290c6241cc2b086fb0e120bac212847f09161f8218ec07f20e2081c82e82a720f641a483c85fb2ff60814067809300d60b1c4218913006a198c314863120e61c4c2b042c780fe4d24838413980fe41c49a490692ff604e20d8d7fb054e41ec7f79065040e)))) (q (q (ReplayFast.packedGroup 6 0x10061cf84051c650fbe228947a87d7114414597ce86f70fac3a7837b07de157a15ac44b073e5dac20082b5093d122e3268e78885f11b49f043ef8f5e0fbc2178cf31b6110be9fd8d4a87df1cb43d494e10b2e1d944a588c727be510ca0043eb87d61eb43d587af15e6372c7988f1b0ff24f849fd8ef708ae0d7c73083ef0ebe163c2178e9f0c3e19fc10f953a885f4f8423e87f92a6d0fbe3d587af1b961eb478d87f927c211f477b8af115e65c2c2db83ee884f193474343eb8f561d541f58ef687df193c33f823d18fd0fae3d583e58c9a3b321bdd5291e690dd604f807506ba55ea1b8c7d70fbe127a1a7c34f17ce2f243078bd686a30e9cb7c434f979a1874a81430797522ebc30e8bb88583201c2279462856f3e7c295904e854b1a74b4a42a18e4e16f214fc7f927e62aec077426988a20e940a8947a84cf1e9c6c642658e5e1d9212fc7290d65088e396974a84171c8c38a4201824a4c620cbd125033905e63438f2482e71c8c17a871a82e30844ae696e3025659220b7c57b041e246a0b5c35f29e904ee2279458827307549654083889e128a00cc4b31af9005608193e68027112cbb6401180ba5b6a003c13920d6001c19d82d520d1001e008800700264ddca604013800e24e409d80110236020c8399061269241c4009905d1ff2005483280191046213495e853924a252242f886b528c224fa041c58120f10066830801520ca004c82e89391ff204ec008811b000e4d2483880f126c205bc29c800520de48e481f86b50be253bc92d893e802b548449c8ff9027641a4041801101e2036400a931d104620ac44288a102d6419c871801920d905ae0418007269241c436592188277001cb0f80108107001c1e9808320ca0334009905d002203c449c92af1ff1020e1e9934920e20334009905d002203c449c8ff91fe6418c9bb9075263a208c42681710be24d1a03fc3a12ef1001e1ba8006803309649ba40078032001c832807f002203c449c8ff900d210ba03fc01320ba004407880d912723fe403f80151ef2025404980c30006003c833905f26c2099c21b94f91046526ca8e884d0e4605ac7d1848d276d001e00c801320ba004407889391ff204ec2408007105205cc435906103fe088c3258228800f004407889391ff24d840418003000d05ce248906a82770064009905d02f2153c00340838022004c82e81ff20c204eca60400782e641a4009905d002203c406d89391ff201a448d883d25922b8c411887d000e17c404182a10a3613dc35a851720e105e6009905d002203c449c8ff9012a024c061906720be27f495741738032004c82e801101e224e47fc811520c207fc957906b07a6123c0b980950126457a0b9c01320ba004408a906103fe046483a80f112723fe4034891b058105be49c8ff900860044078893926c23fe200cc01320da004407889391ff23fbc1a79064802705bc129801100320454830811920ea004c2f895aa82df208c0088019023241d409dc0f1127205bc7fc4019802624e47fc9069003241c42ff860120ee41e409d882311d605cc83a857b0a5e199c600837120dd05ce00880f101aa034c49c8ff900fe3de4041931d26c20c1c831803b0a1a099209dd07712723fe40b9852f027641d20b9c01920e241e483b89391ff241a400880f106f623bc09d90750af6199c2d285ab06e24ca43b1906f20e641ec60086c506a104ee1298013003241c483c907720d204ec832833b12723fe42f8801101e201a408b9061040619a414e90730cc219742c485390c5241eca44875524dd0066834813b20ca0cec00985f102e6208c46992bd02f2065c10582a1003213f20cbc0130be205cc41188d302f241a409d9065067624e400892bd00fe41d408d857909f2006414f83d3262641aa0bcc9391fc105ce49c8ff9002203c483b8527010504ee03f801502764b6c0c1413b8026004406c8f7902fa04ec83885ff0c0209a436582b28277004407889391ff204ec411931d2a4104ee00990690be2004407889391ff2234c8358197056e41dc831931d04be1ad427f85870275004e03f801503164d9c0b9907100fe00540c58185002203c449c8ff902f2082c83a85250106004c4114179840241a419d89391ff205cc838807f002a062c0c28179002203c47f3880a840301fc00a818b040213ec8364201802201fc00a818b07a603c449c8ff9040241941a393ed2105080603f801525b6062a0b9c07f002a062c0c2817907a6004407880db12723fe47bc817320ea530408c9061034e41a41f583e907de0f94832906d288a0cec10086b5054905ce83b807f002a062c0c2817907a6004407880db12723fe47bc852f084e41a408a9061034e0af41f483ef07ca41948369445068e080435a8172884f24e42cb807f002a061400883612712046a008c01106eb109c83c42c789661442160c82302df4e9483b4011858e41d4160816f20e201dcb408fef20ca0cec49c8ff92ff601fc00a848b20ce0dd483780430a5630044a390811046025c00886b5257a094c8399795053e16441e994b720da0f64835905d262656b21bac48b20ce02741639075058205bc83880772d023fbc832833b12723fe4bfd8069002a12cc1ba883d012e41cc2c894b701de41b41ac85010d6a1d0c840851b24a114060b79071012e41cc2c893e886eb122c833809d058e) (q (ReplayFast.packedGroup 6 0x19f26a0c7df0fae11d4a728d410fd94aae3e6895712623bdc1858700910f1eac3979605254e586c77b895d110e207408287648ad3247c49895150ad21392953c7ab29a905ce0b985932881096e12d834105d14a967f496ff23354a8e391869f05e61c5a868c45121a14a7e91592a107ed41ee3098bc69db741ec62d864b1db54a762c99734a50b024c998526f8bea0cba7a3c219086a3d1a890c5252241495e2b186fea47f11ac221843aa46f4a64a1b9672a41f01c402997eaa41719443268c42a40f186430f8ce2a3f72fdc3268bf496e72dccaf951f7966605145ae51bf8ca23ac25b9c64f23f52d9e5b28b730c262d9a6b1cd63000d46c6a4487c30c0d466e01f80fb26c145de04a83391079457e08c85c0974f0ffc5d343c3a3d645d48f291db0786464a8a0d021267a5d5a892c7fb08d6020a886c403293d44262f985f52235441e3429292a20b0bcc34f8afca1fb1f049ef50fb88f61d7287ac80b0db543b607b92d4a0fb1d54a10441f883e41f422a8c7aa1c75ccc24350df8c92315a867c7bf0fde5004848c2150e79423604c832a990719046415081806a00940b14e39803a009c038908096bf2d7c32286511c71107e20f94e0a103058c0d1441fa1021f649c197bf088e11343ee93e1083e52e4305924b270a5a5499290878a7240aa20fc17d083e4db4992489f812618c42c0958886db04041b6889f04512d4e5de814516a5420ebdf82490cf9420622a844d0fb25efc33e824920ff0854bef4c378c8a3bf2619d62d18c12d7e61b864118652cd65e48b35028a2d7a7cbc7ab1f2d41f622a844720c541ee3248651191141e622c97a08c0b175c3025077872a450283ac7df2eee1aca831c5d70fba1f6498d906520c518163028634a0e7175ca4687bf282a181a838c2190e7941be15f951d065541b61a38343230518162eb948d282a1812835d36505b541a690c82b306ba5d2a833d7851a5d4196a988634a0c7175ca4687bf0fde575c10c8f46a0c31e643c9879f04dd417e09996c2a0bb1d54a64446383fa118a571c69715c53b3608b8ecca09f07f4baf46d980861b62826c58b26850da6bfa8368a08f113cb2b5045812a5f6a423c10d108d1d2e38f874aa07f113cab041b78d4606da810c57f2b3d3e4e3c78f928eeb04643ba5013900e097249ec57912790dee332837a8b071fdc2c14c29882e30a2803c40728693fe601e97c69fe7064cbcb4fef8be65d6a7f4c1cb2ea93f9e38f974891171fe444546ad83ba1ab27f0c7bf27e5071e10b81c69fbf49d4b3c4a158f4e28527edc3ab2d951d3638f874c9fb31eb4b0e4fcf8fb245da7e3c23d2d1d30d60109378913b1e9caf6461194a21842441c3a92c81165638a871b0b2a466a43ec109220520be084882e88c703d461a432f840a5ed2152c073013a0984094805f00720d5c93c821b287610cc19782a503090f0e1e18463215d0f0e12b83c3257a208c02383ed207a2f3416b91bc88c7095c1e1887d113a0d24139829b110646f416d81050ec6118c9aa4fc380ba12d427548838d6e558c95e8823110600241f68fc291071adcab1888311ba24ec7e1c2d720793ee610c94b69f3f1e5c88242b7856e3e7c29385230a3e411a15bc2b71f7214b4294904c9f7347dc2979044856f0adc8fc4fb1ab1e47627d2c7ff0cf13e4e3ca879d0cc53e4625992c29efb0d9439b87669ef3113c79ac3870476129a798c7a5210d3c6e22a84f08fa71ffc3e94ddb8842376a1fcc7c12ca20e9c23a83f89def534c3e64edd827a5aea6b4c51d1ad1266e3d2899a9d9b163c0b54dcb8ee619e26a3d6bd1a8d363623d95509ad31a1435c42b7856e481a697d7bf0b7a19e2679c5a1242533462f6900a98ff46c4858830d237d1dd62c78774979b21ec41897d326b52e8607787570c7218d4a0387970f36596cadc87f3293a1c7259bd7c115e71d5cade4af18c6a15546ce80ee95c71d54a10871d0e4648aa56fc7c12ce92aee22481bb26f529465288619264529465cf8613174129269058edd177d214e4298d2f20fd280617e827093fb11240dd963a881b1fd420649b98da21ae24bac2db12db0d6c15949639002112c20a895b87921e643e9495388da0ad24a8c4570fe5252e120890a85a71c84169493f8ff6110cbf449398732253a497c7ab299a1d9248ac04909b65e6c05245d584f6247c45285d50d51242e1c384a691d307fc11248bbae1e3e4a44cc8010896599a445c7bd10eb1d6c3f54863aa264f2c0bf94de90ab01dc5004853814234bc88383112219202e25f85108eef008c019815c8e9f0364b09474582b205447a54743965e2f0c0a28b58816f042405b40cd8826432a060c62311fe240c469886909f2033406082248e83161433485f309f213b4311473f8f7a1fba39ed39d0fdd1ce62c585588e2314e49d547098b0219a432d46d98a5a5d4c97a81fa8daf1604a5e41f583ea01640f946d580be016c0fb46d3a83a5d5a368c09719a1093e06980dd049d1b3e17096728d7f04bcae344298e0226e4214425fa8ae0a5412f41c38256070a356c12b0422070a331c4bf0a291986401948a8cbb58dc35645d3882e36f22d3c15900fd160e3a487ec8a9f1144ac983ce8a03135c35344ff889651e227ec44b2ed6017cbb64405873e10140ab83cc89f7157c1bdc37b0f52529a247c45503e5015602f80550345) (ReplayFast.packedGroup 6 0x1f344ab88a5251226da072c06700e6106c71c402787b6007401381630356165c033807700ea01c44c8898d08360b3c07286f50dd2548c80190d721a6436407e833b23de26ac49789a2932301cc71c899087b7019c225841107b6201c51f84a7048a26421edca9503565c8c54a807100ce104403a82db04e60a441ed86e913ae265c3e58957123e191c5174997952a019c208861d1326265cb984a2f9582525c56343db80ce112c3d383da94270a5419a49d78f5255c4492496b932e25aa492c7af0f561ba451741ab937e01dc03881ab0a8e00ac00e84ee83571bc44df40e381c6284c033807500e20b6c37886e904e62c5458c9497124a22ac97f893f14a5038e37886e9162a2c64033844b08225c9c03a807105b609cca4b891d25de1a1403380e3004e201c51f849f13ae115cab7893f146e294c0e087b307325e8447c81ab0b8a18dc57d49bf937e2636033841b131926fe5408067147e039453a864f137d28fe403844f25cd288e0338073262a08dc71c4a1f8e461c5a503c2452e41265e033807300e208dc88d43c7878e265a501c3a1247d279e4018f30938f1cbc4a049b988922c0a4d9c57909f1269e42c85590c5206ba073c2cf00fd019e0738067134e1ba44c649a780ce268a1e3c6131325039e07393290dee3c1a073c0e700ce2632073c6f101ce2acc56040e781ce0f1a0a0c62d0281246622c96f724350f1eb028957123e1a1435183c70a021a9c56886f515050f1e0728a6f0dea2a9a073ca57078e58144b088c712ae22dc48f86850d461f2435a806700ee01c43b094970d4e09cc26380e7084624641b083670df2151c2cb892f0e5e25ec4d3898508a2404439197ed130d24663b086a30f561f2435a8a1f0df1039e3b086a30f921ad437c960512ae247c34286a7098e1d8403b80710a8e165c497872d0912035607380d50b7d12263e094a680cf0f1c205806688431eac210406781ca019c6ec44218e5e3bda0a1d1f1223d019e1e382cf078e01cc0388027003a246403384172e7d04fe4d986511405019e10f86f51232288c8e783c7138e105c2108ad70f5e281c1c98a5715a2019c33a8ea50f9a4a5422c845f08ba255c4ae8961027e050c51f8931124e231c244836113ce0dac80886f10dd22b345608ac709ca1cbc3458277137125aeb988a9492330f1c2108a2315ae2a2451191cf12d61ebc50387cd14ae01cc038895712c222944639289091204f448c4a8994462a2437a89e7a412279a544c6f5078e105c5448a23078e108456b4a8986c2288c8e78a070f5e1f344ab88a50de21ba40399289027a2b445448a9b1a6e08e43248a9495132a245638a570f5e1f344b088c712ae22dc22a8569159a404439197ed147d288e8e78aad12d61ba43788a23153e2ace3268a9a953f1ebc3e689570c9a22949448cd1153d2ab61e384211559291622a87292b91288e3268a02943f01dc038900b2e365ee205ec0bd00f928663fc96a292d7105c1e3c3c712d6264a4c8c9910ca225da4b5d725143225ac1e38ab31f3e288a50cc07100e606944b58a45078e281c9918a1f20662bfc50c5033843e295c22b8ea4948b01c403981a504720ecc71c4a1980ee01cc88891150be6445a4dbc651143125ae1e3932d15ad0f1e99683c712d6284c4d7931102aa40ca4b5c96b0c8e2a5452b807500e601c498891cb034a055410f93391446184c998911523260f6432789b694474c448e581550f4e01c403981a514ae038c03b933d08ae182c5118459148a1fe49ef87f10e7e43cc8a2879703863d3e7a78634a67b087c52b8ea514454ce63238a952646472a998c61328994c5603980710349446e0aa819c878f3c1c9968a5722365c7c0a38145027a0f1a4b7c0fb01fa4c521e3c6650a364c444d7896f00e601c43d68613078e445481e8961118e4cc40ff933581f65cac112533180ea01cc0389315090e0d8422b935ca2370ecc013801d298a446c3238a952396265c0b0861321dd472e03980712395446e99683b300e601c44d781a5223638e28e5d1cb03494cbeba39114a6532b5c556c64d1559473e50f864d1431472e11c8e38a23708e4b8f4aff95fe01dc03a91cb07b2443e2fb919295ff01cc57f910f0bee473a819c64f13ad2bfe03b807500e640ca541ca8315fe29d2819d1cb22353e7e03980751f3e01dca3b5031a06240cc81a53238f8255c298ec72704cd44762cb826494bb47c488e4a5794ba193452b42fd8f3e4aec17e8440a6370184b4553198e460bd4a33843f0f261e743f087e728814c4e3d084392f5d252e20d894aa62301c403981a2902f0aec40b52578e2a1c6c1ac97ae86af0d5c8304df5a4ae37b42cf8df4a4af166c2d08e008b331cc42cc87649de71cbc92b876499eb3bcc67a861319cd4c2601a8027221a4e84be749378ace24da97dc09b2a8d46ee3ea8678a14346ec8568105214146ee07b80f923754bd63ea87dd094d4bce2c897dd24a14bb67a68ea91e094b7629b92db80ae4e9a969d5bd08fd4b46223843aa3eb15dc2b385a52612029a84ec0950122025c84e51f3ad2a5c0a8f8d1f30bf617d48f851f3a3e617dc8fa52cb8bd61d02964c5cb1c91137e2f5804d09bd1d763fc875ca58b1e8495dc5df25754b0e11c848ea577177401c52b9a3d61d8c8de52b38ca23af2957c41309394ab62be87630b552dbe3fc93df16de))) (q (ReplayFast.packedGroup 6 0x3e862ec8fa0a417091c4855209a57247928f9c08306c25ee28f8c41b15a1478e1d0841128a9473e22991cea36352342eb91b12819474e2a4940ca3635b848d8860a8107201c11f8082a11310448684ad1900e422252bca571d25265e4cb8ad0a39f08e40f981c70341310610e80ee96072c0ca10499d933a31025cecb250ca22e72317c62f2865472e4a590d6a36f1fe40de9082a03b0f1c80e4c41988a190c620517d8b2e23126f0c5971bc1311e62386510c9639ea623cc470c9231028aac37306fe03ba88fce830ca2312a88dc0db01d609226a0c7c11a8142ae3fd84930fdd429e85585670ac6429a855d1d30ae242aa88bc46d01be3a3a888c75f0fe143d6b6e93de90eb1efc43a407780ee07da823c8b32f61245e170872f2ce6245c4a0475d88f61d72743c7b716de580a615d22d25421fca5d0c1a7034608ac0c5419785a2065a57fd6e12cc52b263cd879f21e92a265b787ea950703740748a8894070864b37493f95062c9245dc777079d122e7f088ba86331fec0419047045a39dcb52405588d642942358c2b07424fec50190f308260334a50893f2c4e5b8c18c805504c20d341188241029e1ab401c83010aae2e82213c33b02e311ac8798a030742104449f962728aa0ddc0b842fd9b2e109c564848b14f239d4321920b15fe3a1a00ec01d05f9436600e92faa1af0074be050d3803a4b12819c01d25752dbe00e8b6ea00700748f94595803a16525d0c01d17412bc600e8af09d9b00747664fb9803a3ee259bc01d166d153e00e854e84bf007412f46bf803a1afa800c01d28a53d2e00e8f4a9f4300748004745803a1d12431c01d10c50a7e00e829e9177007445d4f9f803a4b62008c01d00213d3e00e9768819f0074067416b803a05aa798c01d1f413c1e00e94569d5b0074be64e8f803a5c3a659c01d19653a3600e92d69d030074bc14e7d803a5dea73bc01d289d38e600e96da852f007414b4467803a119a714c01d2bf137be00e95929a1300746844ded803a54d2658c01d19610eb600e83ac89c700742714839803a20e26ecc01d296d364600e941299a30074a144c49803a5122621c01d28a1301e00e93a0969700749184b1f803a48ca077c01d01dd2c6600e92228073007401c4929926224a258ac2cb0f012bfe00e87f72e7a06f4afc4ac989162b24b424ad19886194473a4ac989161fe473a864314ea3a1a541c145169528be34e969c8dab2c7436a49b78742105ca2a49aba64a1fe4a7089258b1e34ba245cd97132e109c224848b2e7a06eca2f91e3124a46da245c64109151de631b94dd0c71109e54186f3150626ac21389b71cea482c3bc8e7524163a4c7158ac91d1e365c53c8a2f262e2b4480a8e8d1b26332c1cc84592c0a0b8457f49b7936e265a581d2510db52bfeb948956936f109c54189b70ef31de46cb4afb889e1fdc3a4948b0f1a56f23bcc01d089e27449408a2f26de1de42db85b12e1e4c024dbc9b7132d2b5e3268e2895671d243fb930b0fd61e5c3ca8ab2932f193c4cb49b7936e365a568c01d0f824f7c23e95f8945f00744e887910f1a3674afc49b7945e2a0c21393170fee26ac5298acd0c9a3a0c73b8e7f1b22171c4db4acd8bae4f846ce938495932b046cb4ac78f4e114ca454ac18e92529c387930b0f2e2ace3e08fe7293a18da556c1a929192a9e1398a3a88530b842144a9f87d25e1a54dd4070c712a564c38e909513007407597a528a51e262e287892a4a18da542c6871271254639689508ca70e6483c845915d64a342438125039e06bc42c86529507109c6cb8a818ff229d64b58d2f14df1e5cbc24a578c9a3a0a529c7c112d528de00e87bd11165f02517c64d1cf9288e90e86570b2e2b22503c7990f3a0e8c2c1c58324f23f9a4ebc7f7263926fe22c93b092a71f044a949b78f561a141cc8b1e935f00743de87f92b82222c9ef872d06be56fca2949ab9bda19346f749a38f7a1d54b2e907c933b19443228e78884f109c73c86411ce9109e3218426932f19346204993888e4c6205cc0b9251e016c1694991882e495236ac01d088a06ec36a945f02b20bf24c6c94312811c2e943870b087d261e3268e80930b3a4cb148eac9303007495d976f00711b5603f83a1088a06ec36a946726f51c3e3cd87950c6a1c3ca53497b980e09ec6244977803a4daa4b5c01d13a22dbca5349258bba4a74a534769829e0f6a20ec7552e810f6e00e96be878f00741438cb10d3a4b12111c2dd04450ceeb2d878d0f2e1fec235873f0fe2110c7a7917c83571d54a8d413f8e461f82072c6970eaa1c5c06ac7d72a3501deb7d81f880e710dc0e24071803a0564b46406782520612015d63f03090076033801d083a4cb400e40278d16557a00ec02b003a009c27786f11e0d009e01382d51e0e01c437880270596019c93687990f3e3c1c374976b24aa035403b8073135e264c4ce89a3130e26144eb80e50c120f1a072c6852532255c48f80e39272178cacb407181aa3c1c013806706fa0e241b0807700e2151c2cb86e90de226ac4bd899d1302268c3b4827b22aa525a06ac06700e601c45038067083625ac51140758826112c40382450941009e01381ab137e1bd406a901300cd009e01389af00ce106c0718a84804f0f6c033807500e2009c13980e52a460b6c4c68407124a04fc038827300ea0b6c033840712ee) (q (ReplayFast.packedGroup 6 0x9cc6ea850d2192381c73693ed075602843d783172c8e1f2a310c7c91a76356c753861f0c4237cc22c87af19ce3bfca71852911892a0e3de8a83089610444bc965b12161fec7e48875222e0e1c253823b182341cc63d4a838dd22a0c8488c1098570bf44b58c2a982310248d88c7a95071ba460887f927c24e1483f8219291a2a0c992872d0ff20bf4615867f0fa2165c7c74c2b8c3e423a608c7bd0d6a0bec22983af1822375428693949823114c1d787bd059e0b0c60880370a1a4e32608c453075e1ef4608879b0f3e0f3c0388c2b04e1304622983af0f7a30441df8aff95fe181a608c4530f4e30447684e159c3618fc70a4e498c425f82542c8b70ef617245428e5e9c271ebc3e58957126222dc59e8b791e122f14317c3990ef60b84216862f1c91371e3e4834f0f5e1f2c4b088c712ba207459e8bc505c237a46e38e089c0f0eac70395a105c2384a703d6ab05c2381c31f8e08a7db59f4b1852c98ff2433a848c4452d9139f623c873e98af4b247234c1d8ff25c4c84893de9837307462b4bff882e37bc73e42fb983631ec61c8bff0f5e18a422c83990f9a3a944ab8955116e22b490d907905f659929f3c23f2dfa04acbd842f185560bc29f2c64717bd3b5632686471da9375e3fc888b0f7a549c6eb877885130a2445d51cf8c9a4cfa8e5d6891e0543ce323864d175d43ae1cc97f08bdf19342f785c71d8939f673e803307b532563fd87bf2395323e0aa91ce92171fe44854a3f882228fc1be8cec987b191c6834c3b8bde19342e38ec68a0f4b942839376921710444854c2f806a156a485c7bd1116242a616c1a521e65b0a60ec64f183a323c5fe8c73187630b430993809807308c64a8c03187a1dec6174769882e11143b496e280eb105c122807521d6086cb9053d9851e055c27f4f99a7c2124433d4c5598aa19447cc42f185e209c283dc61318e52f5683d8bd4a7ab1ef44b54b6996d218745b253d38f7a4f464b58ebb962e30ce61986510c8a3aca283c5ad0a0e4b92634cebb2c4a31a275dc64f0ca23aea619cb17186531ae9c88c6a9abf18743098d5e8947506425145b58b6a28da9dbc44d06fa47c29d2c58f25a54b969f094472649141e2da850727c24c949b6860a9e573c2c3098f2aa28b1eb43d78dc4a1e7069c09481a485f74b941ef8205039e0494bdb887a836743cc8a281b305f603ba6bdd2ff2bfa35ea952c63125494e8e0af8b5721dd4e860a98638a577577cb08527f8abe467e95d873c98af3c247054ae198ae2b82790cf21233d3c266da8f0919d21dec7264dff8f5637fa09dc7250f4a04ea89ed64f24fd39be6ba864d1aed36066c1864d1b01368e89e8da29bab3d4414782871cdd36e66ea86471b714e7695d85d7237259129cac5d90c054e362299065079e056435f8602a0cb1e7c3014f5188a64ffc1e881591bdd3b4603883ce9cdf114c0388def079530c6af7864f0c9a30c260dcc1b2719388611a867e91770e8c45d4c139826367c3288c149827193c3268c129bff1eb43d78dc29bbb336c71f93811bfd32063ca906498b7377462d86431901377632886451da1342e7a88ddd1a1638849c08e6ea5673d1c9ef4f498522174a780cda50c863722735cf011c3531ae9598c6a9c3f43d46ebc1b50e792d2e2ed8b4a9a0f10247a48e6b1bae341c9c08e1ea727191c6eb53918c9e193462d51bf8c3246fc62f538d9b66192c60a4c1b8c9e306a485cfc921ae32cc48553898c32187c775538185c229aa566d4a9159915562aa8e4c9e9719346d24c8b882e1e9c1d092552dc60a1c147814f1e96322a9bcc23f08114dde88d867aa0cb1e6c83294a6a6eb19343218ce4a6d711544cd4cf9a6aa07e21d5d6b719f10ae60ba83ab0572068a9b3c0b52fb14d7eba593bf0eae15629aed62f02b9016e02d805f03f14b662ed92d8a5db11ec3a997189d531f2454492ed1d521884748522f900e48ba9add0330c694d5e14897ce97c32f0c3238be0a62b4c5476b4f059e0a4a5e3239296a69b5cec5e353498c8254aa9a3d7850ab5284e3948a12a68b114ca38534380e2443294dc7a50d224a6a99fc61d0c263b0a702ce050c2e3822631d5db18c54b663e39706810f06840d180872a01437e86f92d8a5235aa4948533d8c6e31ea99cc6431de94cc693d962ea47f1f0423e87ee979f48fc5e75329a4663196b068c6497a32f445e153238c9a2eca98cce4f18cf193471f4bd18c262f4262bc64f0c9a315a570cae118cd4c5632396aea6231cb4b8c528d9dda193c63a49b9a51a26e2980cbdf0c3a2f02780c6471c153b5e76b864d1e014bee03084eea5cf187477652d9990e193c78050df8c96437a96bce690c8e393a962c021259907d60fa92cd2f614aee2eb8d9ca5732d5c13d8b22a33f467c77f52a1873e0fa40c2812907953a6625996529d173a643098e8a9c2719043238e12a52b2d3c3098b5098b3588462c406580ca2ca2782cf050c923af2947cd590c9a3522946d4432ae94a1e121816a992332443278f0a98ab31f43218c54a47f184c5e04c0f8c9e303a919c64f2c150eae1d5970095131fe45444e3d8ff253849c18b188aab193471e45518c6a4a042a885552bc1325e4b48c96a46311d44dc501d8f8211d480e83f8a45b17fc3d05223873e004c911812907f53f6e7ed9674880b0a3c202522399625daa645c6bf1915) (ReplayFast.packedGroup 6 0x97e898825e804f1ec40134297852e3d425bec7c90846139c52891d696f745acbea8d3c8d131dec68f44cb89961a243534b318dd206140af87c9084643bc3718b5716620bf40af87c9084643bc3e88957123e545c59481d703b6074c8ad90af227e1d3c88d821119a12dbe631861d0c2e317a583c06127991fce14587f327991d6e5c6861f17111a0e5bc861316f506160c28683082e5154614879918a62be475d4683830a0a2c341807f24aa0e8458e86e30f4e1b9437482d905860bf4583874509ce0bc403887bd097e0adc36d85b90eb61fe46974b07a7a6314a138c2ab04e11a0e0c286e30dd20bf4341828b082242241be87f3225a1ba422886e309ce2dbc9e647f380b2014c83782da8d0706141f586e90dca1a0c37481850dc6139c3f994550f321e7c17e8a3117622dbc5838c5296df51543ce879f21a21ba41458dd502b22df45b74bb18f921ba430886e309ce1b9417e82d7151216e4a794b7d8dd21b9483786cb058a13141da82b696df515414582db2aba023487880d920c11fce0c286e507d61ba434187f2954f5034929939c8fe70b5416c81850dc61b941f586e905fa1ef427387a70fe62a9c40582b70b7216f40698a88954f1e7c5188aa727aa2df2553c7c90c22139c17e85b91e0a0adc3628aa716dd2df63de8a890abd1fce3de80ed01d61d6c23f87f296df48048e1876324092c1e9ea90bc95f31e7c959863695ab4ccc97d468393561a0a553c65d14a313542698ba8947f1f9c62041858dc60612518d7091521285e9998d7c8d0746c42af41858dca061232ecbc10c9a2ec2310c621246652a4aef462198ca3adca54933885f713542698df6830b18840c2936305f631aa310c621089625e448582fb1e0918860c2841705f618848a28683142e1f2c4ab891f116e28c41d092552d3609cc3748c910cba0bf2518cd0b1742193c601845302aa174c11c827303e628ec0d48de31c4a41e47384a178d06451420b8f2b14623c4c343922904e6495450b4a31a28a184c2f394e31e59285e20b87bd12d61ba417e8c8f0f691a0e76d8aa71e4e2f72310c18505f6322c9648c8b1db62f7476d815508a6285c3e186e91d51061617d86210f8a0e7c158840307ee0fec10d818508965dac9508c351f3628fc5288ad50c8e2c1a0c2c621073e1f1420182b107ee0fec10d82fb0f4e2be40c28fdb006a04a4341946b04e628c45ea95292c722faa57cc39f08061e9c2d18a310f8a4c945b7896b15f128c65188eda96131a1ca7185e311f12a9e2048eda8c43188417d8aa7182a1e9c5be8bd5228a1f2c4ab88b71742193c3208c031bae2c2260acbd51db630462048bdd9a0e191c5d0ce531b763c4c67793811c1d2df622296c696133cfc7328dcf1c2e4e0467f465d8cba28ec5be4aa78dd20bf417d8ba1154e0beca9487cb12c2231c4ab86652d9222dc222845320c6300c5ee8b090c9e191432886531ca52e8637482fd05f6392476d8d07236259da5bec4d51e252a9e30f8bc6950b1a64b4e4a51aed60a1c27e80130d7e1f1420182b1244614349e54945873e1f1420182b107f61e9c0bf85a31961250e55385d28d531e9c90142fb8f7a0bec1cf82b108060fdc23d847d0d521fe4445894313a22a424a1d7bf01dd1ed630c861f12d6317c3228ee68d531aa417d840305621ba43da936318a51ed61cf87bd07ee11f41fd82fd0f4e4a8456f802b1c92114c094868328d609cc3da8c848d530bec1cf87bd08060ac41fb847d08da1ba43d38e330b4629443fc93250e5a2a144b594e121062a242cb93ff0eca09cc4a18945123e25643e5878306f61aa46b74a8585fa187c61589951ba929463d382fb073e168c20182b11c661ef41fb846d08ea3044518c453075e375217dc62105f523de147806107a118863fd83ba85f71ba431082fb21220e842228b1d0f7a1e9c47b84170ed25b8c92a8037004a1a6493890d329421ab4a4948f7881223dc3d687af14a2370247bc8f708120bf43e5895d103a30e4bf0864b0c8e168490e8bf691ef1f2474b42fb8c421ef437488f705f61fe45428ba114622df4a538c1d27be1cf4396859704321d9431b863912861e7c2a488b712625a6c2328c1a96fb2df45eecbdd0c9e190460c4bdd9b62191460a4ba18f5e1f2c4ae881d294e378460e4b7d88a65a6c0aa823903e60e9487a4a858ff20bf430c861f1b5e1ebc716920715061f3217dc8f70c420bea528c64b182d0bee20b86b505f65a6c0aa85d3074a0b445d048f78c421ef437482fd11ee29444b58a8529a23c045be96692faa360a5bed4cf1a752a163d787cb12ae384c3208b7d17ba5f545428cfa9a771fe41bd8caf0f962a0e4b088c712ba20741b390cd128123de17e86b51c9216646dc87af0f96257440e97e10c8e1684728921d16791666541862905f607242cc88e711ee191c2d08d83224e0d9c65548f79b825f546d948e79b6a191c6e945998f5e1f2c4ab895d123e24c440e85991a761a1ca8a95172526132c6e38b3d2866152c47388f70b4248745c64d3b9cce340c3d787cb12ba20749c0921d0b42386a541ce0727da0eac3d787cb12ae247c45b893115063ccca8b862f16f12a0e7338a6b1c2918865418c8b0c42112c4bc87fb10ea3252645cb1d191518863de862127c2037c54446218dd22a0c20b82fd0d6a188417d84532d3605542e983a5142e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f240bc85d108461f444ae881d07ae1b8c37682a310ee1af45b887d112ba249c0138b6c8d7b366465389c71b350a8e3718dff0dda1a8c3e8895d124e0a3439482a31b8a318c6e142a38fa225744938dff0d7a45d418485ef0546307c22a864f182d0a8e16b82bf207a464c0208257050221bc95e82a312be1a2c39d8fd88d7b326c6cc45ef9b2636bc6db8e9b1b750f5e3e88957123e0e740bc83d709b3136417e951716d5136668a8db52fca32aa1ebc7d112ae247c3e48179073a0f5c37c82fd166213642ccd5171e9513666da84d91b750f5e3e484231fa61b9439383811bfe0f5c35e8455202a307c13996c511cd0f5e3e88957123e364c6da916b1b3d0e760bc85d1243e257440e8599131e1d0c0c285ef11f619341eb839d1d8d0f5e90f895511fa25744938bb30b8e1ebc1eb48fba43e257440e8b3b0c9a261c4e38e7e8bdf1d0c49f8185131e16642e8921f12ba249c4ab88fb0f5e05e44f185ef1686487c22882910e52257449382d5065a0b74597864f18ee4a9c63a4b2f8c9e2ccc0138b2e96871ebc90f895711f6257449385ef12c2231c2288291116e1ca4bf6826905aa284c057825f2c0213a40088641096e19345a18df91e523b025a1cbb7004e2eca2f7c45105220f4480b813d098e30ec63185ee93c71ca422887a726de365a3a1c98f0b32174490f895d103a249c3d787c902f2108c49f86e313c6057c87791f70e86271c6118b2293c705e42e8893f0dc6263c2cc8b4316b2278c90f8c8b243e25744938b5093c7190490f8957116e22941c992890bca278c5a28be117b625ac3bd973d17052d6690f895d103a255c4528ba50d16323c79285e525112d0e22a893f0e520a343e4817908461b8c7e9898f0f92108c90f895d124e1ebc531d36f14c529961c9928926461794add4a639e0a318c98a498f8dda24fe2cc87af02f20bf4bea865c8d7b057c9d190ef2faa24fa2ccc5d1243e257440e89571262247c2cc81850d7a263c032474f8e9e33424c7c6ed131e17440bc8bc10f5e298c586498f93ae16662e8921f12ba207449387af0f9205e4211898f178e16640af8b3121de1be43a18c23168516660bc85d1131e2f1c90f895d103a1ebc53285990dc62f0c5a1c68b138e1cbc665961d19c516665e387c90df20bf45e086b5036e16649ea8e1294cb05e43e48423131e2f1c90f895d124e1ebc53286e3051a318c5e14a6582f20bf45be8bc0931f1f240bc85d10846487c4aa88ad12ba249c4ab89310f5e1d8437286ed17825b143438b0d2872013c4c7815f21de1d0c5a78ca3072609dcbf28f2525720f8425781230702204c8de88a106de4b3c4b790af2aba40f24c7c7af17822c344c78a63a43e255c45b81b705fa2cf43bd82fa931f1f2421184e723ae3f4c80a8d9714a22f0246dcb7b1a6121de6e28dc3138e32b2368cdff0f96257440e864d1b5632a44e38da682f31b440bc84ce8da305e45b244d98fa2255c6cf8da30c8615a46d88dd71b6d133e3268b6282f305e45dd864d17550e7676289c719a909fe13f887711b50e6e3248ee882f3174490f895d103a255c498891f02f2061437a86bd0bfa171c378932308a60ecc90f895d103a255c3d7868b2b7624e41c8839d0736133c5f58b81138e4a9c2108b4305ba0d8414590f12d2649a2267d21f12ba20744ab89310f5e5b1458694390c9a133c26c86d1036e2e144e38b388da30c2413f898f27f91af65e18bc70d16271c9538421167a0b741b08a3317521ca47799515178117f6326864f164d17e607396e282f317e42e386e90de217f45ac817917d117f63458f250c9a2d322fcc6e90ba2487c4ae892712ae24c445287af0dea2f0c5e38b4f0d16328c39784e508420e4cafe92891e4a1aec35c836b04ae012c2e785f90da2117c57545d1acd21f2c4ab891f0ba217f46c18d7f2a2e36243718d7f1b0a59a43e5895d124e362c01386ed1b1d17f6b3487cb12ae174448f85fd0dc60bf45c69517172917f65c796690f9617444aa88fd12ba249c5c68b971712171c1ebc68b2b7613dc35e83d70bf9221e7278e53004e38aa2e8cd810dd2146cb3487cb12ba2074493895712621bd42e88665110e391c72d8e5d0d161cbc272842104ca1ae42bb9757020a235c477864d0b49221e37a96690de22e6498c45d18dea146cb3487cb12ba249c4ab89310de24b5c3458d0b1c8e299472c8a631cba1934b628b0d110e4a9c39784e5009e096449c86b90ba24502685c6f12cd22e663e589570d162e345cc8b950b8e342a6adc7a7268934ee7238d398c9a38da2b2c72f09ca15943b24c6f98de19443228ec098df5f5c6374d0b9272221a651c68b0e765ce264dcc631b35323e64d89c71a71322e4ae881d1ae2328c90e859d1a89308e1468c62983f0cb419a92192f152d465ae802716a1305e6118c17004e307a631c68b254e1cbc21082dd0d760d84195829b2f1531063978d6904c92fbe0798bee942b1e8c50a476987421da261cc7bf151130d623591169857114c9844c1d820a4ab2113c103044d2be63cc8af880ab5a5c02a4073843201ca60dc7f9247d0d5e219835687e30fc482f4c1984c25f22264c03d09911b4603786d0982b0e7c7cd4c03963a3a025f7c04927b5290e1049772942b290c50a470984061c2200ac20300292f465e88bee97bb0d248f742278406089a5d8c0972ec5) (ReplayFast.packedGroup 6 0x474ca19468d995636d46bb87d105c2255c49896b50e5a4c92317c17909b2097c2f181410dda1a322f1c7a7202913660a0817909b2097c5b087d112c2231c2f18179028218bc12f92c90d1b06dc34644d98dda050431787d112ae247c37a84d88da31ca49b7462f84be18bc0bc468da9523c02317c41f0c41097e6d1814184be050463445e38dc61d0a2e8d1cb0c9a0eae3238ed884bf05040bc85d11d9d0886998815c8283097c0a0817904421b8c63583ab264a4b942c793768757437c63d91d3225109fe8fb8bc684bf05e40a0822104fe178c0c2825f0f5e1f2c4ae881d12ae22dc3158409182218bc32686470d1a4e0483c8aad07551a364098ddc8bc7050437185e304fe1ebc11087cb12c2231c4ab88b7114a05e434686d10e874f8499292e508ae163cae5867a8da3299489e468d8c5e4f8499292e508ae163ca9d821f0cf518be20486d1174244a491b8549281a381a2f1c27f028205e43e48423083e1ca414686f10dc6307c18486a322ea0b5c15f903d2326010412b828110e220948ba80410f5e25bc9b0427f8f5e08843e58957028205e413f818504be18ac498840904d230f43238cc71cd21b3c6f542699986394c72786cf1bd1097e39489d50522114c3df825f05aa520414b83c90966419212fc2690e522754378829108a6284c057825f2c0213a4259938c8b331684132427f82f209fc2cc87f9159a19045c845998c8e2e4a13fc27f0f5e08843e5895d103a255c45281790b324c946618e5314c2349c3968393076e4aac4d7868b1c9d1666b768e4a84ff1f2421187af04421f2c4ae892702821e940bc828d0e521b8c378827e8a0f1904732427f8f5e107c53142218dda05063d7814104fe18bc2cc87cb12ba20741108743030a57c43278c9117fa271c64642218f5e18bc3e5895d103a255c48f859904fe05040bc951705fa0884172864f0c8e178c0c28507190e2fec4e38c888bc726d461c8c0c8b3309fc317814102f216645ca87af0f96258446386470c822f7c9f087f908ae2b342428f3906ce33ea2ccc27f0c5e05040bc8599243e257440e89570f5e2c340db86870d1a061431586471a0e178c49c8e1d1027271c65e468da43e255c3d78b0d05ca06dc34386470bc64b2449c8d228d130e6468e459984fe18bc0a087af02f216640c286470d0e1a343158d071cd2331c39792aa8b3306dc3d787cb0c8e255c45292c90b3118be0a0862f0d1248ca3a1c7af0f96255c45287428d1318bc0a087af2faa1bd44cb462f84fe05040bc87f7102618bc2048688902706dc96486888c5f2b34aef45999a5a57fc66345078b32141a13fc8130c5e06140bc862b04fe3b540a0481393ae18be13f921f12ae22940a0862f0e872d5c9448c0e8d7b1f2437c462f84fe05040bc841f250630e49f2427f82f2050431781850f5e0b9458696c50c9a5f54343830905fa1bd413f8aa318724c5213fd21f12ba207449387af0be209fc5558c39252d09fe027872f254e099435c825904fe24f2317c2e50c9e19343178c0885cb487c4aa87af05c918be90f89570f5e5f54452841f05fa1ba4532913d0c434a0c61c422184420502151c6f505450b961c98b08844319345c5414182f20b9490f8957116e050478486211c1505060bc8221030a0b9431781410d791cee864948928191af60bc84cb938630e462941418f5e5b14586804f243e255c49894390d0e257440e88b7123e17c40db86d10d7a0bf4265814105f51af628d81b72d8a2c3402792c90d121af45d046d199d61dec70646bd938e44a41328ce70c7e52ea344c7bf0fee49fa317ce4d0f5e1f2c4ab862f036e30c2317c931116e330c6f482e12866474c317462d9c5645ac71a42e584420614172862d05fa2f0490f8961118e257440e892712ae22dc48f828b08a21e9c3d78b0d22d63ae46208ebd0e4e5fb497182fa8c5b08845e0851b243e257440e81850f5e05e4b628b0d009e1bd4315855f2c0e3c14314912929760992315cc390b33038497242e58f5e393472786870f96255c4ae891f12622074a8a8e3522d638ac37a8ef31ca5050690f8955115a255c45b87af073241e453582e512720f8409381408a071e6483285031bdd08863d781790f96255c45288b7044216643158d5319d23c249448e0b027a2d5c2248409158a1efc99287f927c22a0c5018c431e1518ae3d787cb12aa22b44ab8931116e229448f85f12a2a28ec5a785efabfe0f5a2ccce4d198657fc693439d8d123272110c7af0f96255c4528179073a08842cc8d5325122d5c95d85d18f7e2a9a2ccc5f10f5e1f2c4ab891f147654541848955115a24c445b88a511b60f5e02794390d0e1ebc1c9928904ee3c941f084af0246204c408888d11ea18ac3168465286641e41a282e684430884562896918723bfa110c51b0f5e1f2c4aa88ad12ae24c4452891f0be21a1ca1c9515147608845058c392279088602787af07264a2413b8f2507c2048c110439d94c238d461c86491c950a8e1c08727183d05e60bc8bc50c9a2ed20bcc5d102f20e74151818507ae166437686d10bdd16661eb82a3030a37fc3e5895d124e255c498839d02f21ca437686bd0bde1cec6e285991b851cee3268da70e5211443d3802726de4e4a35ecd991b361666210967306c20b7451943d7854606146ff87cb12ae247c1ce817905fa16645b242a3873a)) (q (ReplayFast.packedGroup 6 0x1ebc3e68957116e4ca434394e3245209cc92a85d30ca2334c3bd8df68ba741443bd8c26870b08e40aa845303f20e140f942e78f5e3c84343922904e6174c629417982f2179417385008bdf184c2f78c4e82f3006c0328c2902f117be5158c728283187437685ef0c2e17bc0a0866500361ebc18387cd12c2231c4ab88b7123e01949948ebb161a5b143148273082e495437a82fd22d65f5432982fa8c3b17bc30bc501028105e620b81788bdf006c229814100ca08e40aa81f3294207e41739355082e06722e4c2911321050662981410c3a006a0a0c01b060e01942f28c53081205042e445e585ce314a1c2d35522e50b9e0328c2900350a06140861f0c323532140cd330c2634c200dc01b05020b9c032401b870a0a042f2801b0a031ebc3e6895d103a140200dc01b05020e143d787cd12ae229494486eb0bd246fc4cb45e58f5e1f344ab88a516de1944b9783d79d6a185c758438587ae07243d783070f9a255c4529289027a0a0400d80650bca199434685ef0bd218b41c291c48c5b3bbc30c8e908bdf08e496194a11a6d17963e486f11d2d0f7e5418c9e85030a041ef87af0f9a257440e83d70a0331ac75d87f927aa19e488e8ae0873b14fc33c428187be006c183806505021bb42f2928f04721ebc3e6895d103a255c45b85ef0c9a3b24280839c8bdf327c90e87f922a1179600d875b07bd0a061ef806504720724332801b0d461ebc18387cd12ae22941c99289027a1bb43ad85ef070a0a042f2864d0c8256ec66d8dd719ad0e163d787cd12aa22b41c983e112c2231c4ae881d12ae2244a3e865712820d9c90e81030e661cc41c2881a85031ebc3e68957114a4a2409e81c90502334caba93748bdf17bc326934919be55d49c08e008bdf3af45d086432aea3bea22ec45526dd0f7e62983d700361a8c18381c907be102489e8f0508ba1b8c98a43dfa27a115400d872907ae19d413986e31e0a4c541ef9579246d17363268cd888bb1ebc3e68957114a4a244ae881d12aa1a2c4e396190bca0a021efd31508423c12140c28119710f5e376801a872f19246fb42e59bfa380465b8df524390a0633a87af0f9a255c452928900960e4c4aa88ad116e4e0422c907914d60f7c09282590502212c0a4401b80ca0b9400d82e798b21a246af8d4d0c2e354200dc7af0f9a255c452801b25123c8409e82e70d1a3194b97907a85cf4e2474542e5860e18b44088c590cca4ca43d787cd12ae2294944867500962554456839307c225844638931116e1a1c58694390bde5acc13b82e51e4a19441cb864503ae0f5c2e686532a76203c22e888911ca0b9cb5a8d0528652046316874380ca1a2611c94008c5b18b4b19862d060e3214afb85ee8c5b325c0e48307227a17be3d796c5161a013c3e68957126250e43438955115a22dc4528393251209dc79282e507c217bc2e685cf273505a622f816907bd172673593811a0505e6228872721a226dc145838128aa055c19a8179258115562e48c56860f0c1c61844d9882e4342183c0650aaa3d2426780650472155418386890f5e38b43e589570c5a352caba84d91a721ebc6eb87428eb71e9440947438b8e253c3458c668c5b1ebc31687ca8d131ebc34687cd0c5b04f434443079e92391c3d783070dda38b43e5895d124e1b8c44343078f5e1a341838d268aab18b403284cf0e861a343d78e2d0f96255c48f85552a2e2b5a3a1c13d02aa1ebc3e6868992ae22949448d248c5b019426787af0d121a3471696370c5a3932346c2392a3e52840f987d90cf91a263d7813d02aa415c693461d9e920192267d6ef1c96193471d41418f5e1f2c4ab891f128501960328141178a18745f184cf135230e2267c06517a60502183c13d20ad019603284cf16c9019618385fd00c90c1e18387af02821a243e68957116e1a343a1875b10221dec320864d16ee52a45d6481192fe30e23adc99518711d0e3d787cd12ae22dc3e48f9508121decb6b46d18c3a2dfa346c1410f92184434686f1179d1a360a086890f5e1f344ab88b7060e1f24bba877b0d060d3ca7185e71752190c5de8501ae7a25aa183c1410f920c1c280868d0de2431a280c3070d1a1ebc3e68957123e2cb459486870a022c9a346c64f00c918be5c6861d1725178e22887a726dd006e3d787cd12ae2294944867500962554456839307c224c4343943929c609dc346864f129e0e5c3288645095e204400d88f511a2186426d430788aa178c3d383070da20c1c3d785e30c5e30e458e92c88c5f1f344ae881d12ae24c40a08bcf0d0e538c4eb862f0c26135c5d5462f8f9205045ea8ba91de606145e843078f5e1f240a08ba30de24c04a71830709ae18ba344c1410eb62e343d786890de22e52344d4e309ae2e2a2f1c45502821a2494185e302821ebc3e68957114a4a240e483932bfa255445683e10d1a1d0c3d286891027115436847438bd22f02346c04b0f9a255c49886872872538c13b894f024612bc9cc939e8d131a245a7861d16a91a263d787cd12ae22943e49289060e17a4317c649177d178e61c929489b30e4c344438588be4ad2196cdf70b3e382212fc79727bd05e639380d9070a41841964141828236a40a08c130bc605e426c825f030a18aa2f1c6ed028205e426c825f0bc618bc0c2868d0c9a19043a1893312b24a646d34743995236946ba8da105c2) (q (ReplayFast.packedGroup 6 0x16e2118c075202606742dc844b0f4e01d43f086f9082225e46ea851505960a2c253849f0e5608ec4a18699006e494428582308a2b067437c841100ea25e46ea8699006e495417e82b724a21b1436582db06fa5ba428a45319d5e3a0c2cf8eaa833b1bb4273844b100a104403a819d202629243d393a9027653cc17e419d846e05540ce44a39d1e128a28ac71d0e55123629785252175092e1258be50b3a2eba233c71920510ffe17092a6860b0c0418280d901d203b460143718e561232120c241174d092e2cd85a1176d09061ff861480eb01d4208844b04820f443d390cb0f3a014c3cc935d05ae25a2120c2d100e908c623392790e361c743eb816b094d01d6125844b0f4e25fc11880750822092c225824106e25dac45d8733131e0b4c37c43718522139c4cb824b082201d41188241051e0a2c1b88531056d0dc692885150a2e53c47c9803501da1c5438e815d18320dc2298c41104825f0c29885fc848308c403a84110496112c34b86e304821ccc865925507a20b6c17e93cd0d961b1c0128059056e221c915871d0e722be42dc48878e46552a120c6e309ce0bf4120828b050e0a3c03a824b0462104415b92510d2e1e9c36286c928421c749ae976106e1090603a844b0dc61b9c30884110b721eec27385bd0b1a17f417e4231882201d4125844b07120df416588bb0e66432c92a83d105a61e643ce96e9279a0094118824112c61be2157d70d128e03cc856424192f20e2417e82b7057e5e944434231a4a2594c38e40cd89ce53ca03ac411089625bcbb580cd074601d4402893e80eb4f644b7976b12f203346f783a308224954125844b00ea0b6c4c788e7048208c415790690df10abe15780ef0aa62b8a4c7c8010dce21ba03ac24b27b225bc066879d074a0e8c208925506fa5ba44c384e72ed6263c17e86f900ea16e415b92510d8a1c724c7c96f12c5261e1698e39277d25fe402948a92eb154c077496f8822112c165896995a2314a3b7d2151dca3c5caf38f4c8e3346342929190882b1c5c38c809f12ed0b3622584151002129a125c44b04960b343b78d430822256e92f83d08edf112c3b782cd11765dac1258805082224fe1c486e510dd1a9681391810a4a45fa166c76f0496112c35282cd10fe5172352c4110d4923f61238e768d4b1dbc125828b0de6184447e82bb127e1dac05b86a492870adc17e493f98e2092a47ecd4304950676209844b033a12823b7c4130496112c3b782d107a20664a2e476f8826092c402844b07121b943b7976b11f7432c1d1886e8edf092c225876f188e092c9ec88050896252c14580b105761bcc3b78e970dca1bb41c4841311f61a94a7884e7056d1a961c4876109021a9247dc41309021d843b986a491eb3a5ca7948dba2ce425c1879182869340b48d0852523450d1e1a08349068e46ca125cc6908961e9c46d824b08220b4493683d10f321e74029935c918700d4012815c85134f341e8424b8496236c22588c3051206142088291277a5dc494593cd0f320184a4087d710de314c855867c91b7236c22582d723e2314a473c413185a4aba46dc8db048a314a46dc4130896236c9f580750826112c865879f27d60694a50933c91cb1e9c58e83a121a5236e148824b11871f240c286f8910f033c9d986da90ef4e5c51d419d87960fc40ce487181f608a2437c975093d1eee403920a8a3b3ec428e91d5207518565f3861517ad1d6e8f391e10dfa46aa12bc257179a230a398c5fb23bd1a362ce85a11d8513163ce84c4881f53c4b01424b881e092c3088429882a4cb2125c429223e1044125842908961a344bc890a8d1b112c37c8291277a4f34012806100a614542fec75b23ad10a62fe87bb0f6e5fbc3468b6516f23f241cc8457082a1b9c3988bc3167a1a2c39784288fe71bbc17e47bba7222f1a125c4111492112c3fd87f310de1eec2509263022a092c074873f22211eee52487f3265a1fec225847108da062488a8bd7223e2f9c2d091e50f761634b82486f8ff6127c25391bd08de11c4931824b0f76043c8f29209207a1d7c8f486b50d8e1b142bd91932242476a3f9d32d17e5103e3f9840f16e5212e1708cf09027204c3278c82902730dc63648119de2193c63c440f8896104c5688807081e256c16480748fe71fcc62e480f8b363b923f9c41326591a968f5903d237a464c857834901fa1a949da47bba2be56a4253451daafe147481b475ba07a14848ed474389aa171c0424733960e0f42398c44b06fa42248f187f28d1b1054225976b00260e7c3dd8c15025259b2344c599004e3b0a329cc9317ed18b630e865117f118765fa864519ad185e60d87c10ba6529c54d85930ab61de42f7c0350381179665d86411971174e23a90fc88b71eb4b1a42e385c6116a0bcd4a902f10eae139831686bb33f4b15406586ba1fb200dc3ab003601943448c128a0f4bfc6bc450184e6410a1d5cda30037006c63480650d12140400d83ab0c9a140600d91ca860f027404c833282f31efc8cf401b803605e418393e108ae3a941c2c21f28010c1e618874302f10b9e2838e5282f3006c0a0c55f281a494c864401b82f2019400d8141070a0b9c3768500828305e40a087af060e1f344ab88b719ea1dec8e78c5308123812173c1790282006c3d783070f9a255c03282e7070a179420b85d28bcb247c32785ee8ba7) (ReplayFast.packedGroup 6 0x3c321b8c28f29fd01b63ca806c859b134426a8ede856b134c26a8ebe850727fc1708a5484df4854298420b85a61c8471c925680ab03a406b805480eb450cbd280cf00e901ee3d3807b2aba044406c807482e33d142fe406d8e3e1d3438a4055871e54fa009c7fb12a6004c208897900aa05c4859806c82e30b04237847116324a02036c411089625e40b8828f00da32c46f783cb025e04ac31b8eba82e301b42138411089625e402a87bb12161fec3d383d124da1e643ce83a31f92435c907886f08de11c49d290ab0cfd01b62088013089625e402a87bb0dea00d4012815d0de243441e58799041633b202ac06d05060154009808b0ff6112c378817105161aa20b8c7fb08961e9c137837d240501b600986f508961fec036828b00aa0a44354405592f21fec225841102e24f6402a894b17fe082c3cc945524da0b3401b82b4859b1fec1bb420b8d3a00dc86b82cd0eae154c10542cdacb63f2486b9279059905c6036828b050e25e4225841106e2314c6ea83872e7a05c21c3c7fb1e6a0ddc15ac7e924f20ad474743778596127a1b8c06d05160a1c4bc87fb08961044b2d8fc924f2314c6ea8f3521ae0b363ab82b58aa608b214bc7bf27ad0a5655a8adb161e183c57442838dea004a137c44b2f9e004c20886e90b3908ee2328f370dfd08b634e871c833b19046e841879e863c5a036c0130dea1e9c208844b07a2432c3cc8979030e004c04486f10f3e49540ce87fb1f9211bc86b84a70b3607a4536807500da1caa0cec2d7030f004c37a80130822432c3cc976b0746061c16d86e912da3f220c3c0130822432c3cc897906fa0e1c37887fb21ae01b41dd40cd977219345e4406d8f322bca009c06d0026112c20887bb00f60b5c568407ba9d2023402983d080db1044036407586560cd4391826e80db314c009844b00da08dc0aa8c2919f101b64bc8dd5004a004c225807b0339004e0369013030e1bb403680cd0026061c0a880750f8e0e7c27e87a7278208b4017803101a6038437295590b760adc11d422d80da0334208839f00ea1f1c3d38187002637546a185d92a8a077431d855e830f03341f580cd2ee2033403a8411073e13f4bb587a7045a061a11dca730c9a29e2116c7c72782034c07085c10062365c15b87c705764e3c1fd4187819a13f41cf80750f8e01b420887a700260544bb58dd52d2a1a742458801056a0b2c1b882cc819b01b4809806d082201d422580cd045a061c14a901722622c7c9ff8f5109661e64301422d900a4c720c3c979019a01b4208807508963754145945506fa00dc2ec879906ed03360669699030e01d40368411019a112c11b822d0a1652e494541878822112c0c380cd277a25e40368411019a0a5c01b96e90d26009401a844b00ea08ec1c382cb25161e64832859524a61acca0687d72dbe4f8a11dc987078210a2066c23b0de60a0c11d82fd089610440368805094e08dc3d38f9d2752033211dc06d0896104411d83cb02b205441e4897900ea1e9c24587b9291e301c2ec87a10d3a1caa245c7a70df23e846ea423b8f321e7c4bc806d082201d46ea915d04750dde4c782db0c061b2c37c428385960e24141434789a613546694283882201b403a89791ea20a0c25d940d0abd0a0e208806d27fe1e64225807512f236f47a883d105061e7c855889926fa1832141c7990f3e08ee1a3860280db01b403a841118a608ec2258ad125b2305211dc07500da1f1c62988070476124c15a423baf7a314a036c0750822314c11d844b100e129c123806d12f2122a11dc38900db01b46298807082201d4225897905062b4425382350a1608ec1e5879f0f320e94304841100ea44bc1488cb1068f143437c423b98a60a0c4bc806d00be112c2088ad1100e129c11a850b00ea44bc14882870d7e1be43e1823a85070b2c036cc53082201d4141837d00d90a0e4bc90cb0f321e7c22583d1100e129c2ce92b1047708ec304406d98a601b424997bc80db0ddc208844b07a258f492a90cb07465ba462987bb12f20e943ce87990f3e201c03a912f0cca17c41d984a12562502c11a8609291a03bc2878949291214242ca95570566556438e910100761be43518c6916b645643ad8a2500da429c30e8283213644e41a391a901f2227a141c3410506444c18786fd216109068d3824084771e9c2d0805f07820a1c360823a8b431b2c16d459d889623ea2cdd263030d165647b88548a2b494c3a394888a174ac46108182891b123486244298f4e575cb4e8b4a87cf1a44390859484831a5c11dd59b1f4200e2118d32b169101ee43f895a80eb08c4208807b00ea112c00983d107960b241d2823b094e1274b7896c30342557211dc23710fd08c6208807b00ea112c0aa815924be06760468387030f1fec253407b885201d411d841120260904225823111ee06743d385b909ce1abc358927509d25dac1e881870966365c0e484810d4a092c82a912b008201ec8b280b3093243147318305a06a472429291c6846308c42259357046201d42088979052e1a4c18287d705221aca182c23100ea104480b8979052e009401b850b25023a5c351844b0a2a0a4437182d3290221bc1829499057e40f48f29175235a42bc8c9830f07cd145603a84110a164a0447a450b80ea404c0ce85b884770554b434231833a08c411d8411100e23d417e423b900e)))) (q (q (ReplayFast.packedGroup 6 0x4c21480d301ba0924a008c7a88530394143828f0f820e7c3d3900319621e6cb8343c78f9206fc04382a504e62f3cb0d8bd085c31f044b5834f1f3a175c51c8862854b021c0df80e5073e039c3e480132f9e4ffc3ec829518f6306c84142958f8225ac831834e810f039c07281bf0f92021c9b18a910f8206ae5448c7a82eb0fec093d05905b5021e20293630f820e7c00987a7024e06ac74b8295054a0a1c1e39033029e05d404392f6854b022c202839f00261e9ca3597cf029e1f7c4bb90d3006e0aa416d84a101b6046428c958485370b8444b41bf81ca0e7c07387a7037e4d8c886845327fe0a6c3e282b12c2a06141fb821b25421a5c15289450b465464070905c85370a6c072839f01ce06fc9ff82730851130e3e596c512ae247ca4b8f3d0c823c3a214c3e5244e4aea1f2d6170c820f9214dc0e5073e039c0df93ff050e44340a893630f4e065c14d83f9aa32130ca06429b85762b7a0dfc4d701ca0e7c07387a70f8206fc1589615030a1d541fb821b0d2e1b6c916802a837f039c07284d7053611141fc9651037e305214dc0e500260a6c3e0859d18f50a6e26b80e501ce0a6c83188bf2fa2305214dc29b0f5a1eac946429b89ae039407387cb12ba249c21493290f820e7c3d38c5309121c3c3968fdb15c20a6c34286ba89af0394073840509ae5b8c0a783afa4aa111458e839f0f4e4072093c127075d135e072839f01ce1e9c26b87c50562061471986970f420ac43e287550dd2314c4458ac884d309a472844d781ca004c3e084d70aae16763fc87d116be18b45418c5a8aaf31ec26bc0e5065b0cb4214cc53075f43f460d848908f650c454d432d81ca10140938c52835710141cf87a720c628bc51c8bfe824f1f041cf87a7183612244e8870f1536434c870828715f9039607387c900261e9c00d80e5163a0e8492a8273024e3754b4d8a2f0b3606ac009801b0f4e03941d08b1d01ce049c6ea92550b365a6c143828f0b3a168495d41ab979e2f446ff92fc824f004c07280e724aa0a1c00d8b1d051e167475d40e581ca004c073812702ca06aa0cbc9d12372375401b80251301059622993f71b7a10a42298196824f004c0728127065a3aec3fc896b20e629d49c187970c6e52840b29350845b1e5ca058636839f1d54ae041278026073a072c0e70026006c00e8c5301ca049c229801300361f242af8c97262a0ebcb0d8dd504e6155c6de940d069d03963de87550d2e34a40728dd50db600dc25d822d24f2268a093c013003600740738c530392006c37d855f1e0a368c64b93150c521f44b0d895712aa133c13988b7115a17646de84d681cb48ac07240e78026100c073812700361fdc5638c528c1b1fdc2cac7490fd5049e00984030036039c38f8ac11ab63aea073c4030026006c0738417024e06ae32e81ab065b1fe43e490cf2a1a2cfc2848b670d061ebc22c96828357073c0d58e6f0f5e54e43e7895d12c22074463832d1bce19346f4432d8ff20cb45118cb8865b1fe43268a23196d06ae3fc801b0b2a352c6c08acd035659ac4ab87af1a762e3432685c7065a38fa2cac01b0df616545db864d178d16560e487d112ae25744aa8961116e207445688c70c1a18545108cab1b3e26bc90e85951b6d18563d784590bb25a0cb67460d916e07243fc86410c9a17645118ca88bb31ebca61839914d6116483c966515d65a0c12dc1fd024a06bc42f825a839f30c46358c130fa2255c45b81cf0b83170461386511bed1706327864d1849073e3d794c308b241e4b4181cf23f50cb63428938824f004c201801b01ce105c093862f269a2da45a087af06ce5a0cbdc84590da20cb2093c0130806006c0738f05192e100c6d187af0f9e2554456801300361bec20b84cf024e135c53584592cca5a0c49a44d796ee109e32483c58c9a3822093c7af0f9e25844638955115a255c45b80130806006c37d86852016586c02783c5123229ac83c83991272599412d809504b2049c1f084af260d0f1620b8b770c92135a073c7a7088a00743308417003a2c7421386d501ce30e45e586430c822ea2073c0e72576109c20b8013078a16866a5835d2a5a424c90f895d103a585c80585a10c862ea22d0cce51d6615bc90e43c5963a05640a88977078a0e843d387bd0eaa0aac25f82c32b691676af18980884f007420b8013236e3aea0b8c4e702e1007658e8c53003a109c6ea459b8d3a1ef43aa84bf057656d200ec0e718a61e9c58e8445074205640a889770abe5cf40dd801d0f4116562b7900a89af135c704450d8c161842180d63b0602070a220c4410a1a070a180c0e906021432298cf110c9a3b82178c69b05e1143e6ce80ee8a1b10ec10c84408a1736ec5358e0e85572c740388697055514265ea8bf289fb52249c3871489a31c8c51942ab85562802262c76f056a4802246c48d1ffd1286b75838e89271bbc273444b9c460b8468642e585ca379a208c4111c0510a6147828b0f3e1e641d283c10852112a245c9fd2c1d112e03b937b259a035c459419782aa36f411c819688535c24a068dd50976180a213c55f036706ec2ee85570c75046e1d08b1d087a06cc0f181dd023510467228dad19c21dec77142a38dca0a8a1e8cf15109638421ddc79f09890ebe55f83ae85470a2c61482a2870f0a441694377813e12ec6ea42cd8ee249f215ac2b5059a) (q (ReplayFast.packedGroup 6 0x1e7c05c837306fe2bc42af40b9803a0fac1458451079e1e743cf87a70026006c391807526de275419a84d1015a02bc177854f010e03bc6ce855e810f154c3ab871480eb314c00e801307d6006c39185e280771f8c3f28715043a25d2008c01d0516004c1f5801b0d221bc4391838709fa1bb44ea84510f4e0044030803b24aa0f243cf879907460e9483489871c720b7417793730e5a1d5c05c8f4900ea03741b091550c6a180c3e48dff010e08cc74b40878f96257440e8767010d0376228828b20d6284a05cc013003a0fac00d838708a20a2c008803b07920e8c03083a51c724dcc3ab879f0e46275437887a7183e0a248aa936f017100ee009801d07d6006c1c386f108a21e9c16a83bf1426285ca4393730fc6266a008c01d00260fac00d86f10e460e1c4ea84510f4e434426c83ef05aa580493a879f14261344008805d05de4dcc6f7875700764dbc05680ef0173590c2af408785ce4d24285403b87de1e7c00d976f2179007600e86e30075019e3d58ae080770074148803b080651ac9ab87d90fbe49543e080b90d661fbc23e952f20ea019c202814f15223c1a033c087003a0a4401d840324aa02e49ab946b0f821f641cf82a50dda1fbc23e952f20ea1f7c35986f1253e4ffc009806724960fcc0ba838f2486046433d8c5280cf4d643e480670c220fec15f90a30c5902e601d839f003a1e9c3e093330522100ca3580610de213a2043c01d00760a44201946b070e0184378839f27fe4954043814f2c0203844c34087873e0a44201946b070e1bc49ff971080ab01041f6403b803a0a44009801b0dda1a443788721070e1e9c01d8445074249542e4807f05aa0b0c16c8061140249d4b88849b1c724dbc9b985b90eae1fa408d403b803a004c00d86910de21c841c384fd0076580402a87bf0e2e1c5417f860301da5f7202ad6010f7e1d643ab82ff277e5f74301403b80aa105c00e82910026006c37883870f9202e4b0092750c2200ec0ac808680770e1c14886f124ea58043d3872108a64dbc16c82c305aa105c34886a300260f3c3cf879924ae082ca43803b01ba1c5c93c82ff0fda036407482512de103763d38453079e1e643cf925703921bec18e90a30fc21f9c06e80e725be409c8b7909525c245a2073c3430682466206ed185213e469481784c922d902e600e80130036015420b86f1070e5c4400e8013003602e4148805505b20b0c16a86910de21c841c384fd0dda1f2406e40e59ac6435206ec417002603943fc80dc81cb18442dc824d173a092c352848d06920c1487f916520aa075426440dd9a5e03ac8414055803a0a44009801b0de20e1cb00927500aa0f340308087930e38e417f875926e50156009801b003a0a4437883872c0249d437686910f4e1e7c3cc820b11ee015c3ec80550e79007604386e501ca0a1c06e801d073e021c3d387c101ce055c1fc855f1aae356a0abc4cb01cd049e6ad876b2649039e07280dd003a0e7c07387a7057606149b180870dea0bf400e87c10f92049c3da8e96824f007406e80e5024e055a0c2c7c115be49ec7ed415784e6314c0ab81718f5a1eac1bd86411dd9055e2618c54824f185c62940e5803a5f3c3ec80e7073e4ffc04380e518a6372c99240e58f4e00741cf80e728d65f3c9ff80dd010e004c3e087c90dea139c17e866301ca088430880530bf903963e086f50cc60bf427380e507f605d40c7877d056d03963e086f50cc60bf427392ed0fb20aa416280e51836185c14f80310d42568a072c2b70ee64a44aa883f30349038691592792dd2049c1fa40dd810e0074036c7c10c19007604380e70f92004c00d87490fee1c7c06e806d162a0384b71801d264a1bd42d8861105fa145c0b840e1810e004c00d80e100db037404380130036039c92a8a07079a4ffc461877700362acc38f87f70e9201b430687810f2a5ba47f340dd81ba021c009801b0e3e1fdc3a480e7051e2c5407096e3003a053c2d885b7082a220423c8dd881c30a1c306879501c23f9a036c60d0e7201b206ec0870026006c38f874901ce495406e8023006600dc34f84150e2a0be455987f70ab22204075901881bb495438f874901ba0f340ab814f082a038693c930a81bb1e643ce8582810f06fc072839f01ce1e9c04387c5056258540c286970f4203747ed85ff0eaa1b6a06ec18505621e9c1cf87c91c661a5c15887c50eaa56d437484bf0a22222c74b4087810e039407380dd088a36fa06ec0dd01ca1f0404381bf073e039c3e487a701c2008c00f8021004a375435083db0f420a542f0862b18f5038606e8087037e03941cf80e7002603849ff82730356093c4d2961b1341093e072839f01ce4ffc14387c10f4e375480184bf2b61038606e80e50f82021c0df839f01ce1f2400987a701c208841e6827318f618ac0d5c7c90d062f4c5e7950d2eea0a6c5ea40e185c20a5414397ce81bb03943e080e726c6101415c83af01ce03943e082b926c60e7c04380130f4e03740d5802f0062038435087a10bc21004972824f058a56620d5c0e50f8203749b181aa85730e7c0a782b907990a963e0847b055a0fda06ec0e526c60cb2043c0e501ce021c06e925483672c740d98dd481bb1f0423a82bb22ad021e0df80e5073e039c3e487a7010e0a94143828f05c20f1c51780dd1522375206ec7c901ca06fc143828f05c2) (ReplayFast.packedGroup 6 0x65c39487a508ba049a0cbc12703f2065c09387a50e4206d41694197824e065c0fcd013003506fe9ba8cd6837334fc3268d4e836b4dbc22480230a7e53820cbc2d30dda065a0d9c9191efa4b7a0cbc7f9073a2a020c8c44926dd061624796f11f4606e40da80af00fe4a8c4c04181816a4a020bfc23511f905d602b854109d105961858cd882b30cf4241836c82ab176c0aa415786824b7a0aac7bf2c12575a093c6ed0de2314c3fc8a751d75039e6738ce3199633cc67540238e420b4c348960124ea039c3ac802305fe261a074c3112175039eba5937305fe03b4aa940e199d6332c22d8ce2816f02dc873868081bf4884ad786068173163c3f840ad8d2e2c0a03fc7590eae03ba03dc6492ef901d62298155046e104c27f84a7279e07e2038c7af0732207a01bc9d10b6a00da020c1cf003500deb898247146d00b6bba850917a21a0c1ff8bd2803b11c40e040138ff603a407584712221004600e80130022100ca874011803a1b9c016801307422c7400e87a700222a1401b81bf00820a2c178807100fd01063d3801d00260e840168011150a2c7401b81bf1baa1114020807f0b4e0aac3a28071081209c417b93e111161fe49b78fc7086e4d9c800404180262c741678dd4806f00b4008948d005a00443d380130742175caeb96e1249500b600e87bd00260e842228b1d0f4e105c4db87692d360dc492a96e3006e1a642cd88e506010046009801d07422c74016844500221b8c02086e90dca0882020c7bd11161fe49818c49280100b6008802d18ba4f5400e402d80223b4c00983a1088a00b42208777003a1e9c3de88c3249a1e8434b830105da5154145868f2f122c7435a801111161fe473e8ad522aa070c07780f10dd21584308880b049647e48bd9123228e47fc8e1857f040a024cab582c3233900b62fc8013803a1b9c00e802d0f4e010403a807b0bae220c51c801d073e1e9c2d19343002501ee00e8041073e1e9c01684030b46004403d8ab11ba901ee020801d056201d40168401002226c4009c01d073e1e9c0098403056258542d1817f08021b8c1f58011128a0f6c3ec87c3056205d4b0a8181054a21d437486e501de490c08c867b049901d6009801d005a01041cf8403056258540c0840107d600443d3949f117e51ac3ef8287051e251412080d313b227fc52a8b21049226ea020c013005a01040ac93e10ff2523410c9384805b00743738159003a01d4016807b26c612243aa861680f700b400e80750f8a0e7c03d82b12c2a1e9c7ed96e72eed00b603a802d26c606fa016c01d00ea1f141cf807b05620044b3a802d1856204a03ac013003a00440e7960f0ff2222c3de807480f7105c05640758ef241c439f40658bae575a00ec21d002202e403283a128aa4954143801d0916007403280b9002206ccb074065803a114c05c801300ea0fac145945518521e7c3cc83a301be1bdc3fa807b00ca0b6c133832906e61fbc23f94eb04325f6206fc01d017201d4a2a83a507d600440098abd0f321e7c0734075832e007422987a700ea1bbcb26407582b2065c00e845301721e9c9b78075073e4d5c9b197cf0e56049c15d818480eb1e9c00e845326de1fe40cb80b90022004c0b2819105220a3c395807501c24c949f08fe10ea61db406f900081c35b9413981570b66583c070971282af139c308824b236a0f441198157123a4bbc326841080eb114c1e5937b0f320e9403a90f48323004c00880b9003a114c0c883c8849b139c17e85b91f3a13120d5c6f31579065e00e80b9032e06aa125c2b5130908ce2258f52845b164c3f5422189ce0bf474b85b90989087605c932c84174d7c25a93be803b02e4996801c837f004440941aba65a0102070c7f903ba0cc4070419180ea583a0acc011157901d68dc879f0f3201d20abc6ab27de1a147aa4151963219fa032c2b312da01920a7cc2f2ec9046e4b5822d2801039e03a960e81c31cf410a87ee8173105c20c80ad8022033203ac7f91c3e18da020c0112c1d008e01280230eb21d5c17f85590e3500ee97c87ee803b2dcc008c01d0076004c1f5801b0e46004483e86970f7a1d5420e86e900820afcada8b03247a0ddc8394041803a0a2c00983eb00361c8c00886e313aa1b9437482fd08a200ec1e490d10eaa41f434b87bd066a0ed47e180591bde12ec36d82c50a39004600e83eb08a200ec03a82a3008200741f5801300361c8c22880750f920a2c01d83c913aa43440ac80110a061be2020c01d07d61e9c009801b0e46114403a936f0f9200ec1458dbd069e0f243ce89d51ea2021c008830907661be428d80ad06420afc16b903d232645d48f2941f00820f8c99040ad803a0fac3d3801300361c8c228807526de1f2401d828b1b7a0d3c00886f907921e744ea8f51010e1e7c92a833509a202b490c82ef0b7e03bc16d8d9d0a8614f41dd95b7078500ee03a801d00260fac00d872313aa0a2c3d3803b01720efc0ac8151145e25dc03895d705e655a415e84d0817300ec20b80b900e9037691e8602817300741458451079e0fac3d3801300361c8c9b7879f0f7e2bfa01dc01d07d601d405c83bf03220b5400e801307d6006c39189d502b205444bb845105161e9c19a84d1016602b40f182f305de099c038803b2a86021c51f8714817300741f587a70026006c391845100ea4dbc4ea828b079e))) (q (ReplayFast.packedGroup 6 0x7d40fc88b284bb1bd4138815504ba25e4bc087c90d460bf47ce827d04ca368c3d787cb12ae247c2e88a512a2909963938389100a0994238846f100a3a3c79887950e9509c637a86a30f92055412e8afb2f020bf47ce86e51b461ebc3e58957123e44f42ea83472a2a09c213ec3890631097612e815484e3343c8838cdc84cb3de4167903e84bb201412e4155802205520e9c501006505fe3fd829719290556019827320863162019c03302a905a63fc816882e711ec156955106a60b6a0b4cc1b0f8201fc3f540378f821d5415886e9015900ce6298037006605a4322864f14a63aca0b4cc4d14a62c5a01bc64d0c8619440198c5314a63182019cc53006e00cc020803302d2004400d8c131862316457087af0726415c80586752c0a09dc13e86850bda255c4a78a8b189a2a1c45b84af024619140e985c320f2004417d84d5151a34f475987f92fca32040de8cd302e645548084169802200cc326865118d6304c6058c3115c2272c4e289c929fa30e41c9904304ee09f480596050d0a317c266856f12ae25744aa97b9129e2074456836506d6173c3b281690e6a4ada0a8ca83194100de019801b15823aea019cc5300464ca40198151276e5dac01b415580464ca20a8c033080e5dac011842f200e0a243e8828712ad00de01b8c5880cf1d549924037afca194c32696228067019c01988071d7600dc53a406784fe05540a893b70022008c0bf8c5900ce1f243e6895712ba24c440e8ebb0c5209c45708c690a3609942729329208609f480585e7297505fe0a88723089a3aec0bf923a84ff00cca948151276e004413f8b7120ae2d720aac023265200cc00881510fa2255c4aa88ad126222dc1848c6b18b22b84609904304ee09f43d58685201643e41c983e11e4a171425781231d760cec31b86350b8206a42a4878908c246bc21684e52a9d054600880330046054435e90b305124f84237847112f22c641b4867b19661414b5695b102aa060a0a8c151004600443e8895721660a1e0af90ef16ae2c8c2ea8c5882a3106c008803300461f240a8828905161be20a8c1510066008c3e8895d103a0a1c75d428ba7c23e64237847112f22c62143c72d050e165c3b28c6a850f2744403971304ce125c123849100fe4f7c395957282a305441434289967e2f3cbf2929482a3201c3f8846f08e212444bc8150850f008c3e480330df109c6308948d281a5b84a44850c80673aec019872724ca05fe3c6896a80672744403803302fe19f2019c33b1902201c3f587f1032e1e5c2378471038218d4019803505fe3f9c9a340e18d460382134ca7b07cd099e4038e20849f082444f424182063dc211bc9d1130108ce3ef870a84570d1c805420b8bde57820dac723207e499c4de878d166d065e19895bc830b1d5450c41279306154428740e7960a192455240e189a60bf2043c45723e501de19f8d6680db165c6ae40238dc6008a016ce3926b5008e3788023005a1bb43e4812700ee1f442af895d103a249c4ab893100d901de74b8f9d296a157a036c73b0369008e11b8023005a0b4c09381970f821e94b00927500da3f7c2af845505a629ec390899b13020614057931b04223eac128406d85a649d4b0080230f92049c11b87210d2213f4016806d00ee039c74b407785a6082c17782dd24ea115407086910e4200443e88d6512ae22dcb7a8a67287a04f40d4931b00ee123c274822b010e3342073c17d0c1501b6205830905a629ec39081c90466260474b80af00ae38c2011c197046e00b439082d30d2213f43e4812700da03842dc84c7004608cc74b87d112ba237c120840b05aa0b647828d97060a133c1b390f301cd09063e48e970b7247948ed8f05262a365c27b868c81c3049c918855e805b08dc070824104e218ac3fc936b024e1f2412782672bba00b2133ca530ff208e4340859704ce1cb4aa8847b152238f2133c3e5125e54b2127c197046e1fe49b5812704e20904aee87d112ae24c487e824f08ae087ca9d82690c9a390c1338e4084e31bac07042679bce33043678e3e849b1fe43f594170cfd038611b87f926d6049c12081970f921bb44d582672bba29d430887d112ba20744ab89311d9e352c1f2952d049a1cbc4e380e084cf08e4127c48921fa5c4c23d9416849b19043268cd726920f94aa686cf1bf5092e07c91f4848308dc3d2872126de112422a86ed0de21fe453a8022846f049c3e093d118a508ce94d869114f61e942eb80650752138c27e93ca84432d4c595421d846e129a10cc46d2ab507e696281b283eb08fc22781f4836b3c142e88d97262a159434441b3847e4f9c8234197a7f6049a09dcba90c262eaa093c127032e368a093c13b024e059400d4127836a04ec0cb81b30f92049c22a84690d220b4c53d872900221e9437886e32c0249d48348981076202bc98d806506660cd4a50949d1d2e0b5499741b3827605963949540827700440cb81b3024e1b8c00d813b0f5e1f344ab895d114a24c440e913d2bfa3c142e8931508424a9c0b2830b00f5059621092a70aca05920d9c1b50f5e07e40cb86ed0f9a2584463895d103a255c45b88a505a629ec37d812700221a8c37886e32c0249d410c913d20ae57f40258f05043a133c98a81b3243508764ae881d084e0b9210cc44903764c6c4c041f98e42049c3d2844f0ff61f820dac55f032f) (q (ReplayFast.packedGroup 6 0x4662f9919481c3463c0259197022640a40869097054e462cac580df8d460bf2025d1930096462c08c9187067e044c8148069021a425c01e8091022e4534078852d03f6208c8ca85890406246a057c4372305012e08c9187067e044c8148069021a425c01e8091022e4534078804b231a161c8c9852703f6208c48d80878406465203dd00f21b9012ebd4853301b612cc93081132052045c8a691930be204648c3833f00d2043484b809101e2035c8ca86690b12080c95a95890392073431480df226d009e02584cf0abe009c6298011227a021c6d180af1e0a0d9c070812302f211240dd807b157a1e8c0bf93b108ae1fd411987e082ff01ec55e8011004e0c240fc82fa80f7004489e80871b46009cbf2807a8247009c02584cf015e3c141b38011227a021c6d18459137e2314b258273192e1bc43778023036d0386013804b099e02bc7828367010e368c1848c53081217444108178815f06ac008913d004e5f943768c96810f004489e804b099e009c0438abd0de63c141b380af192e0acc2ea872d11825a7c24240af802244f413e80878096133c2af802718a61f24bf280af192e255c4b08023114a231c13983bd25fe04f44dc817880974fec008913d0096020c6d1807b8572325a025c2a504fa325c629844f0096523c55e407186260e34449404b957a157c629844f009601c40dd846b057901c6013827b00e222a449194970dce4c52038c1791532009a025c02704f60c2462984090ba241dc0bc4027804e01ecac08abd200e020c151402798a6157c038923102f2009c03d8071015e255c04385d1126222dc452855f157a00443e0913d25fe09cc0118c9700965234a0681a90a925cb44a884648097009c03d8071015e255c04388a5002244f497f8273116a247c2e88abd0046325ca8a8277099e22dc1ca82e3235e0f4c0bf931500961ba4070404b80e2009c55e801100f602bc4ab88a5227a4bfc1398023010e174445a88b7235e325c13b8c53123e54542f68687009625540e48a871d621eb4b8e8123095e4e6a0bfc91f04e6008c64b95150bda012cadd8123095e05fc5438eb10b86203427b887b12be3e5a0bfc91f2a2a03842b486f51e0902be2af8abd0f9a1f443d587ad262a02bc0bf91cf073502bea5a956d1f39021e391855f18a6115445288b7002244f497f88b504e604f40c28087066607dc16e95d0810f02bc04340718abe18a42678027157a01ec62981c90036368c37d87af0f9a255c4aa88b7115a0c040bc845900e2486c83c966504b63a92180c1bb13250be617c86710cda21ca17cd1270cde4d2a151c28d192d009e03d855f05f2009a0bcc2a3078a37f2013c6e7060210340088c5308aa1fd40bc85d11e0a368c89e931513360e4c3d9872f0d16325c37b82fd2bca0c1432380271d610c1675a87431d850c0662984550f461fd409f42fb8dde325a17cc07b1e36314a17bcc991ae50bce820894d21610bc600d8e731bca1164713425d8f4a0972176c0fb25690b9e8f68731223108769b282392ab9050e0a18a5c81cb087407242e582420b863188a42858707d475d4145828a329215fc7fb047e59c215ec43f087a1c3455c42b9856219d2146c28d00450ace2ea898c856309cc01142ad9116306c3ae80ee85570424afa42a98106006a152c01122790a8e3238396853f0984008829885374cec4b5429784f6004468d429584e619d2148c57124820e2a147c0d901ae11fa145c0f722ed0a262bb856312cd0a1e21a94ae850b232481c4283909a234c2fd85851ebe2c2a0a1d109028509fe2c4858723b909f63778abc84e346342c2919484df0a0c590425d8e4248ba11bc68b268103564948700806f00dc3aa80d4828b33c40a28c04843b001c6b1831121c906161d48184804f166445e802683f344f413d807a836f09bc7a6880f1d5d06d61d38475287d0616142910482ff4cfc1eb417d88da42920a0c7c702fa489430340e3813a4232041c0110105021e8dc82368107020c04380e302aa1fec1be81b520261f245b4834f0f5e1f344ab81412dae05543fd837d036a404c3e4834f08d65f7a0a0c1850281038e043815501065f94809844f0f9233d47ca8a5b02fe0502043c155202644f2041c1550ff6021c1be81b50fa2255c45288b701c606dc0418baf0c8e2ea20dac44f083608720c2c8a525fe09cc0da408386fa113c11f93b70106449422b818516ed06de12e87d112ae229445b80e3010e19340db815504e211ac0fc855e84e31f444ab891f114a22dc32681b702aa3c1413892ff04e619240da8f032a2a15a407086e91dad09c63248e08836f0df40aa844f047e4edc041912508ae2de40c2c8b51dba5cb2043c7d112ae038c0aa808720261754bbf408784ba038c3e889570c9a17544aa815519de32ac043864919cd021e1c987af0c9a17540438cb908d65a9c19d81b7030a339467594832f75021e11f88b7114a113c45a813d03e65c4c0d48597010e10aa071c0e3227a4edc132cb4d0c9a2d3a071d13d04ba1f440aa898304ca34f46a48d130f5e038c68f833b1d91038e4ae881d12ae247c4d78d450d0a038a132c155130608fc12e87d10ff6193464f8d591a2a0994690912505aa589a132c7af12ba20744ab88b7123e0e64b8989af0b2e35543b297b9292e1cb418597e70fe107e64f6973680f701ec2e68ce683eb) (ReplayFast.packedGroup 6 0xcf4113886502de19ec534424b84060fc42f882418cb6244c43682248387012c8c8919502124534335810701e2442c4748869104e070a119c125221507e6827913683ef000c3ce87990f3e03647da8309061a4c4c8c141c3a052061498f418b8022058a091d029007a02440c280f1128d034e0258573232101ee0e191368007012c8c8919500060196333919280074654032918d0006425c03d914d021e0024044918e8013043c814803d0012012c8c8857b030a53dc08a9187021e40a402591910af6061406d857103b2462c8c184b50ab61bec06981ab1111034e186833900de0ba4a51825522ce3d3c0d5828b0412083489b8131221501ee004809100de012c8c8857b030a03c406d820300f6005441e883b11d601cc97485a52052159c2b88111231e462c8c380570a86048a03dc009009646442bd8185031640a40889187067a0ce48c4918300f623bc47688d711c620c4069918f0962159cbab86d70a9617ec89b8629221610dc0e340d38096464407880d90e2607644b8916704c250ec18e8309086e034c05441d98ae24a7425a918a80f70614025919101e23ed42d285ab0ace1d8403d918e8317012c8c8857b030a03c403988ef0ae61692039c03d030a209c0fd4009809646442bd818501e2465c0049187022240a4039918f0ace169407088ee80e7465c0049187022240a408a914d00de0614025919100e6062c0fb8964831700248c38115229a080c0889029009646442bd818501e2036c39b829123160384488865f0c52554a070c185035501ce814803d229a02440259191030a005441181fa80130244037804b2322061419f8763183a0904477914d104e043c7fc9028800701948c691950006463c0839029009646448ca818500e600248c540738af6010c68b4009a31e12c4084914d0406042c8c3806f009646442bd818501e200248c1917711ae13e402ac5f32325002602e918f021245340859187020e012c8c8800900aa0c7c358829e80ab40a402a91668013080c037804b232215ec0c280f1104620a4416829d10d623cc2d583650451000e084914d0406042c8c3806f009646442bd818501e2000c411882d104e234c479917700e630748c184a9253a465a001c109229a080c085918700de012c8c8857b030a03c47da80030b5630743b0919700f6460c8bb800911ae01ca03dd29d21c21b0caa14009821245340839029030a00240fd4073830a012c8c8810b230e30748cb857b01e254c42d587610212453410181072052036c06b8fb509f224ec2f885fb0d6a442c8709183208a242432f8629098215643d080350f82062a001c109229a041c814804b2322061407880030216461c06d8fb5067a0cfc19c9189232e460c389855b0fd2550a032d19503b201cc8c784bb00ca425c085807a80cb46540ec8073231e12ec0329029022201ee8c3833f067203848cb406580e6463c0329187022a01ea032c18500ca07de47781ab904e3fe203dc073231e032c02591910af601ec4118253247a18a432f40d3839a44da03dd14d007a06140fd4073809646442bd8185035623bc476882711c620c40399187021604540889097229a40a401e81fa80e7061402591911f6a0cf419f83392312465c8c181f7212e159c4b8916704c201cc8c580631ff240a408780d300f64532039d039277218a431881c900e644da069c0db01a612cc29b80390a264984366962e83ef041c8149197009646441538c01231506ae0c2804b232203c42d285670ac6425c8c5810b230e0cfc0d541d9809646448ca8185001a425c083810b021240a48c381d9183a01948cb918f054e0a248c541d9a05245340259191030a03c4001c06911de23ac4138015000601f2032d23d030a012c8c88fb5183a465c362953100ca5e52006c04b232246542bd818501e20244006910b00d6083448d884311d6244c2d28567231e48f4314865b036f17d48c9400d809646448ca857b030a03c406d80d901a600348a6810f2d8240a48c3803d00fa53dc416857111e6462c60e81ab854e465a044d029007a012c8c8857b030a229a006c091009646448ca857b030a03640d585f1036e232400a8069000200348148111230e02248c78567049615341848311061a1bec8b3943b230502260349029011249420dbc18500964644078882311d616942b885672316463c92885372f4e40a20d5d1950406024402591910af6061407881b71236562447586290b4a159c0d541b7843e061402580692052022433d8a7e830b012c8c880db1f6a146c8c9852f0a52148c814918b231a0444083810f09660a9c8c39097229a14448cb87630ce617c419f9195030a080c92c81b70bfe01ac8854185809646448c98529231614bc81480570a464634259851b01b614449f486c9054e0614a1741b7809646442bd809101e22054ac485670c5206ae91e918e830b035c06c80d3075a34249694123896a4a742ad84eb23061bec35894a322cd038694e918280970434089909720524ed40259197022640a40708123232505e614f9182824714b4293918b054e4632070c117229a021c8c9882311a60384091918d02f214fc8c5817f9fde46520bcc10d212e044c814804b232e20a44358117229a1dcc2dc866503b251d2091c04b232e12ec84340e1a31e048c8c68539231e048c070918c8247464c41188d32eae))))) (q (q (q (ReplayFast.packedGroup 6 0x45340f1913703fa024c02c81c9004e0004966803d064a53ec8b39183232a013c12c8fef11aa20340018232807b19948c38101044a21a446b817e8033001484b81e9229a078c89b81fd00b207240138001003200f4023902905ae032c8c9918722160404092930d2329011e8c6866501f60894434886b104e011c8b394030093149c8c940479b9a3e9c18f9187230609c48224019800a425c0f4867b004d001601381c90cca00148148019229a01248c8804701e63fe40708828809300648a68005205201248c5806123260724000803d231a149c7fc882910d65d4c8ca403d8a6616342de92390dba3e4200cc005205200f4024918b00c20724013823903ba07ac117823f226e0064885812925624fd42f8948d01ba4644032804b0356159c8c7809f247a453c0b08b1f25f5012e025919081bb08e407980690cca48d48ca9193231e029c1278631231a0cdc4cc858d189100661028019232a464c937884f10b65ecc3148631246a463a00cc125040a40a407980690122464406e884d003205b42bc85770be246348c7853524a103768c890291046011c7fc4019840a213442c891b257e06b419b846107a6109423f9188800b01248c58027000200148a68239201900160029191004e01248c580dd232607243328019231a148c2bc81c30006442a0e1c1ff11d217dc0b78864803314dc00c40058092462c2a0800500324632002c0492316032c88581c9004e199406e854124be4534474886910a221940ff806b0002404c8c980910bee05b41978005226e4f0c0f283091afa139c25a89e7231e16f42bf80ed0b1e246c1c781b7a32e0cfc8c340dd81f203d48c8914d047220fa024c027009203e407980f5232240a48a680530472407a024d1930392012488581c3036e44dc01386650a5a4f745f78ff92322463c414858b10d6118c8a692b127ea1f1cbee948d01b9070e024910b039207748a6800320521b648ca41b7800640a2070c86b010e0892024c109009207240db88d9106a05fc9dc80a5231a46442b5918f247a18a40709137040a0802070d2530b1a072401380011f6a07740f29195229a198436c80e10b7906de0e480270cca496c435832f11d244dc0ee914c83573fe4079930e833f0044628418f866e03ba0c2c081205105be469884d09f2005c0b6414d80024da2001c12900a6063c0014137800215c4091d369212d04461e08c50821f19a4a6381fa821700447bb41098bea4652083d103212d03c66008563095a560c41240e18a7640a2069c4ed0c49032e0c7883e814f149c05340a98a4e17dc053c3dd1ff102261ac918280f7526424c407380de000480682d12316459c255804d0bd624f446a88cd2552203426f827702990196814803d00c217c42cb84b7097212d4259889d231e4634233880924d5012e81480478a5e464a006c57112290026008815e800700440b040018002425c083902900d2042c8c39195001a4534101804b232219ac004857b0006061407880d700ca460c0238309263e05644118829105a462443588f3050e08a44b2913706ca4a12032c069040615ec8bb8827263d011e0009097020e40a4034810b230e4654006914d0406012c8c8866b0af6000c3ce87990f3e03c406c8fb504da0bfc9898433226e4624049890680034654006914d00964644335857b030a03c404880d30b4a23b447588f1106221ac0328227014a0004023803d002a459c81482c9230e0d8c054406580ca4374006914d0012035c0e481cd00f501960259191232a00348a6866b0af60614078804503aa09848c5806511460292032c0090096464406d856700e500368ca800301b6035c06c8cd1022a425c8c3800d21ba019442e808906120c340fb9183226e082413682ff03a204849c5408980ca20cc06b80d901b6334484b810f205200240259191281224dc8c58073aaa6463a032c0d701b2036c6689097021e0384814400d8012465435691370412000c006826301ae036406d8cd1212e02440879029007a04548c3804b232246542bd81851ff20abc412833d067e0ce44189189232e460c1ab843305fe1c4c1848937231d003606b80d901b6334484b8091021e40a401e8115230e012c8c891950af6061407891671ff20abc1888825067e0ce44189197230624dc05381d9231d0026001879f0c5218dc00481c9009646448ca857b0006035c09b8f470382462421c820f2306003484b8107021604248149187229a4114335848310d621c2006c003001207247a39189026e035c0e0843923064654107804b232215ec078800d230e0454088914d205201a4039819e801b000c00481c9026e035c0e08439230602547a3918920da4654107804b232203c40069029021e453433581c3040d00360259191232a15ec0c2803d2e1900260259191232a0194120914d021e05bc84b91950246032c0068089231a00248c74123809646440c291950af605bc84b8241229a043c8148115230e06ac001865b0be206dc88583f123120cf409141ab83562442120c04b232246542bd800301e219ac101825b2312092c8858241036f06dc8ca42618ae2228c9dc425ba32a012c8c881c3044e120c8c3811120525d4c8c941c3a32a080c02591910cd615ec43282530cbd05be0259191232a15ec00180f1020e042c0849029230e4534034866b0386092c8c4849d0906) (ReplayFast.packedGroup 6 0x1694411884d2eba442c41489051ed61d8404f80690002554c314808701de0cdc94291370262048c273960102723d3c8c680230be6189a091d02923264644297800521ba00fc03e882304a6199c2bd8535231a17cc32c4087800a4374109821703f24532031c00521ba40a401f80010b16018c2dd851b00fa208c469853f0002464c8c58fef0e224632031c6652326001486e9029007e4d84411882911a62414031918b0a5a17ac7f78623231a17c4252406380960004826404f800a437401f858b0b1a463c8c685270be61b4a025d029008e459c00087610efa1dcc8c3919701fa0cfcbf1882b11424b3c027836e808f1ac429f84e6802f459c1889187001a005c29f877d0b71005e8b38311230e028446d800d000a000429f877d069a0c241bc838f00225bf44bd8b2526e60914b138302801b021c8c380472052003400b80630d62012c4a68309061a05e2043c2cb002d011e1688017802e459c00290dd008e047c885800d2322011400082d7201a461c0c983112326453433980872785005e00b901b2051005e0919029000a4374023811f2216048489b8217002e00348c880f9008a028400088db10724d84411882511a620c4a5f918f024a16448c6812ba32a01544d94047801a464400290dd008a464c0238111025a04ac8144139952a521427392510b3e018c2f880230c4d04de29b9484825b003409680468223148c088918c808f464c006919101f2001486e8045231e159c0528833106e21244798149026e40a402385230c36463492482d7054e461c3b19196808f003400290dd008a46448c9918f0ace04dc814805701f2029441b88f30aee16943079427231a12cc02341378a5e06aa006d19123160034097c529232500368c8918b000a43748c993b91066212407c85eb273e005c006412d8a860462095c5730355049628d80010222119c3be8378824740a48b38e63230d0476a43805d096a1bc42774119896a5242088c51b096a5224000811123220de436e84e68223165c28d94910095043e048800521ba000408f820d25aa5b6419b884f21b220c4807914c8213001486e9717109e20c42b6900e820f00148cd90dc81bb0d4c1af918701ba4622070c4b502e90376080934e8197001486e81210b0a17cc5218629246a462c044cfef2d224e7a032c001013a465400290dd1d9a163c8a68fb90202080c89b81cb0c620894bcf8fe880bf017c426806f230e001486e800112360cfc19c9197230602748ca8fa926da442c08f8b0a80bf3ed404a8091012e024c8c19097231e44dc02e92eb03ce4dba02cc00521ba000409c8159009f425c1849404808f14dc274403d8ace13a402e9096805712cc29a8511232a15d40759251231e28748c8902901fe001486e803f0cca00047da91930cf614bc03e8e85105a17d4479910b0d921b042d2802b0ace08e4083401983924d92004cc01264e0a22002c005007a462c004910b008e464482c902901960062023c0470012442c01e918b2326001482c90290a5a017a023c065231a1634004910b007a462c8c98005004e19944148905008e038428885f120b240a42968627000a00248858065231a14442ff81291f6a49640888032808f019429c918c801300f48c5919300b204ac89b8047001240a40218185104621349379194801301640028009011601948c68001000a00d40278122808f04bc096803500ca463401e918b23263ed428d8529008d016601e918b2326001402c852d021101660028059226e022406e8109823a40a206ed14d007a462c00280270cca0004084810a811302248ca405380a60664008815a8113016489b9193000a49bc92d882900be40a40cc800880bf001406e405980d600f48c59193000a46542fa820d021e502c08c8199205201648c8857b00310166002940b0d5a04640cc9029004e10943148065231a19940008fb50b1a436419b805902c61114af48677212e02447fc80f310465414ac4918f0b1212ec4b9919680b30cdc013866500b2017c84b916701223fe407988232b1222142c494ab0112465a087d195232617d40b3803d231600148a6811d20520694021810f02ba017c019411d80a6062a08cc15f02ba017c92a410b808607ea084c82910d6118c0914065800200149b4909709e60424885827100c904268c9803d2316147c002905920523fe441188d302fd01960029193007a462c28f80270cca17dc9e488d924b624141978627226e00cc095819e807b464c0028065231a00f48c89143212e042c8c7810920520464053410b807a464425a853f1af900f6032918d01c2464c2918061000a009c3328109205200f484b8ff909de20a448286b100660464313410981c20014004808b1af903860028011210103767fc814d212d019603280050215032e2bd919480cb00140008123096614d4027c129221604ac89b8205025e04b408e9193004e19947da810902da214492d88691052118c8a6925f20523fe42978047a322163492c403d800200149b44019800a009c332813718024c9c4b34005804e001484b801903d25c4a00cc0192316001484b81e9229a078c89b81fd03de009c0e4866500023ed401e9029008603ec1128869104e01f428d9171275253b201ec005212e016401380011f6a00f42c6853b259a40542de403da31a00648c584ab232601bc002909703d2)) (q (ReplayFast.packedGroup 6 0x463202bc01700f2017a027c0bf002e013c814805700bf40a48c5821f000a43748c981a70bd614b45cf4057800a437400b918b009a465428d807d105224148c986692965013e005918f002e462c2569195000a4374027851b0a7646349659192809f013c8858057230e0cdc00b918b0016001486e805f024244dc04d821700b225240e3918d281a3a1428f919280bf013c8858057230e0b248b380c9017e005c8c591950406002c8c7800521ba000402f918320da0d1412c9189232e2ec49b6877510d6026c04c8665210a089202fc04f2216015c8c38337002e462c8ca800521ba027402f91970696462410d8949231a0194044919280cb001486e81c903aa22c484b405f8016463c8ca8581000a43740678775042e199489b81cb05c1015e000833d06720cfc8c49183232e02749b6404f8192002c8c78017231612b400290dd009a46541018097023e5c5c9d6804f2052042484b805f00ae461a02fc0510592459c12c80d280af4654005918f067a0ce419f91892306465c03286692325013e92d8829020d00e63be8773036d005e01c910b000a43748ca804f2e2e214443480f500ae02fc4748665002e146c005918f0002042484b8dcd0b7216ec1c0858f036d015e8ca80392216013c00290dd023e002c8c785810406025c96a8ae501f6048a027c5f10bf6017a01cc0f5007240a402b91370136085c027919280b3026c000833701de163c8cb834b068a02bc8c4404f81f601a4005918f232a16041018097000219a4027818f05d9015e814800521ba002c8c792a5232900e607a800b231e46542c0800521ba464c33480a300720b9489b403980ae005c28d809b026201648c684b32c0200e202cd195232619a407a800b231e16041018097000201bc16882d722ce461c0808059256a462419f936d232d028e2f885f300bf5ea48c64017a32603d48ca8203000a4374334810b2052005c0708224802f219c41880171f6a001486e9195040603d4334810b205215046e6830900ae4f1c432883f0016463c2c082d72752461c92385b9020205642c6918900be463200bc21f000a43748ca820301ea19a40859029107e068484b810f03e2026c10b82d1000a43749fc80f522ce005c05180cf230d043e2a084e705a21bbc0118c4a821700fc99a40f5800a43740e481d52286425a079c00521ba464c2f5821f0016463c88581a1023e557484b856b1fd90386080808681bb01a429680fb258e042a069d4fb2305032e00290dd03aa0032060c0df09b902de9b2901526a9018e58585fb10ae23749e4400b81c2425c0318051016e002c09b918a801703040e480b7097616440059137232a082400290dd0242464c9cf89a710890306070909700c6014400092c0816f038484b806300a2000496091952326463400290dd001644dc09080e1212e0724044811d2315018e8ca800b226e038484b91930a9200047da902900c603d407e80fb2322461c8a6858b016e4f3c8c68527002a07240f680cb0efe226a00ac5f3000a43748a18033231617ac0698fee801f0724881400ba32a03cc8c880e1212e464c2a4800521ba199c07a810f0232077c8a682030182040c112886910a2240cbae910b042e04c4005918b0222049404f800101de03742ad400b8206199c101822510d2240c4248865013e152400290dd000214a49cf800b001e04940c780148233038484b854901e646449b280f4821f038484b854901e6464400c80f5a05203fc03140f381c2425c2a480011f6a162c8ca80f303924d9496090e72052018c01280fd01f6156c8c3914d0e46126419386772a0103ce079863301c2425c8ca919301ea367410893652286453481486d9231503d6002800101c2425c8ca858b2326152486e8f9f01ea4d9496090e7228657d48148063004200948c5803301fa07042ad85eb18da461c22387232b9213c419040f581e6038484b91950b16464c04f854903be46e48a682030182156c06e902901f6018a06ec6fb066e01449aa803906120bbc12a92a323060ba4ad380dc818319a400290dd095212d425d918b231a17ac28f85f3018103ce0709097232a162c8c9800521ba5d34aa9923d0ab2077c8c5918d095245342f5851f0e810386070914d01ea4652070c54901c203cc8ca40e180023ed4070812d01c204648c585912326001486e9191001a15c40e481d1226e04e4885919501f215ec2fa810e823314dc08c40e182b6462c070814882b746348c9815b011a442c00290dd029a4652046d193000a43740008193011a015c78c918a82b715140a4414daeba49747f74149800a43740ed800c8273493ca39890c81eb1524079800521ba464c0008fb501ea080c0ea8669001a089407088692316235c7f7918d025b14ec09640f3a05203cc031412d89761644930948924a2494c91e85bd0b764bcc34b95910a2a51c4a4687a108723f3c30240b7825a45340008fb50a7212ec2c89251076a16ec401959128e213d420f80b6825b03ec0808123a052021e16b918680c7464c8c7809f000a4374814803f0002018c8c8852f0cce01f4411882911a6213447089052eba442c0928123231617ac7f78623231a17c4929923d2f2a1bec31486b50d8a021c8cb80ef066e5e32092c667231e001486e8591231a17cc4e64123a326018c8c88667205214bc2bd800521ba00fc03e882d11e6) (q (ReplayFast.packedGroup 6 0x7b48c880171f6a011407f81052052461c43c807b1fe50116007914d002e001486e800b231e00648c6975711ba20b4b69902903260054016c1c9001a425c0ef91370242464404b80732325005600c8017231a003c8a6800b231e001486e8015232200b4486902908ce00fc07f86d2805b00548c88019001e453400b918d0016463c332802d26ca425c07c85671ef6146c046402d802a4644005918f231a15fc81484670059005600c8017231a003c8a6800b231e001486e80450cca464c8ca80150092064c81480a70a4e425cbab914311b2462c48294b28093003c8a682130016463c00290dd000209240c481832dc25034099913728d218c41104015801e45340008017042600549fd8248802b003c8a691952326006400b918d0016463c00081932052029c29390972bea0052022c019001e453400b800b231e463400290dd000224348149193014e149c84b9757228623648c589050bd61894afa8032805b003c8a6800b231e001486e803f01fe002403e918b105a23cc2d2856710fa425a00cc0552319005e8c6910b221e006400b800521ba442c08f800b231e4634258857f00de003c8a6809700925d5c016884f11c620c4810854d0c521bec8ca8631226e01440e481df212e011405280f7015620348c3830904aa0b7cb30918280a3003c8a68211041a001486e811f0016463c2bf8097038a464c0a685232316464416b914300b2461c8769096805b4634885800521ba047c0164049800a437408f88d924b600b658591948033442c8c6800b231e001486e9029007e0064024802d2ead012681480398092463200cd10b221e463200bc00521ba442c08f800b231e46342bf8017231615ac84b801922e2018c8ca402d91b2237492d882d017a5b6200cc00521ba047c005918f0afe003c8a6805126ca20bc0e491372326081428f85f7273e05bc4224017a216005c8c8918d0032425c0169029232a083401c80f7010d00e60169029232617dc2a0800521ba047c005918f0afe01bc04b80012db24b5442882d70072461c2de94ad0b1e465a016c00b231e02a48c94019a216005c8c8800b231e46342bf800f229a001486e8fb52286077c89b82050032461c0169029007e03f48c985270bee01f40b78822805b450c0f68541043a4ea42dc4019a28607b402e93bb09321dfc33b85b92d4215040d140178016463c007914d0ace158c84b918b00ba21f441781c9226e081400290dd023e002c8c78017109e216c0d786312329005e102800521ba463488796d8801f00048ca8203002e464406581030cd6425c00c918b22060724112886900be005c8c88019231600b4007800b231e12cc01e402d802e46548c8866b043e00b433d8a92805b465400b91910cd6040c005918f0b02080c04b800521ba00b40eb92b4805b005c06590970032462c02e800f00ae442c01693a700bf005c8c8918d00be148c8c9405f8016463c25888d7002e04ac8c8402d802e032c84b80192316017404c9195232219ac08182030016463c00290dd000221a44778225045249240e481cb06ca02c489b918706360c9409895af005a55a431a4057802e46548c8866b0206080c00290dd00ae461c032919700be21444348ae680bf001486e811f0032462c007805f2329019600b80cb212e00648c5805d068a034a02bc00521ba047c00c918b001e465400b91910cd6040c005918f0b02080c04b8077232e015c2d488ef10a2017eb8b8b0b0be23a648c64057800a437408f80192316465400b91910cd6040c101836504520a9c434918d10a22c2a00cc0170196425c8ca91910cd6002c8c785810406158c0049029025e040c2d288f110d60064112400fa32a005c8c8866b0206002c8c78581000a437428d800f2316013425685630b4a23bc467974f2325003e02b918d0a36005c0659097232a46443358203000a437400085372052003c08540578a36005c0659097232a4644101800b231e000425880572316464c2f989b311b221ac00793ae80af002c8c784b1232a005c8c8866b020616042b185a511de015446b89b2809f16340278ff12755013e15080b480634d9484b4017a326005c8c5800b231e12b400290dd0bd64654027913700be025c2c082030062037481480f3042e01e402b86292b5e071c032851f231a163422480011f6a43a2032d195232619a400580011d0a2e7c3a08e892daa463489790131d26006c13482fc80bf002c8c78097002e462c8ca8581040600c406e9029000a43742f584ad0a3614ec3a0918c80af002c8c78097002e462c8ca8581040600c48c980dd2052001486e85eb0cd2019447f80570a36017c3114057a326019447f800521ba002c8c79195002e462c0279137012e1604101803101ba40a42f58669095a00047da80f300f21c24311890f0a3e238c8c6854b0b1a15ac02b4079842e002c7da85f10be652848c6858d2766145c25e94a50c6a0d42032c00b231e025c00b918b232a1604101803101ba40a425680011f6a234c46482531fde152c384918d0ad6017c2c68057a75616f405b9096809f04840e58631273e40147f44031802e462c8ca800b231e001486e8001066e013c2f880572052017c02a918d0b1a4ecc28b8031097a03bc8c980f30dce17ac10b91370c7a18c474a8efc80ab01548ca405f8a76017a02bc04f232a015c29c805f80aa) (ReplayFast.packedGroup 6 0x59fc773404d979651bc74a404b809231bc0248613186501260028026808b4704818403f87d243dc54f403d88aa04fa01cc011084500d62c69304804b146c11840218bae1ffc833401d86ce0be200cc13d1575003e3e6895712ba224440e800ba42e088c4a04005a7aa50044e887f90016003c0ee86370c721e5c1168004801f002c08d800b00225f4402987f9037a25ac3cb86350c6e057c33c97bf03363a3423b87f1006a0dd462882da8017294c4e88e870016003c560801b003a19940088531003208540109325294e00943cb878d0c6a18dc0a99795051e53ac23f80ed06b600f41248039084607240f0800104fe4ea435b96592142476485491d1056a0982010c0190042003a012c2150022002c560801b264a529c3cb878d0c6a18dc0a997952942527414794eb08fe03b401e8423004900f60a98239029d00961248039202a0b9c63f8cf680430854008800b1582006c4e8875106be310c943847f08464e842188b351f120b3200cc0110016003c56089d10ff24f7c3f887970ea21d4c31a86371892054c0a7400f803a002c4e887f9007e0064aea93df0fe24f843cb872d0c6a18dc2a494a10422008403f837529c2003c00d86f90a8a0b6c0d1827317e221dc5f6400fabaa006c10893e129421fe43f890e12f2a152439693df0f521e64008842304720b3c01292d1108e011401e8ddf001e21da022cf571a8e34447a982b31ce500f6298868b047624cc496892b0d7620440a183d907aa214c3c585c719e100863fc8d1880331fe4bdf89d10ff200f410a845700161fe4a5387970c6e527402280ed06b611dc0108249007219e4a5387970c6e0724b0180110016108c0d487a90f2a00fc43080190a8a0b6c132827325e22dd45c38b852d062ce200cc51b08460c2450f832b003609cc29880190a8a0bcc3978bf280434c94a5387970c6e52840d49603007e002c3fc82392eca008492386788043008411c8011043e53842cb81a3059e00cc960832b009203946648ca521c632fa024cc3f05ee23140a24045a94e1e5c4e887f9008900fe4e887f9006a364401f8a6f294d00fe4e887f9007b3b3433c4035822a1fe49ef87f10f2e0d4c31a85930069007614d800b13a21fe400e94a70fe21e5c10a8637293a5d2c01e8243007e0116bc280ee807f08e40768477029d00f600587f9003a1fc410a94a70f2e18dcb01949d2e96006c29886ed29c23a34841847726d62d245cd8b8717e2245c5f9403983be1d3a01ac9d121b205ac12f8636803b164c3fc86790dda1bc4430400b93a21fe419d800b280208fc11a8cb3048e2a6c07793df0fe21d643cb814f0c6d002e00e93fb06761fe407680db01d600d4b89858b0172163c0058a9a806b1fe4075833b047e57ac54d401d86761fe401c9013003a5e143fc833b0072404c00e863513a2113401a813f0f1a1fbca538b3719661c4c1c19713021a4cda01ac7f9067600e400e8635089a156c01a81c12eca035c1338a37094500763cb85df003a1fba01cc7f90c6e18e40cb87910bba164c01c855a801f003c65a4039889a04fa018d3fb010500b609a80352056180a015c60b29721b1489940258416501a00cc01b1a8e0bc49788e26802f1a2c06a86b8802b1f843c9843a801f0a5c6ef400d8e4a1e9486d400ba5a607d43cb8126800b001462440098e7a11ec3f74005a94e0d7c9ef4001801a000400285352315001600290dd232617ac00a90290016463c0068001007e146c07885392321000600a9029002e462c00c8009002e462c00a800d001e4534005918f000a437400091930bd62e7c0d18601004a15ac84b802b0ac64eac8c8402b8fa608e474982ab006500960048005002e43748c591930bd62e7c00a81a302ee05ec005918f232a16042569029007e003c8a684db11962344464882d0a961b5c7fc8629226e402484b40098012005c8c580152052006629691928013001486e8015205200fc040800b231e002400b918b095a001486e8015205200fc41288cd0181002600c9191001a00242888025002e462c005918f00023ed42b5804f212d0066005918f002e462c2568015205203fc295856301be5632004c01723160054814800d0016463c2c69191232a14ac60080091d0a208c32a8284802f006400b91910016463c00684b3002a40a48c9852f232a199c01e8e7a8033005c006801500560a9c9924017802a0034000858d009616f200ac00d25ba003429e800521ba462c005918f002a46442b191930bd614a473a4015801a14ec96d9193001a14ec2c6800f229a002c00290dd231617ac00a80172216084c0c993c52aba503484b8b292b5e074489b4017802a464c8c582d122ce00c400290dd023e01ac005918f095a013404b8019101a213c00b40198016463c256856b000a43742f5804d005a138408f827702960064422402d800a43744658019909a005ebae9194802b003429d800f229a000400a82392755005600290dd2326462c2f5800d0a76002c8c7955d212e15ac5d4400d801e45348c68017001a00542a2808c802b40a401c800521ba00fc00c800b231e11cc8c6400d80324634005918f000a43748c880452eae2374416800d205200fc990400d8016463c00c918d008a0054007914d001a08e4002802d21b90116007914d002e463428d808d08cd003600a800f229a0724006909703be)))) (q (q (ReplayFast.packedGroup 6 0x5f9457684250cea206c90887cd1dee5ee413a834b08be04f44ab89610afa22444638657043e040c420888d05d60c5405081d5209231f2029ce2f06ce0bf402080590e5a01743e6881b12c20be422b88c71d3a014c32b87f91b2a006c54192110e4255cc0eb8449188901763d586e31d3d01661b3805d1ded014e3e087ed0ff20be474e400f8062010400780590de2340479d8e1904f60e5402940598082003c37881bf2fca4aea007c03100823a8c17e8ccf1c5e37c41b3805904e601c4750800f00bb0be427d405980623a8c01182fc80ab010401880551d4601646f8839505fa39e40118273076e22ac324896109f61f3202cc2fd0f4a00c475187fb08d6110c3f08721004626749bc967080ab1bc402a4057a5fe19d46bc405580aa2f64859802080ab4fec0418dd10726340413d8053ab0e1ba42984041802206e201ac041004d00c637b87f280433cbc3248eca803300a47c440178d8a1be200ac0110c41003600b800d12ae00643e687ab154200540188036803300344ab80172b86009c002835c801b00845458021001a190445b8015151e004450291af0c9e28f418089c0801b00d402a800d116e19041398011114a0a4c5028a8f235e193c02b83bd00322702006c03511220034048809513d20c543768ad2806b2a744488091012a27948b18011140900863268027000a017a00ac015154a19345674015804e0084a1c893312b20052010c059154200844ab8931116e004404b809500a6017401a405380a61e9402c8aa10042255c4988891002e0034048809500c60c5495389f722c2111c9b780e680c71bb404b809516360176345870480a70164550802112ae24c445b8011002e0034240801b012e02545888053254e1a2c23a8b1326221c1a02cc02112ae22dc00b800d0902006c00886e31622014c23a89310e061cb450c80268063023c61c80268043009c00ac0170fa2012c0478c38801b005c00687cd002e1eac550800d004200543e880312292012a018c17d0041005600b87af0092289c3218a1a801b008400a800d00622b0c3268a9c80a74914507400d8022014c4ab88a527f6003400b8a1100ba28d2029c0530dda293a02bc9e11122024404a83aa80a700444ab88b7235e1bb4947401592ae22dc010801700a6020c02b805902ca1fec008830922c211345888a0f235e292c23582f50029017615895fc80b324c404a96730e062a8439687fb2a35015e00b808312ae24c445b8093012a015cb39870315421cb402c8a2d13e643ac3fd87bd2296292a02cc017004609cc00889310e061cb404a9673154222dc02c89db0ff61ef48d787ed08d6278202cc8910122025418b4057802e020c02b89f322c2277c0118957114a09cc02c89ef00ba201c31f89f080bb29b4afe89da80b32794324800513e1015e02c801100ad016600b808312ae22440488095062e09cc02c805d11220254048831704e622dc8d78017010622940198023089e28b45258a9d251206ec324813d03e608fc580405d802e008c5774059802e190c0118a9c80af005c04189571122024404a8a0f07560156011801680a74fec01040359a8e46bc52640318062005a010ca590c9a297a00bc021002e00d44e78641139100d63228651151d0086010864b000a2a5c010c017000a014c4e94017802e2abc00b864d15b1005e0138093012e025400b84552b9200d41918055004244ea02ad79900a900d6bcc8035213a0156002855c806b015404b80910ffe3c6c04790bf218219f433c97bf045e3ab401a90b90be6016484c83551632015a02cc097012242e405d80c70186031486181b080ab0154bcc87ff0cf22064af085dd0c6d0156bcc87ff00aa06ecae24055af320014ad995d31165005e02a8011002d00863ff81df0cf9005e37b8a0900b2572400b805d0dda1c8436f80211542018c326805f8c862ada02ec091012a017c3268ac313d229dc2699594802f016402e801700ca017e0488095153a2a2c4f2805f14e1019604980910c9a190c27389e9158629dc55b827b09a606ec89a92732115005eae486ed0e421b7c5508063000a005a031c091012a279452c8aa9154a0c544479672802f02543218a7d15ba2bd457b84f70f621cbc00b405da846017202cd42300b1017e26a959480b3112402f844900b1017e8a9805d812202544c5897d131246bc45c889522c60c544cf86ed13590166049809513d22904135827b0dde2b0a02ad58100a9015ebcc8a4500ae29dc5678ac3151650e4269892080af025c04a864d14e22a743fe8aa480ab2b643268aae80a7192c32489c080a33e747e9404f8dee124a026c04d241a4814290905a809b01348fe85272095013628f852d20a5012e0138005004e012c028804f06f62f2c02680530f9a255c4ae88a51262207402a8bcb26c63a5495d80232a5a57ec13983bd0bd23acc2b286e107c9015600d880700ea4aec011835d052a57ea027c05129b6190c320804b004e4aec011804f02761e947a482730f5a34f433a87cd1b3e255c452893125fe0edc6fb8787089235049b7405180a2536c029cf1d0c263be2028c02700a2179c320837b29c5014634382a90d46012c0138a91009e1eb430c87cd2452255413982fd00221fe43e095fb2fca01445e58e3d0816022c0b940518ff2190c2e58ba919a623e4b8e8e3d08aa0e449818df6809f) (q (ReplayFast.packedGroup 6 0x174c01940359872012a019c03d0016004422a8023000a306c02e82ad0a36015401e87f900164dac35e402393ba4a0a010c1b51836001402e8168802b0014007851b007a1fe4005936b00aa1f2400d81cf0df1002e01e8005002600c400a800b06f600843e68957114a00cc01a80490046018cafe40498ff20014008805e806b004c002800b002a0dec01087cd0ff20122019c7f9000a361c5418cae80470014007861f0036008c009837b0f9a255c452805704e60b4c26386a312c2231c4aa88ad116e1bec9088147006a32ec0198cc4806b29ec4ae88df000a003c3fc8a83172230e40e78e571cc201b49094021807a015400a800b00260044002800f06f6006c37d928f1b9e008477d8e6519fe19d451486a30046187c13c895712aa258470b88b7115a231c019400b8c82002c9f08457002a006c0338013006a53f41c2944a8017016402d864100a6005400980350022006c02a80050562002a02dc0150f5a1ebc3208dae80b3005400d803d00461904029c01100b21eb400287cd00a6255a02ccce31a9a5f9477540238f4a1c840c84015806200543fc84750fdd005602d8059002a255c45280550ff2001400980310046352ca96827315064bfc2f2405b802a01543fc8005002600c4008928f00b6190402fc1511a55016e018801107be00da02cc01512ae004400280532bf6577c031904280ab00c402a87f90b2a006a02ac0051522306c0188e290079014e00895fb25761754b684049806200d45418ce480131fac004875e807b001475d40318022009c00280312bf500ce535891902ae5992018c0530062009c002805500b6014c02480270ff21f043d4878d00be016401e8155006609cc5238d7a80bf016c0298031004e00143e0805f00c734d495d405b80a6009c00287c100b6008c139805fabb20d7202dc053004e00c400280558c3e017a029c7b700a901263db87bf0f7a1f040138031000a006ca2d804900a614c402d87a900c60bf4a7384d5010a0e4c0ce4063804e0014018851b00bf19040074053803600140088d6c8037004c00d4049804e1bb400287b7030e009c00287b7006200446b68027000a1edc01887c1033a009c00287b70f7e00c402486411e3d012601387b70f7a14c4002803100921cbca6c404987261edc3de8531004e00143df945b0f5201240078f4109ee08da024c6410063009c3db8053004e017c00287c10f1a004c00d87210062064475d403180be008c13987c10026006c0088049004e1bb401a80050f52002e3e6895712ba2244452881d00164bfc018400b993e002c947404980be0a343db80270ff2017c9b5804880bf009c00287b72c1e009c00296110f82004c3d4805f0f9e255c00d80270ff200143de878d00220554031803d05fa01942ea95fa80cb08ac675405f8f82004c00d80270ff21efc3c6801100be055401e8063199a5f941404063804e1fe43e08013003605543c6803d002200143d4851b001e1f344ab88a50c8657ecb3d835c80bf009c00292ba80b31e543cc805880b71a143458f5280b350fc3f494408093001440940418d6e0002009c059051a009c02480410026036c07582c2802701044bc8059004e008c024801308e232cc75d844f0366016c0c04013804e004c9ef4041acb6004e031805f00b2008c01386ed0f7a0124227825d0082016c00981812a65018e0248eba80bf009c024823f1d75016602f8083192e404c02c405f80b211b420382c1004d01663fd82190092020c62a4037804e0014abb4035806e38ac01a8e4f1b061ecc3e68957123e38d48838e4d0022008c14a8d26806b1b9c01a8e54806f1bc437b8e551c9a360c3d787cd12aa009c5308011000a30e46938555072623e434280351c9d00563e88015009600dc00a87cd00b200140b840598f9a1f4400a87ab0f5a01649738f2280b301643e880151e421f4400a87c90dc23a5a02cc0590f9a1eb400a87d1009600443d580371ac101663e88015009600dc3e880150f9a1eac3d687850f0601641dc88a912461a9c2f38eec80b317a47764015804e017c0a087f91836016420f817d002a420a02cc7cd004e199400284fb00b219044f58c3880b34f8422b87cd000a199427d80592a5205f43208c3929c245f4530405f804e1f343d58665000a13ec3208acb1871016601387cd0f56001498b83e4806357f401886411aed01560138053800a583a006c00d01a1006600c8fd28073115439195730fd5003e00780388083110c23582be807354b400ec6f5003900866b58cff2fca3ce200ec6ed05f9003e007801d051a0082018d5fd0a0d0086018800f003a008402082fd004e014c02c8501088e00441bd87f9006601549418c391796174c01c405980a6410c139801106f6014c0e9805508aa1f344b088c70ff24a0c61c8bcb00b21f0402f85ad0fde19fc22b821f090e352a02fc01103a611549418c1b00ba1f043fc800901dd017606c80db1bd901663fc8039803600e47e9803c80ab11543e6895d103a1fe44ee8d5d1c7a165cbdc876506c21cb46c6801b05de4dfa029cecb0c9a3bd2010c055051a014c010405582ca401c9db808317b1014e8038082803b00c4a6b400f8062583c02a800f008206fcbf28053003a1cb437880591cbd007602e84752aa21bc43fc97e51cbe0074797405dafca006c37d86f11cbe372400687af06ce) (ReplayFast.packedGroup 5 0x7e7fa80170016004c3d2852d0069005e0128006801f001c00080230016005c00987a50faa1e8c7e9867d0a5a149c0288fcb1f9a003c0d340178002001c009801f002e1e947e980331fa6084c08b8fd50b6609440c680190be600e200bc0150fba1f5424f92f5022e005c2d78c34802f1e9400584e7002e3f4a00fc78d0f22181c7ea8f8d0026001c00087a3006e3f4c00f8e97034a068c28d80b31efe3fe44118283007314e47e640379fa61e942d9803389ce002c00bc52d1f95004e00380010f1a1f543d187911eea005c7ae8f730c0e17d400f80291eb6009474b80130cf9009600080238b66009a00bc007002e3dcc00a8f6700021f743d187db0f4e007c2f880291eb604a434a83fd1eb20cd47b183111f2a00942d9800a803f1e8c1a785b30c21005e7b487d5032a007a000c001000d004e0cd8f68800f46ec0134001800214fc3c687dd0f461e9c00480271512008c50a8ada8003000400a87a50f46002c37c86b5000e3d9c7b98f632ece3db428f8f6f0b1a1b2c7b2825726a63d62003c001001600cc2c680071f6614b47d782c7002e17c40308012800f1e943d180150df21ad401986cb0b1a00dc01c82c7002e3d842f880610052001c7c3403980161e943d186f90d6a00cc36580370a5a00bc7db8901257a208cbf140378b1a00547e28fbb04ae4d4c7c0403380161e94018c031006500d62738fe480673fac29084e71fc500c600587a50a5a22ba017c0151ece14b47e040079f0a095c003401f8cfa009a000c2cf0001005e3d28f90800300040238fca80033da400b82bb0002007c29c800b0a5a3f4a00fc0151f7e03f47eb87a50f1e1e343d188171f9a146c5ee4017802a005c7df8f691f9a010c290974510463f4c4698fef1fa9005e3d287a30a72005a00ac015003e1e9427382d51f96007c005802f28360b542958fd0805f0b547e682d5003e002c2928fd1003e00bc3be8a0d2f4a033a017c7911461007e3ee87db0062007c1658306803f0b54018809d0fb61e3c04f871b0fba1e4cb798099003e00bc1b087a50f461e9c14c8fbd1efe3eb437a86e904de0c3c4fd89f5084227e2018c78d1512009a010c1930a7a06647c68fcd1fa617dc00c401b8012033200ac2d505ae3da2009c0291f0500462f880030031003e030937080171fcc52b8009804e002c01e87f900aa004422a8023002a006c0108035001e004c018800901da1fbc22b824d043e1904a9d80368013002c008803d08aa008c00a8c1b00aa174c00d80210ff2004c01880088037306c3fc800521f6222c2e98dec802b00f4005801108aa008c00d94010ff208bc11e807f0071003e002800f002a))) (q (ReplayFast.packedGroup 4 0x147c7fe4013a04a147c8134011802214b429080e922fd004685b852722f20c4485a400f85b24cb2003c007001b0b3c9964009856e151c0054007800e0b54996400781c63a1a000c0010055000e004960e8003000400780030002001c0458015001a1e343d1879105b214f437482c51fae3f343048010801f0004003808b002a00343d1800f0be20b6429e86e9058a3f5c7e6801180822f42007c00105b20062003c013001600543d280071f9a147c24a40078002005c7e8800d001600543d2878d0f461f6c0078fcb058a004400397c2802300043c687910022181a00bc00b002a148c2948fcd001e3f2a00ac00105b23f4a009c2d90001003600082d9001a009a007c0010f4a6002006c0130016003c7e8800d0f4a1e8c37c86c51f9a148c7e94013801e00043ea87a30d02008400d400f800215142c78001022616f4006c7731fa23f4c007800d1f99003e00082a70a7a3f2c294800a801b148c00e4007815a012c15a40018f4a004c00b800b0062005400f80170016003c009800700021e943ea858d004e19942db867d09ce003429680230faa19f43c687a70f2217c43038029032a3e2cae79276801b1dcc07e80690f1a1e447fb833f0b12008c2f88607032a00fc7ee820f239a0032011c6e52f85005600b800b002a1e947e284e7005d) (q (ReplayFast.packedGroup 2 0x140014001809e376c99680070012000437b800b0de60b54009800d168d00266ed800900031bdc992932d0f6e1ffc7d28001005a00ea006c00f001a004404c8e8680130024396960280131d8400787ff0dee004c0058009124a0132009c6f70dce103a008c0450022004c81183111ff5004e00983111ffe) (ReplayFast.packedGroup 0 0x270002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37690 : (runProg 6 (evenMask 217) (s37690,get4 s37690 0) p37690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h64 h84 h102 h106 h108 h111 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37690 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z3303 126),Z6731,(R u1 Z3 1)⟩,⟨(R u7 Z713 7),Z4260,(R Z7808 u108 108),(R u7 Z713 7)⟩,⟨Z1421,Z4933,Z1421,Z1421⟩,⟨Z2235,(R Z5539 u102 102),Z2235,Z2235⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3505,Z6906,(R (R Z165 u12 12) u20 20)⟩,⟨(R Z887 u20 20),Z4486,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1606,Z5033,Z1606,Z1606⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z5660 u102 102),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z342 7),Z3726,Z7179,(R u7 Z342 7)⟩,⟨Z1072,Z4651,Z1072,Z1072⟩,⟨Z1791,Z5290,Z1791,Z1791⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5769 u106 106),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z538,(R Z3986 u12 12),(R Z7557 u108 108),Z538⟩,⟨(R u84 Z1221 84),(R Z4820 u12 12),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1992 7),(R Z5432 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2928,(R Z6086 u108 108),Z2928,Z2928⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3341,(R Z6789 u108 108),(R u65 Z21 65)⟩,⟨Z774,(R Z4332 u106 106),Z774,Z774⟩,⟨(R u84 Z1440 84),Z4962,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2259,Z5574,Z2259,Z2259⟩⟩,⟨⟨Z247,Z3550,(R Z6982 u28 28),Z247⟩,⟨(R Z940 u20 20),(R Z4535 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1655,Z5200,Z1655,Z1655⟩,⟨Z2556,Z5683,Z2556,Z2556⟩⟩,⟨⟨(R u1 Z392 1),Z3778,Z7265,(R u1 Z392 1)⟩,⟨Z1110,Z4716,Z1110,Z1110⟩,⟨Z1822,(R Z5330 u106 106),Z1822,Z1822⟩,⟨(R u126 Z2803 126),Z5796,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4028 u12 12),(R Z7614 u108 108),(R Z595 u108 108)⟩,⟨(R u121 Z1268 121),(R Z4840 u12 12),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2047,(R Z5456 u102 102),Z2047,Z2047⟩,⟨(R (R u121 Z2964 121) u125 125),Z6290,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3388,(R Z6847 u28 28),(R u1 Z38 1)⟩,⟨Z801,(R Z4383 u106 106),Z801,Z801⟩,⟨(R Z1498 u125 125),(R Z4991 u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5604 u102 102),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z3615,(R Z7024 u111 111),(R u7 Z306 7)⟩,⟨(R u84 Z1004 84),(R Z4566 u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1703 65),(R Z5236 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2642 116),(R Z5717 u102 102),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z450,Z3826,(R Z7366 u108 108),Z450⟩,⟨(R u7 Z1141 7),(R Z4777 u12 12),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1857,(R Z5366 u102 102),Z1857,Z1857⟩,⟨(R Z2849 u63 63),Z5833,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z646,(R Z4079 u102 102),Z7705,Z646⟩,⟨Z1322,(R (R Z4862 u12 12) u106 106),Z1322,Z1322⟩,⟨Z2081,Z5474,Z2081,Z2081⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6502,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3447,Z6886,(R u65 Z70 65)⟩,⟨(R u65 Z843 65),(R Z4432 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1564,(R Z5013 u106 106),Z1564,Z1564⟩,⟨(R Z2426 u63 63),Z5627,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z326 71),Z3661,Z7102,(R u71 Z326 71)⟩,⟨Z1032,Z4596,Z1032,Z1032⟩,⟨Z1737,(R Z5266 u102 102),Z1737,Z1737⟩,⟨(R u116 Z2695 116),(R Z5745 u102 102),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z490 u106 106),Z3864,Z7461,(R Z490 u106 106)⟩,⟨Z1182,(R Z4800 u12 12),Z1182,Z1182⟩,⟨Z1923,Z5385,Z1923,Z1923⟩,⟨Z2878,Z5970,Z2878,Z2878⟩⟩,⟨⟨Z681,Z4199,(R Z7754 u28 28),Z681⟩,⟨(R Z1365 u28 28),(R Z4884 u12 12),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2131 u106 106),Z5499,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6610,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3317,Z6740,(R u1 Z7 1)⟩,⟨(R u7 Z720 7),(R Z4275 u106 106),(R Z7824 u111 111),(R u7 Z720 7)⟩,⟨Z1426,(R Z4941 u102 102),Z1426,Z1426⟩,⟨(R Z2239 u108 108),(R Z5544 u106 106),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R u84 Z186 84),Z3521,Z6923,(R u84 Z186 84)⟩,⟨Z899,(R (R Z4514 u102 102) u106 106),Z899,Z899⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5039,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2515 57),(R Z5665 u106 106),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z362 71),Z3742,Z7204,(R u71 Z362 71)⟩,⟨Z1076,Z4665,Z1076,Z1076⟩,⟨Z1802,Z5296,Z1802,Z1802⟩,⟨Z2748,(R Z5775 u106 106),Z2748,Z2748⟩⟩,⟨⟨Z544,(R Z3995 u12 12),(R Z7588 u28 28),Z544⟩,⟨(R u84 Z1226 84),(R Z4826 u12 12),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1997 7),Z5437,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R Z6130 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3355,(R Z6808 u28 28),(R u65 Z26 65)⟩,⟨(R Z783 u12 12),Z4340,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z4971,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2295,(R Z5587 u102 102),Z2295,Z2295⟩⟩,⟨⟨Z271,Z3568,(R Z6994 u28 28),Z271⟩,⟨(R u84 Z945 84),(R Z4543 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1659,(R Z5211 u102 102),Z1659,Z1659⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5690,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z415 65),Z3786,(R Z7275 u111 111),(R u65 Z415 65)⟩,⟨Z1118,(R (R Z4741 u12 12) u106 106),Z1118,Z1118⟩,⟨Z1829,Z5343,Z1829,Z1829⟩,⟨(R u126 Z2816 126),Z5800,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z599,(R Z4036 u12 12),(R Z7646 u28 28),Z599⟩,⟨(R u121 Z1276 121),(R (R (R Z4849 u12 12) u102 102) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2054,(R Z5460 u102 102),Z2054,Z2054⟩,⟨Z3018,(R Z6334 u108 108),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3415,(R Z6859 u108 108),(R u1 Z42 1)⟩,⟨Z805,Z4396,Z805,Z805⟩,⟨(R u126 Z1536 126),Z4996,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5609 u106 106),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩⟩,⟨⟨(R u7 Z312 7),Z3620,(R Z7049 u108 108),(R u7 Z312 7)⟩,⟨(R u84 Z1008 84),(R Z4571 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1714,Z5245,Z1714,Z1714⟩,⟨(R u116 Z2647 116),(R Z5725 u102 102),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R Z462 u12 12),Z3830,(R Z7379 u108 108),(R Z462 u12 12)⟩,⟨(R u7 Z1148 7),(R Z4782 u12 12),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1871,(R Z5370 u102 102),Z1871,Z1871⟩,⟨(R u127 Z2853 127),Z5847,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z652,(R Z4083 u106 106),(R Z7723 u108 108),Z652⟩,⟨Z1336,(R (R Z4866 u12 12) u106 106),Z1336,Z1336⟩,⟨(R u57 Z2089 57),Z5482,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,(R Z6534 u28 28),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3471,Z6890,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z851 65),Z4443,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1582,(R Z5017 u106 106),Z1582,Z1582⟩,⟨Z2461,Z5633,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z330 71),Z3670,Z7123,(R u71 Z330 71)⟩,⟨Z1046,Z4616,Z1046,Z1046⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5271 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z5754 u106 106),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z512,Z3881,(R Z7497 u108 108),Z512⟩,⟨Z1198,(R Z4806 u12 12),Z1198,Z1198⟩,⟨(R u46 Z1929 46),Z5393,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5990 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z689,(R Z4215 u106 106),(R (R (R Z7763 u28 28) u108 108) u111 111),Z689⟩,⟨Z1373,(R Z4889 u12 12),Z1373,Z1373⟩,⟨(R u46 Z2149 46),(R Z5511 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u127 Z3255 127),Z6634,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3323,Z6747,(R u1 Z13 1)⟩,⟨(R u71 Z733 71),Z4303,(R (R Z7843 u108 108) u111 111),(R u71 Z733 71)⟩,⟨(R u84 Z1431 84),Z4947,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2244,(R Z5549 u106 106),Z2244,Z2244⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3528,Z6937,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z905 84),(R Z4524 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1638,Z5044,Z1638,Z1638⟩,⟨(R u121 Z2538 121),(R Z5669 u106 106),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3753,(R Z7250 u28 28),(R u71 Z366 71)⟩,⟨Z1088,Z4679,Z1088,Z1088⟩,⟨Z1813,Z5308,Z1813,Z1813⟩,⟨Z2758,(R Z5781 u106 106),Z2758,Z2758⟩⟩,⟨⟨Z575,(R (R Z4006 u12 12) u102 102),(R Z7592 u28 28),Z575⟩,⟨Z1235,(R Z4830 u12 12),Z1235,Z1235⟩,⟨(R u71 Z2016 71),(R Z5443 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),Z6234,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3373,Z6831,(R u65 Z30 65)⟩,⟨Z790,Z4354,Z790,Z790⟩,⟨Z1476,(R Z4980 u102 102),Z1476,Z1476⟩,⟨Z2310,Z5591,Z2310,Z2310⟩⟩,⟨⟨Z294,Z3575,(R Z7000 u28 28),Z294⟩,⟨(R u84 Z952 84),(R Z4548 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u1 Z1672 1),Z5215,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2602 116),(R (R Z5708 u102 102) u106 106),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u65 Z424 65),Z3803,Z7298,(R u65 Z424 65)⟩,⟨Z1126,(R Z4747 u12 12),Z1126,Z1126⟩,⟨(R Z1839 u52 52),(R Z5353 u106 106),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2828,Z5818,Z2828,Z2828⟩⟩,⟨⟨Z625,(R Z4044 u12 12),(R Z7651 u28 28),Z625⟩,⟨Z1282,(R (R Z4853 u12 12) u102 102),Z1282,Z1282⟩,⟨Z2064,(R Z5465 u106 106),Z2064,Z2064⟩,⟨(R u57 Z3032 57),Z6374,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3425,(R Z6866 u111 111),(R u65 Z62 65)⟩,⟨Z809,Z4412,Z809,Z809⟩,⟨(R u126 Z1544 126),(R Z5004 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5613 u106 106),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z3641,Z7073,(R u7 Z317 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4578 u106 106),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1723,Z5256,Z1723,Z1723⟩,⟨Z2655,(R Z5729 u102 102),Z2655,Z2655⟩⟩,⟨⟨Z472,Z3839,Z7427,Z472⟩,⟨(R u71 Z1163 71),(R Z4790 u12 12),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1908,(R Z5375 u106 106),Z1908,Z1908⟩,⟨(R u127 Z2859 127),Z5857,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z657,Z4092,(R Z7741 u28 28),Z657⟩,⟨Z1340,(R Z4871 u12 12),Z1340,Z1340⟩,⟨(R u57 Z2100 57),Z5486,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6550 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3489,Z6894,(R u71 (R u65 Z115 65) 71)⟩,⟨Z859,(R Z4471 u102 102),Z859,Z859⟩,⟨(R u127 Z1589 127),Z5022,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u46 Z2469 46),Z5647,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨Z334,Z3692,(R Z7141 u108 108),Z334⟩,⟨Z1054,Z4630,Z1054,Z1054⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5275 u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z5759 u106 106),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R Z518 u12 12),Z3939,(R Z7522 u28 28),(R Z518 u12 12)⟩,⟨(R Z1207 u20 20),(R Z4810 u12 12),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1937,Z5409,Z1937,Z1937⟩,⟨(R u116 Z2909 116),Z6010,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R Z700 u110 110),Z4227,(R Z7778 u108 108),(R Z700 u110 110)⟩,⟨Z1379,(R Z4899 u12 12),Z1379,Z1379⟩,⟨Z2189,Z5524,Z2189,Z2189⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z6674 u108 108),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3328,(R Z6760 u108 108),(R u1 Z17 1)⟩,⟨(R u71 Z745 71),(R Z4326 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u84 Z1435 84),Z4958,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2250,Z5564,Z2250,Z2250⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3545,Z6965,(R u71 (R u65 Z221 65) 71)⟩,⟨Z915,(R Z4528 u102 102),Z915,Z915⟩,⟨Z1646,Z5054,Z1646,Z1646⟩,⟨(R u121 Z2547 121),Z5674,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z370 71),Z3762,(R Z7256 u28 28),(R u71 Z370 71)⟩,⟨Z1103,Z4702,Z1103,Z1103⟩,⟨Z1817,Z5323,Z1817,Z1817⟩,⟨(R Z2769 u125 125),Z5789,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z583,(R Z4020 u12 12),(R Z7601 u108 108),Z583⟩,⟨(R u57 Z1248 57),(R Z4835 u12 12),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2036,Z5449,Z2036,Z2036⟩,⟨(R u121 Z2957 121),(R Z6254 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,(R Z6841 u28 28),(R u65 Z34 65)⟩,⟨Z797,Z4364,Z797,Z797⟩,⟨Z1490,Z4984,Z1490,Z1490⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z5600 u102 102),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R Z298 u102 102),Z3594,Z7016,(R Z298 u102 102)⟩,⟨(R u84 Z999 84),(R Z4560 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u65 Z1695 65),(R Z5225 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u52 52),(R (R Z5712 u102 102) u106 106),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u65 Z431 65),Z3822,(R Z7333 u28 28),(R u65 Z431 65)⟩,⟨(R u7 Z1132 7),(R Z4770 u12 12),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u116 Z1850 116),Z5360,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2837,Z5825,Z2837,Z2837⟩⟩,⟨⟨Z632,Z4064,(R Z7690 u28 28),Z632⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z4857 u12 12) u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2077 u102 102),(R Z5469 u106 106),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u121 Z3047 121),Z6422,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3441,(R (R Z6878 u108 108) u111 111),(R u65 Z66 65)⟩,⟨(R u1 Z817 1),(R Z4427 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1554,(R Z5008 u102 102),Z1554,Z1554⟩,⟨(R Z2422 u63 63),Z5619,(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),Z3647,Z7088,(R u71 Z321 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4583 u106 106),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1732,(R Z5261 u102 102),Z1732,Z1732⟩,⟨Z2659,(R Z5734 u102 102),Z2659,Z2659⟩⟩,⟨⟨Z483,Z3860,(R Z7447 u28 28),Z483⟩,⟨(R u71 Z1171 71),(R Z4794 u12 12),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1919 u102 102),(R Z5379 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2866 127),Z5954,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u46 Z667 46),Z4116,(R Z7749 u28 28),(R u46 Z667 46)⟩,⟨Z1358,(R Z4877 u12 12),Z1358,Z1358⟩,⟨(R u121 Z2123 121),Z5492,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3203 126),Z6570,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨Z141,Z3498,(R Z6898 u111 111),Z141⟩,⟨Z881,(R Z4476 u106 106),Z881,Z881⟩,⟨(R u127 Z1595 127),Z5027,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u111 111),(R Z5655 u102 102),(R (R (R Z2501 u108 108) u110 110) u111 111),(R (R (R Z2501 u108 108) u110 110) u111 111)⟩⟩,⟨⟨(R u7 Z338 7),Z3706,Z7153,(R u7 Z338 7)⟩,⟨Z1062,Z4640,Z1062,Z1062⟩,⟨Z1787,Z5285,Z1787,Z1787⟩,⟨(R u116 Z2713 116),(R Z5764 u106 106),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z525,(R Z3976 u12 12),Z7539,Z525⟩,⟨(R u84 Z1215 84),(R (R Z4816 u12 12) u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1984 7),Z5423,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2920,Z6030,Z2920,Z2920⟩⟩,⟨⟨(R Z704 u110 110),Z4240,(R Z7799 u108 108),(R Z704 u110 110)⟩,⟨Z1390,Z4929,Z1390,Z1390⟩,⟨Z2204,(R Z5533 u102 102),Z2204,Z2204⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6713,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z3304 126),Z6734,(R u1 Z4 1)⟩,⟨(R u7 Z714 7),(R Z4270 u102 102),(R (R Z7812 u108 108) u111 111),(R u7 Z714 7)⟩,⟨(R u84 Z1422 84),Z4934,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z5540 u102 102),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3506,Z6910,(R (R Z166 u12 12) u20 20)⟩,⟨(R Z888 u20 20),Z4490,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1614,Z5034,Z1614,Z1614⟩,⟨Z2507,(R Z5661 u102 102),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z343 7),Z3727,(R Z7185 u111 111),(R u7 Z343 7)⟩,⟨Z1073,Z4654,Z1073,Z1073⟩,⟨Z1793,Z5292,Z1793,Z1793⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5770 u106 106),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z540,(R Z3988 u12 12),(R Z7568 u28 28),Z540⟩,⟨Z1222,(R Z4821 u12 12),Z1222,Z1222⟩,⟨(R u7 Z1993 7),(R Z5433 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z6114,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3351,Z6798,(R u65 Z22 65)⟩,⟨(R Z779 u12 12),Z4334,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1443,Z4963,Z1443,Z1443⟩,⟨(R Z2264 u12 12),Z5575,(R Z2264 u12 12),(R Z2264 u12 12)⟩⟩,⟨⟨Z268,Z3563,(R Z6988 u108 108),Z268⟩,⟨(R Z941 u20 20),(R Z4536 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1656,Z5203,Z1656,Z1656⟩,⟨Z2560,Z5685,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z396 1),Z3780,(R Z7268 u108 108),(R u1 Z396 1)⟩,⟨Z1112,(R Z4734 u12 12),Z1112,Z1112⟩,⟨Z1823,Z5333,Z1823,Z1823⟩,⟨(R u126 Z2807 126),Z5797,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4030 u12 12),(R Z7623 u108 108),(R Z596 u108 108)⟩,⟨(R u121 Z1270 121),(R Z4842 u12 12),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2049,(R Z5457 u102 102),Z2049,Z2049⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6318,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3390,(R Z6852 u108 108),(R u1 Z39 1)⟩,⟨Z802,(R Z4384 u106 106),Z802,Z802⟩,⟨(R u126 Z1530 126),(R Z4992 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5605 u102 102),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩⟩,⟨⟨(R u7 Z308 7),Z3616,Z7026,(R u7 Z308 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4567 u106 106),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u65 Z1704 65),(R Z5237 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2644 116),(R Z5718 u102 102),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z457,Z3827,(R Z7367 u111 111),Z457⟩,⟨(R u7 Z1143 7),(R Z4778 u12 12),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u116 Z1860 116),(R Z5367 u102 102),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2850 u63 63),Z5835,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z647,(R Z4080 u102 102),(R Z7708 u108 108),Z647⟩,⟨Z1326,(R (R Z4863 u12 12) u106 106),Z1326,Z1326⟩,⟨(R Z2082 u102 102),Z5476,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u121 Z3058 121),Z6506,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3449,Z6887,(R u65 Z71 65)⟩,⟨(R u65 Z845 65),Z4433,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1579 u63 63),(R Z5014 u106 106),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2427 u63 63),Z5628,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 Z327 71),Z3663,(R Z7103 u108 108),(R u71 Z327 71)⟩,⟨Z1038,Z4602,Z1038,Z1038⟩,⟨Z1741,(R Z5268 u106 106),Z1741,Z1741⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5748 u102 102),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R Z491 u106 106),Z3866,(R Z7470 u108 108),(R Z491 u106 106)⟩,⟨Z1184,(R (R Z4802 u12 12) u102 102),Z1184,Z1184⟩,⟨Z1925,Z5388,Z1925,Z1925⟩,⟨Z2888,Z5974,Z2888,Z2888⟩⟩,⟨⟨Z683,(R Z4210 u102 102),(R (R Z7756 u28 28) u111 111),Z683⟩,⟨Z1369,(R Z4885 u12 12),Z1369,Z1369⟩,⟨(R u46 Z2141 46),Z5503,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u127 Z3242 127),(R Z6614 u108 108),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3318,Z6741,(R u1 Z9 1)⟩,⟨(R u7 Z722 7),(R Z4276 u106 106),(R (R Z7827 u108 108) u111 111),(R u7 Z722 7)⟩,⟨(R u84 Z1428 84),(R Z4942 u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z5545 u106 106),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩⟩,⟨⟨(R u84 Z187 84),Z3522,Z6924,(R u84 Z187 84)⟩,⟨(R u84 Z901 84),(R (R Z4515 u102 102) u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1633,Z5040,Z1633,Z1633⟩,⟨(R u57 Z2518 57),(R Z5666 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z363 71),Z3746,(R Z7217 u28 28),(R u71 Z363 71)⟩,⟨Z1077,Z4666,Z1077,Z1077⟩,⟨Z1803,Z5300,Z1803,Z1803⟩,⟨Z2749,(R Z5776 u106 106),Z2749,Z2749⟩⟩,⟨⟨Z545,(R Z3999 u12 12),(R Z7589 u28 28),Z545⟩,⟨(R u84 Z1227 84),(R (R Z4827 u12 12) u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2007 71),Z5438,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6138,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3357,Z6811,(R u65 Z27 65)⟩,⟨Z785,Z4344,Z785,Z785⟩,⟨(R (R Z1470 u30 30) u61 61),Z4972,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2300 46),(R Z5588 u106 106),(R u46 Z2300 46),(R u46 Z2300 46)⟩⟩,⟨⟨Z272,Z3570,(R Z6995 u28 28),Z272⟩,⟨(R u84 Z947 84),(R Z4544 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u1 Z1663 1),(R Z5212 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5691,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z418 65),Z3787,(R Z7283 u108 108),(R u65 Z418 65)⟩,⟨Z1123,(R Z4743 u12 12),Z1123,Z1123⟩,⟨Z1831,Z5344,Z1831,Z1831⟩,⟨(R Z2821 u102 102),Z5804,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z609,(R Z4038 u12 12),(R Z7647 u28 28),Z609⟩,⟨(R u121 Z1277 121),(R (R Z4850 u12 12) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2055,(R Z5461 u102 102),Z2055,Z2055⟩,⟨(R u57 Z3020 57),(R Z6338 u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3417,Z6862,(R u1 Z43 1)⟩,⟨Z806,Z4399,Z806,Z806⟩,⟨(R u126 Z1539 126),Z5000,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5610 u106 106),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩⟩,⟨⟨(R u7 Z314 7),Z3632,Z7056,(R u7 Z314 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4572 u106 106),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1715,(R Z5248 u106 106),Z1715,Z1715⟩,⟨(R u116 Z2649 116),(R Z5726 u102 102),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R Z464 u12 12),Z3832,Z7404,(R Z464 u12 12)⟩,⟨(R u7 Z1149 7),(R Z4787 u12 12),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1893,(R Z5371 u102 102),Z1893,Z1893⟩,⟨Z2854,Z5848,Z2854,Z2854⟩⟩,⟨⟨Z653,(R Z4084 u106 106),(R Z7734 u28 28),Z653⟩,⟨Z1337,(R Z4868 u12 12),Z1337,Z1337⟩,⟨(R u57 Z2095 57),Z5483,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6538 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3472,(R Z6891 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z853 65),Z4444,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u127 Z1583 127),(R Z5018 u106 106),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2463,Z5635,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z331 71),Z3689,(R Z7124 u108 108),(R u71 Z331 71)⟩,⟨Z1049,Z4624,Z1049,Z1049⟩,⟨(R Z1761 u102 102),(R Z5272 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2704 116),(R Z5755 u106 106),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R Z514 u12 12),(R Z3895 u12 12),(R Z7502 u28 28),(R Z514 u12 12)⟩,⟨Z1202,(R Z4807 u12 12),Z1202,Z1202⟩,⟨Z1931,Z5394,Z1931,Z1931⟩,⟨(R u116 Z2905 116),Z5994,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z690,(R Z4216 u106 106),(R (R Z7765 u28 28) u108 108),Z690⟩,⟨Z1375,(R Z4891 u12 12),Z1375,Z1375⟩,⟨Z2151,Z5514,Z2151,Z2151⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z6638 u108 108),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3325,(R Z6754 u28 28),(R u1 Z14 1)⟩,⟨(R u71 Z736 71),Z4306,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1432,(R Z4955 u102 102),Z1432,Z1432⟩,⟨Z2245,Z5559,Z2245,Z2245⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3530,Z6939,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z906 84),(R Z4525 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1640,Z5047,Z1640,Z1640⟩,⟨(R u121 Z2541 121),(R Z5670 u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z367 71),Z3754,(R Z7251 u28 28),(R u71 Z367 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4683,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1814,(R Z5316 u102 102),Z1814,Z1814⟩,⟨Z2761,(R Z5783 u106 106),Z2761,Z2761⟩⟩,⟨⟨Z577,(R (R Z4010 u12 12) u106 106),(R (R Z7593 u28 28) u108 108),Z577⟩,⟨(R u57 Z1239 57),(R Z4831 u12 12),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2019 71),(R Z5444 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),Z6238,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,Z6832,(R u65 Z31 65)⟩,⟨Z791,Z4356,Z791,Z791⟩,⟨Z1484,(R Z4981 u106 106),Z1484,Z1484⟩,⟨Z2339,Z5596,Z2339,Z2339⟩⟩,⟨⟨(R Z295 u102 102),Z3579,(R Z7005 u108 108),(R Z295 u102 102)⟩,⟨Z969,(R Z4554 u106 106),Z969,Z969⟩,⟨(R u65 Z1689 65),Z5218,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,(R (R Z5709 u102 102) u106 106),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z427 65),Z3805,Z7300,(R u65 Z427 65)⟩,⟨Z1127,(R Z4748 u12 12),Z1127,Z1127⟩,⟨Z1845,Z5354,Z1845,Z1845⟩,⟨Z2829,Z5819,Z2829,Z2829⟩⟩,⟨⟨Z628,Z4058,Z7659,Z628⟩,⟨Z1288,(R (R Z4854 u12 12) u102 102),Z1288,Z1288⟩,⟨Z2073,(R Z5466 u106 106),Z2073,Z2073⟩,⟨(R u57 Z3033 57),(R Z6386 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3427,Z6868,(R u65 Z63 65)⟩,⟨Z810,Z4414,Z810,Z810⟩,⟨(R u126 Z1545 126),(R Z5005 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u46 Z2370 46),(R Z5614 u106 106),(R u46 Z2370 46),(R u46 Z2370 46)⟩⟩,⟨⟨(R u71 Z318 71),Z3642,Z7082,(R u71 Z318 71)⟩,⟨(R u84 Z1013 84),(R Z4579 u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1724,(R (R Z5258 u102 102) u106 106),Z1724,Z1724⟩,⟨Z2656,(R Z5730 u102 102),Z2656,Z2656⟩⟩,⟨⟨Z477,Z3854,Z7437,Z477⟩,⟨(R u71 Z1165 71),(R Z4791 u12 12),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1909,(R Z5376 u106 106),Z1909,Z1909⟩,⟨(R u127 Z2860 127),Z5858,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u46 Z659 46),Z4095,(R Z7742 u28 28),(R u46 Z659 46)⟩,⟨Z1341,(R Z4872 u12 12),Z1341,Z1341⟩,⟨(R u57 Z2102 57),Z5488,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3120 u108 108),(R (R Z6554 u28 28) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3491,Z6895,(R u71 (R u65 Z125 65) 71)⟩,⟨Z864,(R Z4472 u102 102),Z864,Z864⟩,⟨Z1590,Z5023,Z1590,Z1590⟩,⟨Z2472,Z5648,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z335 7),Z3696,Z7145,(R u7 Z335 7)⟩,⟨Z1056,Z4632,Z1056,Z1056⟩,⟨Z1765,Z5277,Z1765,Z1765⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5761 u106 106),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z519,Z3947,(R Z7525 u28 28),Z519⟩,⟨(R u84 Z1209 84),(R Z4811 u12 12),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u46 Z1939 46),Z5415,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u116 Z2910 116),(R Z6014 u108 108),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z701 u110 110),Z4231,(R Z7779 u111 111),(R Z701 u110 110)⟩,⟨Z1384,(R Z4901 u12 12),Z1384,Z1384⟩,⟨Z2194,Z5525,Z2194,Z2194⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z6678 u111 111),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3333,(R Z6761 u111 111),(R u1 Z18 1)⟩,⟨(R u71 Z748 71),(R Z4327 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u84 Z1437 84),Z4959,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2253,Z5566,Z2253,Z2253⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3546,(R Z6972 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z917,(R Z4530 u102 102),Z917,Z917⟩,⟨Z1652,Z5196,Z1652,Z1652⟩,⟨(R u121 Z2548 121),Z5678,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z386,Z3763,Z7258,Z386⟩,⟨Z1105,Z4711,Z1105,Z1105⟩,⟨Z1818,Z5325,Z1818,Z1818⟩,⟨(R Z2770 u125 125),Z5791,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z584,(R Z4022 u12 12),Z7605,Z584⟩,⟨(R u57 Z1250 57),(R Z4836 u12 12),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2041,Z5451,Z2041,Z2041⟩,⟨(R u121 Z2961 121),Z6262,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨Z35,Z3384,(R Z6843 u28 28),Z35⟩,⟨Z798,Z4372,Z798,Z798⟩,⟨(R Z1495 u125 125),Z4985,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5601 u102 102),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z3609,(R Z7018 u108 108),(R u7 Z302 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4562 u106 106),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u65 Z1698 65),Z5227,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),(R (R Z5713 u102 102) u106 106),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z436,Z3823,Z7337,Z436⟩,⟨(R u7 Z1135 7),(R Z4772 u12 12),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1851,Z5361,Z1851,Z1851⟩,⟨Z2838,Z5826,Z2838,Z2838⟩⟩,⟨⟨Z635,Z4068,(R Z7692 u28 28),Z635⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z4859 u12 12) u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2078 u102 102),(R Z5470 u106 106),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z3048 121),(R Z6434 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3443,(R Z6880 u108 108),(R u65 Z67 65)⟩,⟨(R u1 Z823 1),(R Z4428 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1555,(R Z5009 u102 102),Z1555,Z1555⟩,⟨Z2423,Z5620,Z2423,Z2423⟩⟩,⟨⟨(R u71 Z322 71),Z3649,Z7090,(R u71 Z322 71)⟩,⟨(R u84 Z1017 84),(R Z4584 u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1734,(R Z5263 u102 102),Z1734,Z1734⟩,⟨Z2665,(R Z5735 u102 102),Z2665,Z2665⟩⟩,⟨⟨Z487,Z3861,(R (R Z7449 u28 28) u108 108),Z487⟩,⟨(R u71 Z1172 71),(R Z4795 u12 12),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1920 u102 102),(R Z5380 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2868 127),Z5958,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u46 Z670 46),Z4191,(R (R Z7750 u28 28) u108 108),(R u46 Z670 46)⟩,⟨Z1361,(R Z4878 u12 12),Z1361,Z1361⟩,⟨(R u121 Z2125 121),Z5495,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3204 126),Z6574,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3500,Z6900,(R (R Z162 u12 12) u20 20)⟩,⟨Z882,Z4478,Z882,Z882⟩,⟨(R u127 Z1597 127),Z5029,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R (R Z2502 u108 108) u110 110) u111 111),(R Z5656 u102 102),(R (R (R Z2502 u108 108) u110 110) u111 111),(R (R (R Z2502 u108 108) u110 110) u111 111)⟩⟩,⟨⟨(R u7 Z339 7),Z3708,(R Z7154 u108 108),(R u7 Z339 7)⟩,⟨Z1064,Z4642,Z1064,Z1064⟩,⟨Z1788,Z5286,Z1788,Z1788⟩,⟨Z2719,(R Z5765 u106 106),Z2719,Z2719⟩⟩,⟨⟨Z526,(R Z3982 u12 12),(R Z7542 u108 108),Z526⟩,⟨Z1217,(R Z4817 u12 12),Z1217,Z1217⟩,⟨(R u7 Z1986 7),Z5425,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z2921 116),Z6038,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z705,Z4244,(R Z7800 u111 111),Z705⟩,⟨Z1391,Z4930,Z1391,Z1391⟩,⟨Z2207,(R Z5534 u102 102),Z2207,Z2207⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6723,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z3305 126),Z6735,(R u1 Z5 1)⟩,⟨(R u7 Z716 7),(R Z4271 u102 102),(R Z7814 u108 108),(R u7 Z716 7)⟩,⟨Z1423,Z4935,Z1423,Z1423⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z5542 u106 106),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩⟩,⟨⟨(R u84 Z181 84),Z3517,Z6919,(R u84 Z181 84)⟩,⟨(R u84 Z891 84),Z4506,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5036,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z5663 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z344 7),Z3729,Z7195,(R u7 Z344 7)⟩,⟨Z1074,Z4659,Z1074,Z1074⟩,⟨Z1796,Z5294,Z1796,Z1796⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5771 u106 106),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z541,(R Z3990 u12 12),(R Z7574 u108 108),Z541⟩,⟨Z1224,(R Z4823 u12 12),Z1224,Z1224⟩,⟨(R u7 Z1995 7),Z5434,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z6118,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3352,Z6799,(R u65 Z23 65)⟩,⟨(R Z780 u12 12),Z4338,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1447,(R Z4968 u102 102),Z1447,Z1447⟩,⟨(R Z2266 u12 12),Z5581,(R Z2266 u12 12),(R Z2266 u12 12)⟩⟩,⟨⟨Z269,Z3564,(R Z6992 u28 28),Z269⟩,⟨(R Z942 u20 20),(R Z4539 u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1657,Z5206,Z1657,Z1657⟩,⟨Z2570,Z5687,Z2570,Z2570⟩⟩,⟨⟨(R u1 Z398 1),Z3783,Z7273,(R u1 Z398 1)⟩,⟨Z1114,(R Z4739 u12 12),Z1114,Z1114⟩,⟨Z1825,(R Z5341 u102 102),Z1825,Z1825⟩,⟨(R u126 Z2809 126),Z5798,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4032 u12 12),(R Z7639 u108 108),(R Z597 u108 108)⟩,⟨(R u121 Z1271 121),(R Z4844 u12 12),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2052,(R Z5458 u102 102),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6322,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3412,Z6856,(R u1 Z40 1)⟩,⟨Z803,Z4386,Z803,Z803⟩,⟨(R u126 Z1533 126),Z4994,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5606 u102 102),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨(R u7 Z309 7),Z3617,(R Z7027 u108 108),(R u7 Z309 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4568 u106 106),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1706,Z5239,Z1706,Z1706⟩,⟨(R u116 Z2645 116),(R Z5720 u102 102),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z459,Z3828,Z7370,Z459⟩,⟨(R u7 Z1145 7),(R Z4779 u12 12),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u116 Z1863 116),(R Z5368 u102 102),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2851 u63 63),Z5841,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z649,(R Z4081 u106 106),Z7713,Z649⟩,⟨Z1328,(R (R Z4864 u12 12) u106 106),Z1328,Z1328⟩,⟨Z2083,Z5478,Z2083,Z2083⟩,⟨(R u121 Z3059 121),(R Z6518 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨Z87,Z3469,Z6888,Z87⟩,⟨(R u65 Z847 65),Z4435,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1580,(R Z5015 u106 106),Z1580,Z1580⟩,⟨Z2454,Z5629,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z328 71),Z3665,Z7107,(R u71 Z328 71)⟩,⟨Z1041,Z4610,Z1041,Z1041⟩,⟨Z1754,(R Z5269 u106 106),Z1754,Z1754⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z5750 u102 102),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R Z492 u106 106),Z3868,(R Z7479 u108 108),(R Z492 u106 106)⟩,⟨Z1191,(R (R Z4803 u12 12) u106 106),Z1191,Z1191⟩,⟨(R u46 Z1926 46),Z5390,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z5978,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z684,(R Z4211 u102 102),(R (R Z7759 u28 28) u108 108),Z684⟩,⟨Z1370,(R Z4886 u12 12),Z1370,Z1370⟩,⟨(R u46 Z2143 46),Z5504,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u127 Z3244 127),(R Z6618 u111 111),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3319,Z6743,(R u1 Z11 1)⟩,⟨(R u7 Z723 7),Z4278,(R Z7829 u108 108),(R u7 Z723 7)⟩,⟨(R u84 Z1429 84),Z4945,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2241 u111 111),(R Z5546 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z189,Z3524,Z6925,Z189⟩,⟨(R u84 Z903 84),(R (R Z4516 u102 102) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1635,Z5042,Z1635,Z1635⟩,⟨(R u57 Z2524 57),(R Z5667 u106 106),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z364 71),Z3750,Z7227,(R u71 Z364 71)⟩,⟨Z1079,Z4667,Z1079,Z1079⟩,⟨Z1805,Z5301,Z1805,Z1805⟩,⟨Z2755,(R Z5777 u106 106),Z2755,Z2755⟩⟩,⟨⟨Z573,(R Z4002 u12 12),(R Z7590 u28 28),Z573⟩,⟨Z1228,(R (R Z4828 u12 12) u106 106),Z1228,Z1228⟩,⟨(R u71 Z2010 71),Z5439,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2949 121),(R Z6194 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3359,(R Z6814 u108 108),(R u65 Z28 65)⟩,⟨Z787,Z4347,Z787,Z787⟩,⟨(R (R Z1472 u30 30) u61 61),Z4973,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2302 46),Z5589,(R u46 Z2302 46),(R u46 Z2302 46)⟩⟩,⟨⟨Z287,Z3572,(R Z6996 u28 28),Z287⟩,⟨(R u84 Z948 84),(R Z4546 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u1 Z1666 1),Z5213,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5696,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z421 65),Z3789,Z7295,(R u65 Z421 65)⟩,⟨Z1124,(R Z4745 u12 12),Z1124,Z1124⟩,⟨Z1833,Z5345,Z1833,Z1833⟩,⟨Z2825,Z5811,Z2825,Z2825⟩⟩,⟨⟨Z620,(R Z4039 u12 12),(R (R Z7648 u28 28) u108 108),Z620⟩,⟨(R u121 Z1279 121),(R (R Z4851 u12 12) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2061,(R Z5462 u102 102),Z2061,Z2061⟩,⟨(R u57 Z3021 57),(R Z6362 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3422,Z6864,(R u1 Z44 1)⟩,⟨Z807,Z4407,Z807,Z807⟩,⟨(R u126 Z1541 126),(R (R Z5002 u102 102) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5611 u106 106),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z3633,Z7059,(R u7 Z315 7)⟩,⟨(R u84 Z1010 84),(R Z4574 u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1718,Z5249,Z1718,Z1718⟩,⟨Z2651,(R Z5727 u102 102),Z2651,Z2651⟩⟩,⟨⟨Z465,Z3833,(R Z7413 u28 28),Z465⟩,⟨(R u71 Z1158 71),(R (R Z4788 u12 12) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1894,(R Z5373 u106 106),Z1894,Z1894⟩,⟨Z2855,Z5850,Z2855,Z2855⟩⟩,⟨⟨Z654,Z4086,(R Z7735 u28 28),Z654⟩,⟨Z1338,(R Z4869 u12 12),Z1338,Z1338⟩,⟨(R u57 Z2097 57),Z5484,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6542 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3475,Z6892,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z854 65),Z4464,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u127 Z1586 127),(R Z5019 u106 106),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u46 Z2465 46),Z5636,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u71 Z332 71),Z3690,(R Z7130 u28 28),(R u71 Z332 71)⟩,⟨Z1051,Z4625,Z1051,Z1051⟩,⟨(R Z1762 u106 106),(R Z5273 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5756 u106 106),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R Z515 u12 12),Z3927,(R Z7508 u108 108),(R Z515 u12 12)⟩,⟨(R Z1203 u20 20),(R Z4808 u12 12),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z1933 46),Z5395,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2907,Z5998,Z2907,Z2907⟩⟩,⟨⟨Z692,Z4222,(R (R Z7767 u28 28) u111 111),Z692⟩,⟨Z1376,(R Z4892 u12 12),Z1376,Z1376⟩,⟨(R u46 Z2154 46),(R Z5521 u102 102),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z6642 u111 111),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3326,Z6756,(R u1 Z15 1)⟩,⟨(R u71 Z739 71),Z4308,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1433,(R Z4956 u106 106),Z1433,Z1433⟩,⟨Z2247,Z5560,Z2247,Z2247⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3531,(R Z6955 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z908,(R Z4526 u102 102),Z908,Z908⟩,⟨Z1642,Z5051,Z1642,Z1642⟩,⟨(R u121 Z2542 121),Z5672,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3756,(R (R Z7253 u28 28) u108 108),(R u71 Z368 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4686,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1815,(R Z5317 u106 106),Z1815,Z1815⟩,⟨(R Z2766 u125 125),(R Z5784 u106 106),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z578,(R (R Z4012 u12 12) u106 106),(R (R Z7594 u28 28) u111 111),Z578⟩,⟨(R u57 Z1242 57),(R Z4832 u12 12),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2022 71),Z5446,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),Z6242,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3376,(R Z6835 u108 108),(R u65 Z32 65)⟩,⟨Z794,Z4359,Z794,Z794⟩,⟨Z1485,Z4982,Z1485,Z1485⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R Z5598 u102 102) u106 106),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R Z296 u102 102),Z3589,Z7009,(R Z296 u102 102)⟩,⟨(R u84 Z997 84),(R Z4556 u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1692 65),Z5220,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R (R Z5710 u102 102) u106 106),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z428 65),Z3806,Z7312,(R u65 Z428 65)⟩,⟨Z1128,(R Z4749 u12 12),Z1128,Z1128⟩,⟨(R u116 Z1847 116),Z5355,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2831,Z5820,Z2831,Z2831⟩⟩,⟨⟨Z629,Z4060,(R Z7663 u108 108),Z629⟩,⟨Z1296,(R (R Z4855 u12 12) u102 102),Z1296,Z1296⟩,⟨Z2074,(R Z5467 u106 106),Z2074,Z2074⟩,⟨(R u57 Z3034 57),(R Z6410 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3428,(R Z6874 u108 108),(R u65 Z64 65)⟩,⟨Z811,Z4416,Z811,Z811⟩,⟨(R u126 Z1546 126),(R Z5006 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2402,(R Z5615 u106 106),Z2402,Z2402⟩⟩,⟨⟨(R u71 Z319 71),Z3644,Z7083,(R u71 Z319 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4580 u106 106),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1726,(R Z5259 u102 102),Z1726,Z1726⟩,⟨Z2657,(R Z5732 u102 102),Z2657,Z2657⟩⟩,⟨⟨Z478,Z3858,(R Z7444 u28 28),Z478⟩,⟨(R u71 Z1167 71),(R Z4792 u12 12),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1911,(R Z5377 u106 106),Z1911,Z1911⟩,⟨(R u127 Z2862 127),Z5864,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z663,Z4096,(R Z7743 u28 28),Z663⟩,⟨Z1352,(R Z4873 u12 12),Z1352,Z1352⟩,⟨Z2105,Z5490,Z2105,Z2105⟩,⟨(R u126 Z3200 126),(R (R Z6558 u28 28) u111 111),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3493,Z6896,(R u71 (R u65 Z126 65) 71)⟩,⟨Z869,(R Z4474 u106 106),Z869,Z869⟩,⟨(R u127 Z1592 127),Z5024,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2479 u64 64),(R (R Z5653 u102 102) u106 106),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z3699,Z7147,(R u7 Z336 7)⟩,⟨Z1058,Z4635,Z1058,Z1058⟩,⟨Z1771,Z5278,Z1771,Z1771⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z5762 u106 106),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z522,Z3967,(R (R Z7527 u28 28) u108 108),Z522⟩,⟨Z1212,(R Z4813 u12 12),Z1212,Z1212⟩,⟨Z1977,(R Z5420 u102 102),Z1977,Z1977⟩,⟨Z2914,(R Z6018 u111 111),Z2914,Z2914⟩⟩,⟨⟨(R Z702 u110 110),Z4236,(R (R Z7791 u108 108) u111 111),(R Z702 u110 110)⟩,⟨Z1388,(R Z4926 u102 102),Z1388,Z1388⟩,⟨Z2196,Z5529,Z2196,Z2196⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z6690 u108 108) u111 111),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3335,(R Z6775 u108 108),(R u65 Z19 65)⟩,⟨(R Z754 u111 111),(R Z4328 u102 102),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u84 Z1438 84),Z4960,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2254,Z5567,Z2254,Z2254⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3547,Z6976,(R u71 (R u65 Z232 65) 71)⟩,⟨Z935,(R Z4531 u102 102),Z935,Z935⟩,⟨Z1653,(R Z5197 u102 102),Z1653,Z1653⟩,⟨(R u121 Z2550 121),Z5680,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z387,Z3775,(R Z7261 u108 108),Z387⟩,⟨Z1107,Z4712,Z1107,Z1107⟩,⟨Z1819,Z5327,Z1819,Z1819⟩,⟨(R Z2771 u125 125),Z5792,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z593,(R Z4026 u12 12),(R Z7608 u108 108),Z593⟩,⟨(R u57 Z1251 57),(R (R Z4838 u12 12) u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2042,Z5452,Z2042,Z2042⟩,⟨(R u121 Z2962 121),Z6266,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,(R (R Z6844 u28 28) u108 108),(R u1 Z36 1)⟩,⟨Z799,(R Z4379 u102 102),Z799,Z799⟩,⟨(R Z1496 u125 125),Z4988,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z5602 u102 102),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z3613,(R Z7019 u111 111),(R u7 Z304 7)⟩,⟨(R u84 Z1001 84),(R Z4563 u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1700 65),Z5228,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2637 u52 52),(R (R Z5714 u102 102) u106 106),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z440,Z3824,(R Z7353 u28 28),Z440⟩,⟨(R u7 Z1137 7),(R (R Z4774 u12 12) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u116 Z1854 116),(R (R Z5363 u102 102) u106 106),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2847 u63 63),Z5828,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z641,Z4072,(R (R Z7693 u28 28) u108 108),Z641⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z4860 u12 12) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2079 u102 102),(R Z5471 u106 106),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6454 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3445,Z6884,(R u65 Z68 65)⟩,⟨(R u1 Z827 1),(R Z4430 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1558,(R Z5010 u102 102),Z1558,Z1558⟩,⟨(R Z2424 u63 63),Z5622,(R Z2424 u63 63),(R Z2424 u63 63)⟩⟩,⟨⟨(R u71 Z324 71),Z3651,(R Z7097 u28 28),(R u71 Z324 71)⟩,⟨Z1023,Z4591,Z1023,Z1023⟩,⟨Z1735,(R Z5264 u102 102),Z1735,Z1735⟩,⟨(R u116 Z2693 116),(R Z5736 u102 102),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R Z488 u106 106),Z3862,(R (R Z7450 u28 28) u111 111),(R Z488 u106 106)⟩,⟨(R u71 Z1174 71),(R Z4796 u12 12),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1921 u102 102),Z5382,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u127 Z2869 127),Z5962,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z679,Z4192,(R (R Z7751 u28 28) u111 111),Z679⟩,⟨(R Z1363 u28 28),(R Z4879 u12 12),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2126 121),Z5496,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),(R Z6586 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3501,Z6903,(R Z163 u12 12)⟩,⟨Z884,Z4483,Z884,Z884⟩,⟨(R u127 Z1598 127),Z5030,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u111 111),(R Z5657 u102 102),(R (R (R Z2503 u108 108) u110 110) u111 111),(R (R (R Z2503 u108 108) u110 110) u111 111)⟩⟩,⟨⟨(R u7 Z340 7),Z3716,Z7158,(R u7 Z340 7)⟩,⟨Z1067,Z4644,Z1067,Z1067⟩,⟨Z1789,Z5288,Z1789,Z1789⟩,⟨Z2735,(R Z5766 u106 106),Z2735,Z2735⟩⟩,⟨⟨Z529,(R Z3983 u12 12),Z7547,Z529⟩,⟨(R u84 Z1219 84),(R Z4818 u12 12),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1987 7),Z5427,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2923 116),Z6042,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z707 7),Z4246,Z7802,(R u7 Z707 7)⟩,⟨Z1392,Z4931,Z1392,Z1392⟩,⟨Z2213,(R Z5535 u102 102),Z2213,Z2213⟩,⟨(R u126 Z3301 126),Z6724,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u126 Z3306 126),(R Z6738 u28 28),(R u1 Z6 1)⟩,⟨(R u7 Z719 7),(R Z4274 u106 106),(R Z7823 u108 108),(R u7 Z719 7)⟩,⟨(R u84 Z1425 84),Z4940,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z5543 u106 106),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩⟩,⟨⟨(R u84 Z184 84),Z3519,Z6920,(R u84 Z184 84)⟩,⟨(R u84 Z892 84),(R (R Z4513 u102 102) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5037,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R Z5664 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z361 71),Z3732,Z7203,(R u71 Z361 71)⟩,⟨Z1075,Z4664,Z1075,Z1075⟩,⟨Z1799,Z5295,Z1799,Z1799⟩,⟨(R Z2745 u61 61),(R Z5772 u106 106),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z543,(R Z3994 u12 12),(R Z7578 u28 28),Z543⟩,⟨(R u84 Z1225 84),(R Z4824 u12 12),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1996 7),Z5435,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z6126,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3353,(R Z6802 u108 108),(R u65 Z25 65)⟩,⟨Z782,Z4339,Z782,Z782⟩,⟨Z1461,(R Z4969 u106 106),Z1461,Z1461⟩,⟨(R Z2267 u12 12),Z5582,(R Z2267 u12 12),(R Z2267 u12 12)⟩⟩,⟨⟨Z270,Z3566,(R Z6993 u28 28),Z270⟩,⟨Z943,(R Z4542 u102 102),Z943,Z943⟩,⟨Z1658,Z5210,Z1658,Z1658⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5689,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z405 1),Z3784,(R Z7274 u108 108),(R u1 Z405 1)⟩,⟨Z1116,(R (R Z4740 u12 12) u102 102),Z1116,Z1116⟩,⟨Z1827,(R Z5342 u106 106),Z1827,Z1827⟩,⟨(R u126 Z2813 126),Z5799,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4034 u12 12),(R Z7643 u28 28),(R Z598 u108 108)⟩,⟨(R u121 Z1274 121),(R Z4847 u12 12),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2053,(R Z5459 u102 102),Z2053,Z2053⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6330,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3413,Z6858,(R u1 Z41 1)⟩,⟨Z804,Z4392,Z804,Z804⟩,⟨(R u126 Z1535 126),Z4995,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5608 u106 106),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩⟩,⟨⟨(R u7 Z310 7),Z3619,Z7046,(R u7 Z310 7)⟩,⟨(R u84 Z1007 84),(R Z4570 u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1712,Z5240,Z1712,Z1712⟩,⟨(R u116 Z2646 116),(R Z5722 u102 102),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z460,Z3829,(R Z7373 u108 108),Z460⟩,⟨(R u7 Z1146 7),(R Z4781 u12 12),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1866 u108 108),(R Z5369 u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2852,Z5845,Z2852,Z2852⟩⟩,⟨⟨Z651,(R Z4082 u106 106),(R Z7714 u108 108),Z651⟩,⟨Z1331,(R (R Z4865 u12 12) u106 106),Z1331,Z1331⟩,⟨(R u57 Z2086 57),Z5481,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3060 121),Z6530,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨Z88,Z3470,Z6889,Z88⟩,⟨(R u65 Z849 65),Z4440,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1581,(R Z5016 u106 106),Z1581,Z1581⟩,⟨Z2459,Z5632,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z329 71),Z3666,Z7121,(R u71 Z329 71)⟩,⟨Z1044,Z4614,Z1044,Z1044⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5270 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z5753 u106 106),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z493,Z3875,(R Z7491 u28 28),Z493⟩,⟨Z1197,(R Z4804 u12 12),Z1197,Z1197⟩,⟨Z1928,Z5392,Z1928,Z1928⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z5986,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z686,(R Z4214 u106 106),(R Z7762 u28 28),Z686⟩,⟨Z1372,(R Z4887 u12 12),Z1372,Z1372⟩,⟨(R u46 Z2147 46),(R Z5510 u102 102),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u127 Z3246 127),Z6626,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3321,(R Z6744 u108 108),(R u1 Z12 1)⟩,⟨(R u7 Z725 7),Z4291,Z7836,(R u7 Z725 7)⟩,⟨Z1430,Z4946,Z1430,Z1430⟩,⟨Z2243,(R Z5548 u106 106),Z2243,Z2243⟩⟩,⟨⟨Z194,Z3527,Z6934,Z194⟩,⟨(R u84 Z904 84),(R Z4523 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1637,Z5043,Z1637,Z1637⟩,⟨(R u121 Z2535 121),(R Z5668 u106 106),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3752,(R Z7248 u28 28),(R u71 Z365 71)⟩,⟨Z1082,Z4668,Z1082,Z1082⟩,⟨Z1808,Z5303,Z1808,Z1808⟩,⟨Z2757,(R Z5779 u106 106),Z2757,Z2757⟩⟩,⟨⟨Z574,(R (R Z4005 u12 12) u102 102),(R Z7591 u28 28),Z574⟩,⟨Z1232,(R Z4829 u12 12),Z1232,Z1232⟩,⟨(R u71 Z2013 71),Z5440,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2951 121),Z6206,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3372,(R Z6825 u108 108),(R u65 Z29 65)⟩,⟨Z788,Z4350,Z788,Z788⟩,⟨Z1475,Z4976,Z1475,Z1475⟩,⟨(R u46 Z2304 46),Z5590,(R u46 Z2304 46),(R u46 Z2304 46)⟩⟩,⟨⟨Z290,Z3574,(R (R Z6997 u28 28) u108 108),Z290⟩,⟨(R u84 Z950 84),(R Z4547 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u1 Z1668 1),Z5214,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2598 116),Z5705,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u65 Z422 65),Z3801,(R Z7297 u28 28),(R u65 Z422 65)⟩,⟨Z1125,(R Z4746 u12 12),Z1125,Z1125⟩,⟨Z1836,Z5350,Z1836,Z1836⟩,⟨Z2826,Z5817,Z2826,Z2826⟩⟩,⟨⟨Z621,(R Z4042 u12 12),(R (R Z7649 u28 28) u111 111),Z621⟩,⟨(R u121 Z1280 121),(R (R Z4852 u12 12) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2062,(R Z5464 u106 106),Z2062,Z2062⟩,⟨(R u57 Z3022 57),Z6370,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3424,(R Z6865 u108 108),(R u1 Z45 1)⟩,⟨Z808,Z4411,Z808,Z808⟩,⟨(R u126 Z1542 126),(R Z5003 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5612 u106 106),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z3635,Z7070,(R u7 Z316 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4575 u106 106),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1720,Z5250,Z1720,Z1720⟩,⟨Z2652,(R Z5728 u102 102),Z2652,Z2652⟩⟩,⟨⟨Z469,Z3835,Z7416,Z469⟩,⟨(R u71 Z1161 71),(R (R Z4789 u12 12) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1897,(R Z5374 u106 106),Z1897,Z1897⟩,⟨(R u127 Z2856 127),Z5855,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u46 Z656 46),Z4091,(R (R Z7737 u28 28) u108 108),(R u46 Z656 46)⟩,⟨Z1339,(R Z4870 u12 12),Z1339,Z1339⟩,⟨(R u57 Z2099 57),Z5485,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6546 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3488,Z6893,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z856 65),(R Z4470 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u127 Z1588 127),Z5021,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u46 Z2467 46),Z5640,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u71 Z333 71),Z3691,(R (R Z7133 u28 28) u108 108),(R u71 Z333 71)⟩,⟨Z1053,Z4627,Z1053,Z1053⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5274 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z5758 u106 106),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R Z517 u12 12),(R Z3931 u102 102),(R Z7518 u108 108),(R Z517 u12 12)⟩,⟨(R Z1205 u20 20),(R Z4809 u12 12),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 Z1935 46),Z5401,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2908,Z6002,Z2908,Z2908⟩⟩,⟨⟨Z695,Z4223,Z7769,Z695⟩,⟨Z1377,(R Z4896 u12 12),Z1377,Z1377⟩,⟨(R Z2160 u58 58),(R Z5522 u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z6654,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3327,Z6757,(R u1 Z16 1)⟩,⟨(R u71 Z742 71),Z4316,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u84 Z1434 84),Z4957,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2248,Z5563,Z2248,Z2248⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3534,(R Z6961 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z910,(R Z4527 u102 102),Z910,Z910⟩,⟨Z1644,Z5052,Z1644,Z1644⟩,⟨(R u121 Z2544 121),Z5673,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z369 71),Z3757,(R (R Z7254 u28 28) u111 111),(R u71 Z369 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4688,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1816,Z5319,Z1816,Z1816⟩,⟨(R Z2767 u125 125),(R Z5786 u106 106),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z580,(R Z4014 u12 12),(R Z7596 u28 28),Z580⟩,⟨(R u57 Z1245 57),(R Z4833 u12 12),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2030,Z5447,Z2030,Z2030⟩,⟨(R u121 Z2956 121),Z6250,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3380,(R Z6840 u28 28),(R u65 Z33 65)⟩,⟨Z796,Z4362,Z796,Z796⟩,⟨Z1487,Z4983,Z1487,Z1487⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z5599 u102 102),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R Z297 u102 102),Z3591,(R Z7012 u108 108),(R Z297 u102 102)⟩,⟨(R u84 Z998 84),(R Z4559 u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1694 65),(R Z5224 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R (R Z5711 u102 102) u106 106),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z430 65),Z3818,(R Z7322 u28 28),(R u65 Z430 65)⟩,⟨Z1129,(R Z4768 u12 12),Z1129,Z1129⟩,⟨Z1848,Z5356,Z1848,Z1848⟩,⟨Z2832,Z5821,Z2832,Z2832⟩⟩,⟨⟨Z631,Z4062,(R Z7669 u108 108),Z631⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z4856 u12 12) u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2076,(R Z5468 u106 106),Z2076,Z2076⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6418,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3430,(R Z6875 u111 111),(R u65 Z65 65)⟩,⟨(R u1 Z814 1),(R Z4426 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1553,(R Z5007 u102 102),Z1553,Z1553⟩,⟨Z2412,Z5617,Z2412,Z2412⟩⟩,⟨⟨(R u71 Z320 71),Z3645,Z7084,(R u71 Z320 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4582 u106 106),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1729,(R Z5260 u102 102),Z1729,Z1729⟩,⟨Z2658,(R Z5733 u102 102),Z2658,Z2658⟩⟩,⟨⟨Z480,Z3859,(R Z7446 u28 28),Z480⟩,⟨(R u71 Z1169 71),(R Z4793 u12 12),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1914,(R Z5378 u106 106),Z1914,Z1914⟩,⟨(R u127 Z2865 127),Z5869,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u46 Z665 46),Z4114,(R (R Z7744 u28 28) u108 108),(R u46 Z665 46)⟩,⟨Z1355,(R Z4874 u12 12),Z1355,Z1355⟩,⟨(R u121 Z2121 121),Z5491,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3201 126),(R Z6566 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3495,(R Z6897 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z873,(R Z4475 u106 106),Z873,Z873⟩,⟨(R u127 Z1594 127),Z5026,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2500,(R Z5654 u102 102),Z2500,Z2500⟩⟩,⟨⟨(R u7 Z337 7),Z3703,(R Z7148 u108 108),(R u7 Z337 7)⟩,⟨Z1060,Z4639,Z1060,Z1060⟩,⟨Z1773,Z5283,Z1773,Z1773⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z5763 u106 106),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z523,(R Z3974 u12 12),(R Z7530 u28 28),Z523⟩,⟨(R u84 Z1213 84),(R (R Z4815 u12 12) u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1981 7),(R Z5421 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2916 116),Z6026,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R Z703 u110 110),Z4239,Z7798,(R Z703 u110 110)⟩,⟨Z1389,(R Z4927 u106 106),Z1389,Z1389⟩,⟨Z2198,(R (R Z5532 u102 102) u106 106),Z2198,Z2198⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z6698 u108 108),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,Z6788,(R u65 Z20 65)⟩,⟨Z758,(R Z4330 u106 106),Z758,Z758⟩,⟨Z1439,Z4961,Z1439,Z1439⟩,⟨Z2256,Z5569,Z2256,Z2256⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3548,(R Z6978 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z938 u20 20),(R Z4534 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1654,(R Z5198 u106 106),Z1654,Z1654⟩,⟨(R u121 Z2551 121),Z5682,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3776,(R Z7262 u111 111),(R u1 Z389 1)⟩,⟨Z1108,Z4714,Z1108,Z1108⟩,⟨Z1820,(R Z5329 u102 102),Z1820,Z1820⟩,⟨(R u126 Z2800 126),Z5794,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4027 u12 12),Z7613,(R Z594 u108 108)⟩,⟨(R u121 Z1265 121),(R (R Z4839 u12 12) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2044,(R (R Z5454 u102 102) u106 106),Z2044,Z2044⟩,⟨(R u121 Z2963 121),Z6270,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3386,(R (R Z6845 u28 28) u111 111),(R u1 Z37 1)⟩,⟨Z800,(R Z4382 u106 106),Z800,Z800⟩,⟨(R Z1497 u125 125),Z4989,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5603 u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩⟩,⟨⟨(R u7 Z305 7),Z3614,(R Z7023 u108 108),(R u7 Z305 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4564 u106 106),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u65 Z1701 65),Z5233,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2640 116),(R (R Z5715 u102 102) u106 106),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z446,Z3825,(R (R Z7358 u28 28) u108 108),Z446⟩,⟨(R u7 Z1139 7),(R Z4775 u12 12),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u116 Z1856 116),(R Z5365 u102 102),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2848,Z5832,Z2848,Z2848⟩⟩,⟨⟨Z644,Z4074,(R Z7696 u28 28),Z644⟩,⟨Z1317,(R (R Z4861 u12 12) u106 106),Z1317,Z1317⟩,⟨(R Z2080 u102 102),Z5473,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z6494 u28 28),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3446,Z6885,(R u65 Z69 65)⟩,⟨(R u65 Z840 65),(R Z4431 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1559,(R Z5012 u106 106),Z1559,Z1559⟩,⟨(R Z2425 u63 63),Z5626,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 Z325 71),Z3656,Z7100,(R u71 Z325 71)⟩,⟨Z1030,Z4594,Z1030,Z1030⟩,⟨Z1736,(R Z5265 u102 102),Z1736,Z1736⟩,⟨(R u116 Z2694 116),(R Z5741 u102 102),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z489 u106 106),Z3863,Z7454,(R Z489 u106 106)⟩,⟨(R u71 Z1175 71),(R Z4797 u12 12),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1922 u102 102),Z5383,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2874,Z5966,Z2874,Z2874⟩⟩,⟨⟨Z680,Z4195,(R Z7753 u28 28),Z680⟩,⟨(R Z1364 u28 28),(R Z4883 u12 12),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2128 121),Z5497,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3208 126),Z6602,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3503,Z6905,(R Z164 u20 20)⟩,⟨(R Z885 u20 20),Z4485,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1600,Z5031,Z1600,Z1600⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z5658 u102 102),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩⟩,⟨⟨(R u7 Z341 7),Z3725,(R Z7163 u108 108),(R u7 Z341 7)⟩,⟨Z1070,Z4650,Z1070,Z1070⟩,⟨Z1790,Z5289,Z1790,Z1790⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5768 u106 106),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z535,(R Z3984 u12 12),(R Z7548 u108 108),Z535⟩,⟨(R u84 Z1220 84),(R Z4819 u12 12),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1990 7),Z5431,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2924,(R Z6062 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R u7 Z710 7),Z4248,(R Z7804 u108 108),(R u7 Z710 7)⟩,⟨Z1393,Z4932,Z1393,Z1393⟩,⟨Z2230,(R Z5537 u102 102),Z2230,Z2230⟩,⟨(R u126 Z3302 126),(R Z6727 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37690 ok37690)
