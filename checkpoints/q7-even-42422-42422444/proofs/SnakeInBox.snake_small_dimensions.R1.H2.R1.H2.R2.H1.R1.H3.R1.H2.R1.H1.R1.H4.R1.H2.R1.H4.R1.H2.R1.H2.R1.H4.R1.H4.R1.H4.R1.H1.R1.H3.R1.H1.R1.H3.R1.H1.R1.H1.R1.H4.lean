import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s37618 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14227767307) (lf 7010501419716539875348) (lf 90117)) (node (lf 1351106279510458404) (lf 864776897476165660) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119860459299010) (lf 981884782781349942) (lf 119860459299010) (lf 119860459299010)) (node (lf 16175194349) (lf 138004682096672) (lf 16175194349) (lf 16175194349))) (node (node (lf 81000833945388945089052676) (lf 8456585227) (lf 882790193923620890) (lf 81000833945388945089052676)) (node (lf 1387137825643986964) (lf 105560230330408) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510330671253) (lf 981890280339488832) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941725) (lf 138003205652568) (lf 1941725) (lf 1941725))) (node (node (lf 14362787991) (lf 109963377180726) (lf 882795693897973796) (lf 14362787991)) (node (lf 102816351084699) (lf 7379562415175108132908) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853205) (lf 963886876946251860) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 7010510420318724866056) (lf 3260711) (lf 3260711))) (node (node (lf 55528357437477) (lf 131955757547606) (lf 882806689014251576) (lf 55528357437477)) (node (lf 117111478853765) (lf 8486421107193269551156) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805726941383) (lf 1130514566271811592) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424597) (lf 7453178237092054122508) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597587) (lf 98959536488459) (lf 7010591491709087449108) (lf 1597587)) (node (lf 1062946280693907620) (lf 981870487788011548) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121509793849485) (lf 7527172404258653405242) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056439) (lf 1130514568285077542) (lf 2056439) (lf 2056439))) (node (node (lf 9961593097067841011718) (lf 10469851164) (lf 828752495148040224) (lf 9961593097067841011718)) (node (lf 93696104730989123407855654) (lf 1117004865827602472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 918844283602698312) (lf 135804250415303) (lf 135804250415303)) (node (lf 3219847) (lf 5534689829625983565832) (lf 3219847) (lf 3219847))) (node (node (lf 119857237680274) (lf 125356808634426) (lf 8191183122324250886182) (lf 119857237680274)) (node (lf 12953575611) (lf 7896161321232462676012) (lf 12953575611) (lf 12953575611)) (node (lf 12913288357382577569822) (lf 8855419057754612645974) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178801) (lf 7010591485112017682440) (lf 3178801) (lf 3178801))) (node (node (lf 1026919682631049348) (lf 136354877866086) (lf 909831585313407038) (lf 1026919682631049348)) (node (lf 56630687899719) (lf 981883683269722164) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243881) (lf 1130514566540247052) (lf 62129454243881) (lf 62129454243881)) (node (lf 3318163) (lf 6494001588452941152268) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 1026919677798285323) (lf 8191327227616722354196) (lf 10000375941)) (node (lf 35737416605737) (lf 981879282806915112) (lf 35737416605737) (lf 35737416605737)) (node (lf 1679561) (lf 1026922978078392378) (lf 1679561) (lf 1679561)) (node (lf 8523817079) (lf 1130511270421233712) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 868392) (lf 107759119400992) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 119855223881768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882121) (lf 8855473093253559795784) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293453) (lf 7010438362724686807048) (lf 3293453) (lf 3293453))) (node (node (lf 990878240020267148) (lf 12885934144) (lf 1071947978162110502) (lf 990878240020267148)) (node (lf 12953518256) (lf 1026915281496997932) (lf 12953518256) (lf 12953518256)) (node (lf 15504007363) (lf 119855224012890) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 8781541966586139164680) (lf 3391803) (lf 3391803))) (node (node (lf 57727649128487) (lf 85769020833820) (lf 1071965570348154950) (lf 57727649128487)) (node (lf 48933166964805) (lf 8486340043499488362550) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076604459) (lf 137998775877654) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441003) (lf 8191237151226128269324) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9740205152082650513412) (lf 1080976068271767563) (lf 7453250300183650320406) (lf 9740205152082650513412)) (node (lf 3959857203) (lf 900819985864507432) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 8043699256020504772672) (lf 14430134419) (lf 14430134419)) (node (lf 1117028512710705334) (lf 138001460822078) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 810733704834072708) (lf 136350985551916) (lf 6789194542823244169252) (lf 810733704834072708)) (node (lf 136901614297269) (lf 6715425585324827770924) (lf 136901614297269) (lf 136901614297269)) (node (lf 1117012018962530504) (lf 963882478899740748) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3195163) (lf 882780298318970888) (lf 3195163) (lf 3195163))) (node (node (lf 1297071879269613584) (lf 13691076684) (lf 7969822198936891752496) (lf 1297071879269613584)) (node (lf 46734412128323) (lf 9150404814656219037748) (lf 46734412128323) (lf 46734412128323)) (node (lf 1099008066820260036) (lf 131949851967594) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3227975) (lf 7231790286609372577804) (lf 3227975) (lf 3227975))) (node (node (lf 58827831877675) (lf 9150395794262824747036) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490512009) (lf 7822338321638029361206) (lf 13490512009) (lf 13490512009)) (node (lf 62129856929871) (lf 1130507970409906202) (lf 62129856929871) (lf 62129856929871)) (node (lf 3375481) (lf 6789095454835348815892) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155655) (lf 15301640203) (lf 7969732111551181389844) (lf 155655)) (node (lf 1351106279510409228) (lf 8043681221830785957916) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14631395522) (lf 1116992771199942710) (lf 14631395522) (lf 14631395522)) (node (lf 974947) (lf 1130511269615927332) (lf 974947) (lf 974947))) (node (node (lf 112711552835717) (lf 10469310492) (lf 7231862351899992031258) (lf 112711552835717)) (node (lf 99517816152213) (lf 954873077803057192) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 8855473088855513284672) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523604031) (lf 138004682096744) (lf 8523604031) (lf 8523604031))) (node (node (lf 50029725442067) (lf 119858981978166) (lf 6789167522324991524902) (lf 50029725442067)) (node (lf 9224227823600260169882) (lf 864785694911365164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810637) (lf 1026937270387376212) (lf 1810637) (lf 1810637)) (node (lf 3457321) (lf 747672311913824264) (lf 3457321) (lf 3457321))) (node (node (lf 99517413499043) (lf 126458467762266) (lf 8781541992974418231352) (lf 99517413499043)) (node (lf 125907840311429) (lf 8043735278220454035508) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846534) (lf 1130534357481406472) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359063) (lf 747674506507845644) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 126450682626059) (lf 828743702276407316) (lf 872488965)) (node (lf 1450155) (lf 1035913683316555804) (lf 1450155) (lf 1450155)) (node (lf 13758931085) (lf 900822188511789114) (lf 13758931085) (lf 13758931085)) (node (lf 2056419) (lf 1130534359494672422) (lf 2056419) (lf 2056419))) (node (node (lf 2214731785) (lf 11543085096) (lf 828753594659684384) (lf 2214731785)) (node (lf 101717107957927) (lf 1026937269984591912) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 954873079279550536) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 6124985639985762959368) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 136351925076026) (lf 855775195645329446) (lf 1286173)) (node (lf 1581121) (lf 8855392013067104190508) (lf 1581121) (lf 1581121)) (node (lf 14967062742) (lf 1026938371241181270) (lf 14967062742) (lf 14967062742)) (node (lf 3309873) (lf 828737105206640648) (lf 3309873) (lf 3309873))) (node (node (lf 10847144904496058220550) (lf 1032298) (lf 7969885260326791331908) (lf 10847144904496058220550)) (node (lf 98531217821735768226848774) (lf 1035926877456089140) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642341) (lf 1130485979774369812) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424613) (lf 7453250294686092181516) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221666949) (lf 98964502642699) (lf 6789095455934860443670) (lf 13221666949)) (node (lf 62125695639569) (lf 1080958476085461032) (lf 62125695639569) (lf 62125695639569)) (node (lf 16107798728) (lf 1080966172667363386) (lf 16107798728) (lf 16107798728)) (node (lf 8523800679) (lf 1130525564072607792) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 98967589650476) (lf 118754235842592) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1117018059967332392) (lf 1515577) (lf 1515577)) (node (lf 1549304248486510664) (lf 1117002666804592712) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3260687) (lf 675614717875765256) (lf 3260687) (lf 3260687))) (node (node (lf 4228128799) (lf 119860189937736) (lf 7453313361573549899818) (lf 4228128799)) (node (lf 5033746499) (lf 1035922480751755308) (lf 5033746499) (lf 5033746499)) (node (lf 57731139264581) (lf 8855473108646722584676) (lf 57731139264581) (lf 57731139264581)) (node (lf 3522875) (lf 972852293282758664) (lf 3522875) (lf 3522875))) (node (node (lf 26940786647049) (lf 6862963500321660567580) (lf 999917871512141912) (lf 26940786647049)) (node (lf 48933166964745) (lf 7527136373262611120182) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545428901930) (lf 1130500273559961622) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3162479) (lf 909804097522712588) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13422895236) (lf 1117009263874179083) (lf 828744801788035094) (lf 13422895236)) (node (lf 12148170915) (lf 864793387331960872) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 7896161332227578953792) (lf 1744981) (lf 1744981)) (node (lf 13872496543862660726840) (lf 1130522266879852612) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7822230220957683957892) (lf 109963242962996) (lf 7969786163542802956324) (lf 7822230220957683957892)) (node (lf 1116998273120780468) (lf 6863008545114027376684) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1558297154224275482) (lf 1026932872340865100) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3473693) (lf 6272631650169745866760) (lf 3473693) (lf 3473693))) (node (node (lf 2886000675) (lf 117661971955796) (lf 882802290967740464) (lf 2886000675)) (node (lf 55531042086981) (lf 8043645206227906461748) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820014244) (lf 1130484879457419272) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3408201) (lf 8191020978444014092300) (lf 3408201) (lf 3408201))) (node (node (lf 10994736881380117200906) (lf 7527091322972686172188) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14564270217) (lf 918834387998048310) (lf 14564270217) (lf 14564270217)) (node (lf 61030076833871) (lf 1130522264061280282) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539321) (lf 7969687075554907602964) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286739) (lf 16107044875) (lf 6789149498030877360148) (lf 286739)) (node (lf 95119232770189) (lf 9150503880653881835548) (lf 95119232770189) (lf 95119232770189)) (node (lf 182524098199564) (lf 7379562422871689527354) (lf 182524098199564) (lf 182524098199564)) (node (lf 811059) (lf 1130534359360454692) (lf 811059) (lf 811059))) (node (node (lf 112161729912964) (lf 105563585773596) (lf 7305703371390492999706) (lf 112161729912964)) (node (lf 9002839869819446395028) (lf 1035937872303685672) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775720983) (lf 105561572851776) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040497) (lf 630578716770140168) (lf 1040497) (lf 1040497))) (node (node (lf 85232590831888008332066826) (lf 131953610063926) (lf 7453277330577507614758) (lf 85232590831888008332066826)) (node (lf 69823350956087) (lf 8855337969871575646252) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832738461) (lf 1035944470984310868) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 765686710423339016) (lf 3244331) (lf 3244331))) (node (node (lf 125906229502117) (lf 14630764634) (lf 8781623057767711047736) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 9150539922645040398388) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720617126) (lf 1130488178260787212) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277145) (lf 891789696731185164) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1409392645) (lf 810742494416699403) (lf 8191237155624174780436) (lf 1409392645)) (node (lf 1400999) (lf 9150666010240467468316) (lf 1400999) (lf 1400999)) (node (lf 130305886822541) (lf 918836587021303866) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 1130511270018580522) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 12885426216) (lf 96764002959392) (lf 1543675923)) (node (lf 135802505339063) (lf 1080981565829988392) (lf 135802505339063) (lf 135802505339063)) (node (lf 8191327264458147414166) (lf 8855419050058031251528) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227913) (lf 7305577260705321746440) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 116561118134336) (lf 7969885243834116915238) (lf 18143888187405)) (node (lf 35737953509409) (lf 8412679162496524402732) (lf 35737953509409) (lf 35737953509409)) (node (lf 14899970264) (lf 117656200757334) (lf 14899970264) (lf 14899970264)) (node (lf 3473717) (lf 7969849198544423469064) (lf 3473717) (lf 3473717))) (node (node (lf 15503646887) (lf 774704900767809564) (lf 999906876395864132) (lf 15503646887)) (node (lf 127008023060679) (lf 9150666023434607001652) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738601) (lf 1130494775867523092) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359079) (lf 7969786150348663422988) (lf 3359079) (lf 3359079)))) (node (node (node (lf 188423) (lf 1080966172666970123) (lf 999881586956828694) (lf 188423)) (node (lf 11216124835161333628944) (lf 954862082686615592) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 5704933395) (lf 1116994970625966138) (lf 5704933395) (lf 5704933395)) (node (lf 7986798647) (lf 134702523285560) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981046450943836164) (lf 112161729380396) (lf 7453232293481722200100) (lf 10182981046450943836164)) (node (lf 35737953558569) (lf 1117019159478976552) (lf 35737953558569) (lf 35737953558569)) (node (lf 136903762043093) (lf 1117002667207360584) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195157) (lf 7010456377123196321800) (lf 3195157) (lf 3195157))) (node (node (lf 6375596059) (lf 131954818023496) (lf 7969876238833885413418) (lf 6375596059)) (node (lf 15235326147) (lf 9150666019036560490540) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727339044) (lf 9150666049822886068324) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3350935) (lf 5682263784414951669772) (lf 3350935) (lf 3350935))) (node (node (lf 57727112224777) (lf 8486276978811053899804) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 8412580088802280210486) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177901) (lf 1130525562327777302) (lf 16175177901) (lf 16175177901)) (node (lf 3342703) (lf 6051207677487115059220) (lf 3342703) (lf 3342703)))) (node (node (node (lf 106507) (lf 1117012562409111563) (lf 8191210135125922136086) (lf 106507)) (node (lf 12282388627) (lf 102261695397928) (lf 12282388627) (lf 12282388627)) (node (lf 12544182333624451366932) (lf 954868682575216704) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1121531563521802424) (lf 1130522267014070342) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10256777031044682629126) (lf 125356405981236) (lf 7453313358275015016484) (lf 10256777031044682629126)) (node (lf 1531963) (lf 8855256905078282829868) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 8855473095452583051340) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 7231862342004387381256) (lf 3211553) (lf 3211553))) (node (node (lf 15235063971) (lf 14227947604) (lf 7231979461982978293816) (lf 15235063971)) (node (lf 117111478853827) (lf 7527172400960118521908) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273252903) (lf 1130493675550572552) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195211) (lf 675616916899020812) (lf 3195211) (lf 3195211))) (node (node (lf 12550758563) (lf 7527109337371195686940) (lf 12550758563) (lf 12550758563)) (node (lf 58829174317131) (lf 9150539923744552026166) (lf 58829174317131) (lf 58829174317131)) (node (lf 13503584177088541573198) (lf 137999715434528) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3383707) (lf 828743699054985236) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 85769020735495) (lf 8191102047635353419796) (lf 1204357)) (node (lf 130304007577765) (lf 954848890023739420) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832738507) (lf 8043645209526441345082) (lf 14832738507) (lf 14832738507)) (node (lf 2056437) (lf 1130504672680280102) (lf 2056437) (lf 2056437))) (node (node (lf 253969) (lf 117658213859356) (lf 891797395594592282) (lf 253969)) (node (lf 31339772698647) (lf 109959619084328) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 8043699260418551283784) (lf 119311441748167) (lf 119311441748167)) (node (lf 925761) (lf 6493884492663606050824) (lf 925761) (lf 925761))) (node (node (lf 120407060603027) (lf 109963645616186) (lf 7231952430489609371686) (lf 120407060603027)) (node (lf 11732696719620923932702) (lf 8486421102795223040044) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 69825364451359) (lf 9150666041026793046100) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440941) (lf 7453277314084833198088) (lf 3440941) (lf 3440941))) (node (node (lf 1026919682631049378) (lf 136354743648356) (lf 882809987549134910) (lf 1026919682631049378)) (node (lf 1630279) (lf 8855401024664405458996) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 1130496974353940492) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473755) (lf 7231862344203410636812) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9463472261) (lf 1080958476085461003) (lf 8191246162823429537812) (lf 9463472261)) (node (lf 1958055) (lf 864785690750451752) (lf 1958055) (lf 1958055)) (node (lf 7449731147) (lf 8486484160886587736122) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 1130525563669954602) (lf 2007269) (lf 2007269))) (node (node (lf 10403094675) (lf 14362001448) (lf 972878680487821344) (lf 10403094675)) (node (lf 105015642742935) (lf 1035947767908483112) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 8855464086054305038408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 5682272789415183171592) (lf 3178765) (lf 3178765))) (node (node (lf 121506572181645) (lf 126456722931776) (lf 8781559997477323096102) (lf 121506572181645)) (node (lf 106115624272048) (lf 981879285223211052) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181492323) (lf 1035947768177016922) (lf 7181492323) (lf 7181492323)) (node (lf 3408183) (lf 882780300735184904) (lf 3408183) (lf 3408183))) (node (node (lf 22542605918217) (lf 954848888546983964) (lf 8191327255104513048646) (lf 22542605918217)) (node (lf 1035945575462789314) (lf 7822257256844736544822) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 62129453998121) (lf 1103489670777962516) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309929) (lf 7305739392490930634764) (lf 3309929) (lf 3309929)))) (node (node (node (lf 40134926016521) (lf 954873077803057159) (lf 6789140491931134230550) (lf 40134926016521)) (node (lf 132504104607917) (lf 1116991671687872552) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916739) (lf 8855337980866691924032) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 1130512370872401982) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626117) (lf 125355869110316) (lf 6789167521225479897124) (lf 99516339626117)) (node (lf 66524816023605) (lf 8456585256) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564368585) (lf 9150539935839179931724) (lf 14564368585) (lf 14564368585)) (node (lf 3211543) (lf 693629116385280008) (lf 3211543) (lf 3211543))) (node (node (lf 10625612834976808796176) (lf 117661435084876) (lf 972870984980430890) (lf 10625612834976808796176)) (node (lf 14161633475) (lf 7379517383576880857140) (lf 14161633475) (lf 14161633475)) (node (lf 130307497681093) (lf 1117019159479009382) (lf 130307497681093) (lf 130307497681093)) (node (lf 3227973) (lf 6272559594774731063308) (lf 3227973) (lf 3227973))) (node (node (lf 57728185999369) (lf 7379508363183486566428) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512069) (lf 7527172402059630149686) (lf 13490512069) (lf 13490512069)) (node (lf 1080994217999302828) (lf 1130494776270176282) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3424627) (lf 8191029990041315360788) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1155085) (lf 125352782102539) (lf 738675003700281370) (lf 1155085)) (node (lf 1482805) (lf 954868679756480552) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 963875881829974080) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056379) (lf 1130522267282505802) (lf 2056379) (lf 2056379))) (node (node (lf 118209782145171) (lf 136351522422836) (lf 7453340379872779288612) (lf 118209782145171)) (node (lf 1414164371814563866) (lf 7379535393577343860780) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224371956933029609626) (lf 9150666036628746534988) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195173) (lf 738665112659066888) (lf 3195173) (lf 3195173))) (node (node (lf 15235113123) (lf 119861129461846) (lf 855785091249979448) (lf 15235113123)) (node (lf 125908377182403) (lf 8855337974269622157364) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214755541699262988326) (lf 1130504670667014152) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490125) (lf 6789095450437302304780) (lf 3490125) (lf 3490125))) (node (node (lf 26941055131661) (lf 837755301054070812) (lf 26941055131661) (lf 26941055131661)) (node (lf 99739700883462732043010058) (lf 9150548930943806783542) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 138001460477984) (lf 1974385) (lf 1974385)) (node (lf 12080021515) (lf 972858889278324756) (lf 12080021515) (lf 12080021515)))))) (node (node (node (node (node (lf 155653) (lf 14362001419) (lf 7231862348601457147924) (lf 155653)) (node (lf 11068262641749675245580) (lf 9150449837458353291292) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13691871426) (lf 8855464076158700388406) (lf 13691871426) (lf 13691871426)) (node (lf 16175194289) (lf 1130494776941264932) (lf 16175194289) (lf 16175194289))) (node (node (lf 81000834017446539126980612) (lf 1117024657037197323) (lf 891797393312579610) (lf 81000834017446539126980612)) (node (lf 1387139475112755220) (lf 1116998268757737512) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9003002018649834406084) (lf 1026926275271098432) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 137455329968348) (lf 1130534362850115672) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 117659959222418) (lf 112162400469046) (lf 891802893152731172) (lf 117659959222418)) (node (lf 1126004372998078634) (lf 8043645201829859950636) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832853197) (lf 981901274113589332) (lf 14832853197) (lf 14832853197)) (node (lf 3309863) (lf 7305658325498614562824) (lf 3309863) (lf 3309863))) (node (node (lf 55528894308389) (lf 136353804124246) (lf 8781532985775163473976) (lf 55528894308389)) (node (lf 125907571875973) (lf 9150503893848021368884) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941351) (lf 1130522262853320712) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473749) (lf 7969687071156861091852) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597603) (lf 100059182333963) (lf 7231952420594004721684) (lf 1597603)) (node (lf 1062946280693907596) (lf 981870489130188828) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886871693) (lf 8043681238323460374586) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023651) (lf 1130522264866586662) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 131951865233436) (lf 909817289648668704) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 112158642372648) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 7896161336625625464904) (lf 119311441649815) (lf 119311441649815)) (node (lf 3252619) (lf 5682263782215928414216) (lf 3252619) (lf 3252619))) (node (node (lf 119859250954395) (lf 126456320278586) (lf 828753597881057318) (lf 119859250954395)) (node (lf 12953575607) (lf 8043735273822407524396) (lf 12953575607) (lf 12953575607)) (node (lf 12913288357382309134366) (lf 9150566962934502342742) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3211569) (lf 7231952413996934955016) (lf 3211569) (lf 3211569))) (node (node (lf 1368103) (lf 15436071014) (lf 8191327250706466537534) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 8486529193584326639668) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 1103503963892465676) (lf 66527500755017) (lf 66527500755017)) (node (lf 3514795) (lf 6789149493632830849036) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 98963160465419) (lf 972858890352525332) (lf 11074117765)) (node (lf 62125695672361) (lf 1026915279751708712) (lf 62125695672361) (lf 62125695672361)) (node (lf 16174915785) (lf 1035930175990972474) (lf 16174915785) (lf 16174915785)) (node (lf 8121147495) (lf 1130512369932877872) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 16107044904) (lf 999907975236206624) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 1035953265466703912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 9150620998433449492552) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 7305586267904576503816) (lf 3162383) (lf 3162383))) (node (node (lf 120956816359564) (lf 112163608428616) (lf 7453277332776530870314) (lf 120956816359564)) (node (lf 1597507) (lf 1035922479409578028) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 9150666044325327929434) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 7969903241739952013320) (lf 3440955) (lf 3440955))) (node (node (lf 31338833174537) (lf 1116978477548240924) (lf 972888577166475338) (lf 31338833174537)) (node (lf 57729259987013) (lf 837769593363054646) (lf 57729259987013) (lf 57729259987013)) (node (lf 58830516477995) (lf 1130493676490096662) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457387) (lf 882782499758440460) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9740205152083120300038) (lf 1117004865827602443) (lf 792716004769005590) (lf 9740205152083120300038)) (node (lf 3959873587) (lf 1026920777309929512) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 8412634137495366893632) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 1130534361105285182) (lf 2039929) (lf 2039929))) (node (node (lf 954848892909928580) (lf 11543756844) (lf 7010555471708161441828) (lf 954848892909928580)) (node (lf 136902151184567) (lf 7822230229749414133804) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 9150566957436944203852) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 891787497707929608) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 131955086458956) (lf 828759095439196208) (lf 1335331)) (node (lf 46734412161093) (lf 819754096684089396) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008066820260004) (lf 136347898544234) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260743) (lf 7305577262904345001996) (lf 3260743) (lf 3260743))) (node (node (lf 10994520700901422022666) (lf 810733703289798684) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14564270277) (lf 8412634131997808754742) (lf 14564270277) (lf 14564270277)) (node (lf 69826572574823) (lf 1130511268944838682) (lf 69826572574823) (lf 69826572574823)) (node (lf 3408249) (lf 7010456383720266088468) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 155659) (lf 15435874315) (lf 8191093040436098662420) (lf 155659)) (node (lf 97318390292645) (lf 9150485866255372320796) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 100064014712886) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 1130512369127571492) (lf 974931) (lf 974931))) (node (node (lf 112711552966797) (lf 94568469331996) (lf 6789149501329412243482) (lf 112711552966797)) (node (lf 101716973625493) (lf 963880277192015912) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834291348) (lf 1035933475868033088) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826438225983) (lf 5460866824533992112136) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738724379) (lf 125356540198966) (lf 7453250308979743342630) (lf 50031738724379)) (node (lf 1564735) (lf 7527172396562072010796) (lf 1564735) (lf 1564735)) (node (lf 1810589) (lf 9150611997831264501844) (lf 1810589) (lf 1810589)) (node (lf 3522857) (lf 8781397851398063046664) (lf 3522857) (lf 3522857))) (node (node (lf 125905692565667) (lf 14630600794) (lf 7969903268128231079992) (lf 125905692565667)) (node (lf 125908377182341) (lf 8412670159695316156468) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846502) (lf 1103463281961631756) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424599) (lf 828739301008474124) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409359877) (lf 131948911853579) (lf 7305766418486741418004) (lf 1409359877)) (node (lf 1450151) (lf 1035913684658733084) (lf 1450151) (lf 1450151)) (node (lf 14832738445) (lf 8486421110491804434490) (lf 14832738445) (lf 14832738445)) (node (lf 2056403) (lf 1130500274902138922) (lf 2056403) (lf 2056403))) (node (node (lf 3288473609) (lf 12080021544) (lf 909818389160312864) (lf 3288473609)) (node (lf 101717107957911) (lf 116556688949288) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068487) (lf 9150539933640156676168) (lf 135804653068487) (lf 135804653068487)) (node (lf 3547567) (lf 6493920521460625080328) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 12483280954) (lf 7969876236634862157862) (lf 18143888236565)) (node (lf 35738356228145) (lf 9150539918246993887276) (lf 35738356228145) (lf 35738356228145)) (node (lf 1827037) (lf 8855473100950141190230) (lf 1827037) (lf 1827037)) (node (lf 3375413) (lf 8781478916191355863048) (lf 3375413) (lf 3375413))) (node (node (lf 10847144912192706764806) (lf 136355548954736) (lf 891820485338775620) (lf 10847144912192706764806)) (node (lf 98531217821735768159698950) (lf 9150620987438333214772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227529) (lf 1130488178797658132) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457381) (lf 7969759128750899150860) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221798021) (lf 837769590141796359) (lf 7010456384819777716246) (lf 13221798021)) (node (lf 11215908654132547092496) (lf 1116987273641295912) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1728595) (lf 102263037968442) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 138000521297968) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 102266124582956) (lf 6494001601647080685604) (lf 1220629)) (node (lf 35737953558581) (lf 125352782102568) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549304248486494280) (lf 109959619362888) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3293455) (lf 693629111553441800) (lf 3293455) (lf 3293455))) (node (node (lf 6375612447) (lf 125357748158536) (lf 828755796904312874) (lf 6375612447)) (node (lf 13356277955) (lf 1080958476085968940) (lf 13356277955) (lf 13356277955)) (node (lf 57731139264549) (lf 9150621013826612281444) (lf 57731139264549) (lf 57731139264549)) (node (lf 3244351) (lf 999873891047030792) (lf 3244351) (lf 3244351))) (node (node (lf 57727649128485) (lf 7379472334386467536924) (lf 1071975465952804952) (lf 57727649128485)) (node (lf 57729259986953) (lf 7822284278442500816950) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630361895557480490) (lf 1130507970141470742) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3244399) (lf 972854492306014220) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13422895236) (lf 1035945568885194763) (lf 8781478923887937257494) (lf 13422895236)) (node (lf 12148170899) (lf 900822184887795752) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 8043735284817523802176) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775325369) (lf 1130525565414785092) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 954862087519248516) (lf 112162266251316) (lf 792723701350400036) (lf 954862087519248516)) (node (lf 136351858475188) (lf 7084369473998944649260) (lf 136351858475188) (lf 136351858475188)) (node (lf 1558297154224209946) (lf 8855464088253328293964) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3490077) (lf 6493992579054663139336) (lf 3490077) (lf 3490077))) (node (node (lf 11208532131) (lf 119860995244116) (lf 891809490222497840) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 864790091615698996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 1130485978969063432) (lf 1892455) (lf 1892455)) (node (lf 3457353) (lf 666609717644263436) (lf 3457353) (lf 3457353))) (node (node (lf 11611234467) (lf 819740902544556060) (lf 11611234467) (lf 11611234467)) (node (lf 972888033719779464) (lf 7896161326730020814902) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 69826438324303) (lf 1130525562596212762) (lf 69826438324303) (lf 69826438324303)) (node (lf 3187075) (lf 693635713455046676) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 1032199) (lf 7010510426915794632724) (lf 548883)) (node (lf 130303739125925) (lf 918820094346887196) (lf 130303739125925) (lf 130303739125925)) (node (lf 1495237412451287052) (lf 7527136375461634375738) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 679987) (lf 1130496976098770982) (lf 679987) (lf 679987))) (node (node (lf 112161730035853) (lf 109961632350236) (lf 7969876230037792391194) (lf 112161730035853)) (node (lf 1098977826827436180) (lf 109958276907048) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106488855) (lf 9150666030031676768320) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040449) (lf 6051162634893771505672) (lf 1040449) (lf 1040449))) (node (node (lf 85232590957989897477251082) (lf 136351656640566) (lf 7969786164642314584102) (lf 85232590957989897477251082)) (node (lf 69823350956063) (lf 9150485875051465343020) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826911) (lf 1080980466318524500) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 6789194527430081380360) (lf 3260715) (lf 3260715))) (node (node (lf 125905692565637) (lf 126459138850916) (lf 1071957873766760504) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 954862085505450036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870067985174806694) (lf 137998104789004) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342681) (lf 972854491231813644) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2483134469) (lf 918828887084204043) (lf 882786897804951572) (lf 2483134469)) (node (lf 1564843) (lf 1080949680932519964) (lf 1564843) (lf 1564843)) (node (lf 8707854107422429315212) (lf 8855392020763685584954) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1728691) (lf 1130512369530224682) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 13422362664) (lf 855785088431357984) (lf 1812111379)) (node (lf 101717107859607) (lf 1117010363385823272) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 981894678385999944) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260681) (lf 7453151213295266594824) (lf 3260681) (lf 3260681))) (node (node (lf 1279039888305635348) (lf 117660629778496) (lf 8191246172719034187814) (lf 1279039888305635348)) (node (lf 4362543137) (lf 9150548925446248644652) (lf 4362543137) (lf 4362543137)) (node (lf 1859683) (lf 1080981566769725526) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 855758702970912776) (lf 3506485) (lf 3506485))) (node (node (lf 126456052375714) (lf 810733698323644444) (lf 1071964470836527172) (lf 126456052375714)) (node (lf 127008023044291) (lf 1080962875072053300) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731139051561) (lf 1130496974890811412) (lf 57731139051561) (lf 57731139051561)) (node (lf 3408231) (lf 8191147079233580695564) (lf 3408231) (lf 3408231)))) (node (node (node (lf 319495) (lf 1116994970222805003) (lf 82470351667222) (lf 319495)) (node (lf 12953460909) (lf 981883680853491752) (lf 12953460909) (lf 12953460909)) (node (lf 6107619411) (lf 7527172407557188288576) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 138001058168888) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626131) (lf 116559775957036) (lf 7969741127546529169444) (lf 99516339626131)) (node (lf 66524816023607) (lf 126452293746728) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564384969) (lf 7896161338824648720460) (lf 14564384969) (lf 14564384969)) (node (lf 3227925) (lf 7231817306008113594376) (lf 3227925) (lf 3227925))) (node (node (lf 4228112407) (lf 136352864600136) (lf 882798992432857130) (lf 4228112407)) (node (lf 13624729795) (lf 1080958477025542188) (lf 13624729795) (lf 13624729795)) (node (lf 13134550210374361710628) (lf 1080989263351119972) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3547567) (lf 666609712812425228) (lf 3547567) (lf 3547567))) (node (node (lf 31339370061833) (lf 774704904928591900) (lf 31339370061833) (lf 31339370061833)) (node (lf 57730333745161) (lf 8486367065097252634678) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676941) (lf 1130534358420930582) (lf 15906676941) (lf 15906676941)) (node (lf 3482023) (lf 6789077440436839301140) (lf 3482023) (lf 3482023)))) (node (node (node (lf 221195) (lf 125351439925259) (lf 8191246163922941165590) (lf 221195)) (node (lf 12550824099) (lf 1116994970222805032) (lf 12550824099) (lf 12550824099)) (node (lf 1531270608053633044) (lf 8043744292016778559552) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1121531563521802424) (lf 1130525565549002822) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10256777044238822162438) (lf 126455917625396) (lf 7969822192339821985828) (lf 10256777044238822162438)) (node (lf 34638576050203) (lf 9150404810258172526636) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 9150621000632472748108) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244321) (lf 7305649318299359805448) (lf 3244321) (lf 3244321))) (node (node (lf 12013854883) (lf 131955623329876) (lf 7305766438277950718008) (lf 12013854883)) (node (lf 125907571876035) (lf 7822320306140008218676) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808136231) (lf 1130494775062216712) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375437) (lf 6051225687487578062860) (lf 3375437) (lf 3375437))) (node (node (lf 102266125508770) (lf 8043618171436002656284) (lf 102266125508770) (lf 102266125508770)) (node (lf 58829979623499) (lf 954863185017077814) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503584177088541540430) (lf 137999849668640) (lf 13503584177088541540430) (lf 13503584177088541540430)) (node (lf 3539327) (lf 855765297221861396) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335429) (lf 1080949679992307723) (lf 747678908983590932) (lf 1335429)) (node (lf 130304007577741) (lf 9150539909450900865052) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480331) (lf 8412580091001303466042) (lf 15906480331) (lf 15906480331)) (node (lf 2007267) (lf 1130507971215212582) (lf 2007267) (lf 2007267))) (node (node (lf 647185) (lf 119857237147676) (lf 8781559990880253329434) (lf 647185)) (node (lf 34638307680295) (lf 954875276826345512) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441748119) (lf 8486421118188385828936) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162371) (lf 6789032397843495747592) (lf 3162371) (lf 3162371))) (node (node (lf 120409073885339) (lf 116560715481146) (lf 7305739406784581795878) (lf 120409073885339)) (node (lf 11732696719620923899934) (lf 8855355984270085161004) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 69825364418639) (lf 1080980467258097748) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457325) (lf 7969786148149640167432) (lf 3457325) (lf 3457325))) (node (node (lf 1026915284114751620) (lf 15301853284) (lf 7969885257028256448574) (lf 1026915284114751620)) (node (lf 56629748359235) (lf 981883681927544884) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731273498665) (lf 1130500272888872972) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490139) (lf 7453223273088327909388) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000343173) (lf 1116987273641295883) (lf 891794097059708948) (lf 10000343173)) (node (lf 1958079) (lf 918828887084204072) (lf 1958079) (lf 1958079)) (node (lf 6375989319) (lf 981886980462428218) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 138000118644778) (lf 2007253) (lf 2007253))) (node (node (lf 12013707411) (lf 14630469672) (lf 101162049536032) (lf 12013707411)) (node (lf 135801968320663) (lf 119853881704488) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 9150611991234194735176) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 6051207670890045292552) (lf 3195149) (lf 3195149))) (node (node (lf 86321998758028) (lf 12885770304) (lf 972868785957175334) (lf 86321998758028)) (node (lf 12953567416) (lf 8486529189186280128556) (lf 12953567416) (lf 12953567416)) (node (lf 15504023779) (lf 8855473103149164445786) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 7969885227341442498568) (lf 3424567) (lf 3424567))) (node (node (lf 57727112241189) (lf 963856087935942684) (lf 972886378143219782) (lf 57727112241189)) (node (lf 126458200129735) (lf 7896044233139708969014) (lf 126458200129735) (lf 126458200129735)) (node (lf 66527500509225) (lf 1130514567077117972) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342697) (lf 7453313345080875483148) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9740061023700435124228) (lf 1080973869248479243) (lf 6494001593950499291158) (lf 9740061023700435124228)) (node (lf 131954281685164) (lf 98964502642728) (lf 131954281685164) (lf 131954281685164)) (node (lf 14295916691) (lf 9150485886046581620800) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 1130514569895690302) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670533) (lf 126455380754476) (lf 7453250307880231714852) (lf 117108525670533)) (node (lf 66524279119913) (lf 1117024657037197352) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711885013) (lf 954875279644983372) (lf 16711885013) (lf 16711885013)) (node (lf 3227927) (lf 738665108095631368) (lf 3227927) (lf 3227927))) (node (node (lf 1297054836638056464) (lf 119860458373196) (lf 999892582744703018) (lf 1297054836638056464)) (node (lf 15235375299) (lf 8043600170231632674868) (lf 15235375299) (lf 15235375299)) (node (lf 130307497681061) (lf 9150666050922397696102) (lf 130307497681061) (lf 130307497681061)) (node (lf 3260741) (lf 6493920523659648335884) (lf 3260741) (lf 3260741))) (node (node (lf 89464347826477860678582308) (lf 7822230220953321111580) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 119310502125765) (lf 7822320307239519846454) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 1130496975293464602) (lf 1957999) (lf 1957999)) (node (lf 3506547) (lf 675621314945531924) (lf 3506547) (lf 3506547)))) (node (node (node (lf 24740152582149) (lf 126452293746699) (lf 747682203089240090) (lf 24740152582149)) (node (lf 1387139475112869924) (lf 981890277923356712) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 117112149942421) (lf 981890278997311552) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056429) (lf 1130525565817438282) (lf 2056429) (lf 2056429))) (node (node (lf 12215050386) (lf 12080627764) (lf 855774096133701668) (lf 12215050386)) (node (lf 1414162721943142426) (lf 8043618180232095678508) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224362949183415074970) (lf 1117004866230616140) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162407) (lf 8781388844198808289288) (lf 3162407) (lf 3162407))) (node (node (lf 8338730055520019054755) (lf 125358687682646) (lf 7305793459875714990136) (lf 8338730055520019054755)) (node (lf 117111747322053) (lf 900818889976905780) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143526599) (lf 1130507969201946632) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539277) (lf 7010456379322219577356) (lf 3539277) (lf 3539277))) (node (node (lf 24741897609229) (lf 7379562406379015110684) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 963870384271835190) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211049) (lf 138001997414432) (lf 7584211049) (lf 7584211049)) (node (lf 12214255627) (lf 81370840039444) (lf 12214255627) (lf 12214255627)))))) (node (node (node (node (node (lf 286725) (lf 14630469643) (lf 7305649324896429572116) (lf 286725)) (node (lf 1351106279510458380) (lf 864776898818342940) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14631403723) (lf 1026920779055136822) (lf 14631403723) (lf 14631403723)) (node (lf 16175177905) (lf 1130496975964553252) (lf 16175177905) (lf 16175177905))) (node (node (lf 81000834017453136398098442) (lf 131949851967499) (lf 972862187813208090) (lf 81000834017453136398098442)) (node (lf 101716973740197) (lf 105561572507688) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 9150611986836148224064) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523735135) (lf 138003608305758) (lf 8523735135) (lf 8523735135))) (node (node (lf 1269787) (lf 116560447045686) (lf 972867686445547556) (lf 1269787)) (node (lf 1126004372998078618) (lf 8855301941074556616748) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853149) (lf 9150566961834990714964) (lf 14832853149) (lf 14832853149)) (node (lf 3326247) (lf 7453232278088559411208) (lf 3326247) (lf 3326247))) (node (node (lf 55528894341157) (lf 14362329174) (lf 7969885253729721565240) (lf 55528894341157)) (node (lf 125908377247941) (lf 918833288486420532) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 1130525561388253192) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490133) (lf 8781343810401557757964) (lf 3490133) (lf 3490133)))) (node (node (node (lf 106663500726404) (lf 112155286634507) (lf 7305739396888977145876) (lf 106663500726404)) (node (lf 1062944631225090188) (lf 9150611967044938924060) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832738501) (lf 8486403096093294919738) (lf 14832738501) (lf 14832738501)) (node (lf 2023635) (lf 1130525563401519142) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 136349911810076) (lf 90166933094432) (lf 2214731789)) (node (lf 93696104703966975552176150) (lf 963886874261880872) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415255) (lf 8043735289215570313288) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260675) (lf 666607513789169672) (lf 3260675) (lf 3260675))) (node (node (lf 981886983818403986) (lf 12483117114) (lf 8781478932684030279718) (lf 981886983818403986)) (node (lf 12819325111) (lf 8412670155297269645356) (lf 12819325111) (lf 12819325111)) (node (lf 105785658223678075989245982) (lf 981902374967394390) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244337) (lf 7305739390291907379208) (lf 3244337) (lf 3244337))) (node (node (lf 56628540153895) (lf 16107044970) (lf 972881980096708670) (lf 56628540153895)) (node (lf 98531217785703672605851654) (lf 9150611980239078457396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 1130525561656688652) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375461) (lf 7453232280287582666764) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221601413) (lf 1080962874132037643) (lf 999880488116797460) (lf 13221601413)) (node (lf 62126769446957) (lf 1035922479140667432) (lf 62126769446957) (lf 62126769446957)) (node (lf 1974477) (lf 8855473085556978401338) (lf 1974477) (lf 1974477)) (node (lf 8121147479) (lf 1130514568956166192) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 16643981352) (lf 108858631045152) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 125351439925288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549287205854937160) (lf 1035937873914544200) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3211535) (lf 7453160220494521352200) (lf 3211535) (lf 3211535))) (node (node (lf 2214846491) (lf 116561655005256) (lf 7969786166841337839658) (lf 2214846491)) (node (lf 4765294659) (lf 8855473077860397006892) (lf 4765294659) (lf 4765294659)) (node (lf 1035953273856082082) (lf 1080983765792981082) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473723) (lf 909801898499457032) (lf 3473723) (lf 3473723))) (node (node (lf 57728185999399) (lf 85770363011100) (lf 999910174930747466) (lf 57728185999399)) (node (lf 40136939708425) (lf 837769594705231926) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545429098570) (lf 1130494776001740822) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506539) (lf 891789699013197836) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1122436) (lf 112158642372619) (lf 7010591492808599076886) (lf 1122436)) (node (lf 12282405043) (lf 1116992771199516712) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 9150503900445091135552) (lf 14698569875) (lf 14698569875)) (node (lf 8121032793) (lf 1130512371275055172) (lf 8121032793) (lf 8121032793))) (node (node (lf 954862087519248530) (lf 100067638165556) (lf 7305703376888051138596) (lf 954862087519248530)) (node (lf 136902151184565) (lf 9150395803058917769260) (lf 136902151184565) (lf 136902151184565)) (node (lf 52232909840411) (lf 981896877409255500) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 74773770272776) (lf 3277083) (lf 3277083))) (node (node (lf 2617548835) (lf 136353133035596) (lf 855780693203468336) (lf 2617548835)) (node (lf 55530505183301) (lf 7379562419573154644020) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099004218327990436) (lf 1117024657439916144) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293511) (lf 7453151215494289850380) (lf 3293511) (lf 3293511))) (node (node (lf 10994736873683535806474) (lf 6863008536317934354460) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13490495625) (lf 8855355989767643299894) (lf 13490495625) (lf 13490495625)) (node (lf 62129856897103) (lf 1130512368456482842) (lf 62129856897103) (lf 62129856897103)) (node (lf 3449251) (lf 7231817312605183361044) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286731) (lf 868363) (lf 738671709728833556) (lf 286731)) (node (lf 97318390292621) (lf 7896125283639350624284) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 1080963974583681078) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 1130514568150859812) (lf 974899) (lf 974899))) (node (node (lf 94568470126724) (lf 100066027552796) (lf 7231871359099246788634) (lf 94568470126724)) (node (lf 1098979476296319140) (lf 981894675969933352) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1761367) (lf 1080969471202246720) (lf 1761367) (lf 1761367)) (node (lf 14093884494345342271550) (lf 5534653800828964536328) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 50031738740763) (lf 126456051843126) (lf 6789194543922755797030) (lf 50031738740763)) (node (lf 35738356244535) (lf 8412616112101741101100) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 1026937271729553492) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 6494019600652427411464) (lf 3162411) (lf 3162411))) (node (node (lf 125906229436579) (lf 131956025983066) (lf 909828286778523704) (lf 125906229436579)) (node (lf 8412670172896167502018) (lf 954862084163272756) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1071983720075411622) (lf 1130484879725854732) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3178841) (lf 855760899175350284) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483101701) (lf 136347495235595) (lf 7453367392674450538516) (lf 2483101701)) (node (lf 1564849) (lf 1116978477548781596) (lf 1564849) (lf 1564849)) (node (lf 15906480269) (lf 918836585679126586) (lf 15906480269) (lf 15906480269)) (node (lf 2056371) (lf 1130504672948715562) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 12214255656) (lf 91266444738592) (lf 3288604689)) (node (lf 105015777091751) (lf 981902372551442472) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976533143) (lf 954873080621727816) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 6789068426640514777096) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236557) (lf 109964048269376) (lf 882796793409601574) (lf 18143888236557)) (node (lf 35738356162593) (lf 954857687458938924) (lf 35738356162593) (lf 35738356162593)) (node (lf 1827033) (lf 1035945570495938646) (lf 1827033) (lf 1827033)) (node (lf 3391797) (lf 7231979435594699227144) (lf 3391797) (lf 3391797))) (node (node (lf 10847144912192639614982) (lf 16107159664) (lf 909834883848290372) (lf 10847144912192639614982)) (node (lf 118210990497987) (lf 1116991671688314932) (lf 118210990497987) (lf 118210990497987)) (node (lf 62129454227497) (lf 137998641659924) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506533) (lf 765688909446594572) (lf 3506533) (lf 3506533)))) (node (node (node (lf 7231862348606289805445) (lf 1116992771199516683) (lf 7969687076654419230742) (lf 7231862348606289805445)) (node (lf 11216124826914660876304) (lf 94566456066088) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5839167571) (lf 9150666026733141884986) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 1130534360165761072) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801187861) (lf 105564659515436) (lf 6789149506826970382372) (lf 46732801187861)) (node (lf 31339772813353) (lf 126450951569448) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384981) (lf 9150666034429723279432) (lf 14564384981) (lf 14564384981)) (node (lf 3326223) (lf 6051225685288554807304) (lf 3326223) (lf 3326223))) (node (node (lf 2080595991) (lf 126457259802696) (lf 7453340383171314171946) (lf 2080595991)) (node (lf 13624713411) (lf 1116987273641803820) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 1117018059967381604) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277119) (lf 1071931485487693832) (lf 3277119) (lf 3277119))) (node (node (lf 31338833158153) (lf 7527046286976412385308) (lf 1071978764487688286) (lf 31338833158153)) (node (lf 57730333745221) (lf 7896071254737473241142) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175177957) (lf 1130512368188047382) (lf 16175177957) (lf 16175177957)) (node (lf 3285391) (lf 5682272796012252938260) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1638537) (lf 1117010363385823243) (lf 7305766419586253045782) (lf 1638537)) (node (lf 12550856883) (lf 981886979388424232) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522516036) (lf 8855392024062220468288) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905708437720) (lf 1130534361507938372) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1237015) (lf 116560312827956) (lf 8781442902787499622436) (lf 1237015)) (node (lf 136352328261814) (lf 7822239236948668891180) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558295504352788506) (lf 9150611993433217990732) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522845) (lf 6789140484234552836104) (lf 3522845) (lf 3522845))) (node (node (lf 11476967587) (lf 125358553464916) (lf 972874283515314224) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 9150449850652492824628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 1130488177992351752) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490121) (lf 8781316788803793485836) (lf 3490121) (lf 3490121))) (node (node (lf 12550774955) (lf 7084387479601361141788) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 8043735279319965663286) (lf 1663051) (lf 1663051)) (node (lf 69826438291535) (lf 137999044902938) (lf 69826438291535) (lf 69826438291535)) (node (lf 3219847) (lf 738671705165398036) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548899) (lf 1032203) (lf 7305658332095684329492) (lf 548899)) (node (lf 130303739125901) (lf 7896161312436369653788) (lf 130303739125901) (lf 130303739125901)) (node (lf 182524098150412) (lf 7822284280641524072506) (lf 182524098150412) (lf 182524098150412)) (node (lf 1666396739890462770) (lf 1130500274633703462) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 918828892453707908) (lf 112160655638556) (lf 882790196339834906) (lf 918828892453707908)) (node (lf 1098979476296204436) (lf 1080973869248479272) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52232641372183) (lf 1080969472141819968) (lf 52232641372183) (lf 52232641372183)) (node (lf 991345) (lf 6124949611188743929864) (lf 991345) (lf 991345))) (node (node (lf 85232590957989897410068490) (lf 12214845494) (lf 792724800862027814) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 900814491930394668) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 1117009263874359380) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309867) (lf 7010555456314998652936) (lf 3309867) (lf 3309867))) (node (node (lf 125906229436549) (lf 15301689444) (lf 7305793463174249873470) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 8043744285419708792884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243941) (lf 1130493675819008012) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359067) (lf 6125057699778824273932) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630618117) (lf 1026915279751708683) (lf 7453376399873705295892) (lf 4630618117)) (node (lf 1958059) (lf 1116978477951549468) (lf 1958059) (lf 1958059)) (node (lf 5302214727) (lf 954865384040333370) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 1130514568553513002) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127763) (lf 13690830888) (lf 882806686598234144) (lf 1812127763)) (node (lf 135802102669479) (lf 117656200593448) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 8486529204579442917448) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293449) (lf 8191020976244990836744) (lf 3293449) (lf 3293449))) (node (node (lf 1279038238836817932) (lf 119859653066816) (lf 891803992664358950) (lf 1279038238836817932)) (node (lf 4362477601) (lf 8486484153190006341676) (lf 4362477601) (lf 4362477601)) (node (lf 6913040483) (lf 8855464095949909688410) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 7305793433487435923464) (lf 3522869) (lf 3522869))) (node (node (lf 26940786663461) (lf 900805692213231644) (lf 909835983359918150) (lf 26940786663461)) (node (lf 117661167575234) (lf 1116991672091082804) (lf 117661167575234) (lf 117661167575234)) (node (lf 66528037642313) (lf 1130500273425743892) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457383) (lf 792710507210866700) (lf 3457383) (lf 3457383)))) (node (node (node (lf 581639) (lf 105560230330379) (lf 6125057705276382412822) (lf 581639)) (node (lf 16174686381) (lf 1026919677798285352) (lf 16174686381) (lf 16174686381)) (node (lf 14430150867) (lf 8043681241621995257920) (lf 14430150867) (lf 14430150867)) (node (lf 16712130791) (lf 1130534360702631992) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670547) (lf 117659287601196) (lf 747687705076613156) (lf 117108525670547)) (node (lf 66524279136297) (lf 131948912394280) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885015) (lf 8043735291414593568844) (lf 16711885015) (lf 16711885015)) (node (lf 3277077) (lf 7305604282303086018568) (lf 3277077) (lf 3277077))) (node (node (lf 6375596055) (lf 13422805064) (lf 891806191687614506) (lf 6375596055)) (node (lf 14161600707) (lf 1116987274044571692) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 1117018060370149476) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178821) (lf 6051198665889813790732) (lf 3178821) (lf 3178821))) (node (node (lf 57728186064937) (lf 9150359765465805717532) (lf 57728186064937) (lf 57728186064937)) (node (lf 12101532535098123534404) (lf 864791191127326774) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15906676909) (lf 137999044313114) (lf 15906676909) (lf 15906676909)) (node (lf 3359091) (lf 7305586274501646270484) (lf 3359091) (lf 3359091)))) (node (node (node (lf 352267) (lf 1080989262411497483) (lf 891795196571336726) (lf 352267)) (node (lf 12550824083) (lf 102263037575208) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522401300) (lf 963875880487796800) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 136905573990584) (lf 138001997692998) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10256777044239291965446) (lf 12080463924) (lf 828752498369429540) (lf 10256777044239291965446)) (node (lf 1414164371814629418) (lf 819749698637578284) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956933029675210) (lf 1117004865827848268) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277089) (lf 7453223270889304653832) (lf 3277089) (lf 3277089))) (node (node (lf 15235080355) (lf 136353669906516) (lf 7453340390867895566392) (lf 15235080355)) (node (lf 117111747289283) (lf 8043681235024925491252) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798918) (lf 1130496974085505032) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440973) (lf 6125012663782550487052) (lf 3440973) (lf 3440973))) (node (node (lf 1417261) (lf 837755299711893532) (lf 1417261) (lf 1417261)) (node (lf 58829979639883) (lf 8043744286519220420662) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194343) (lf 138000118136864) (lf 16175194343) (lf 16175194343)) (node (lf 10469212171) (lf 882786895388737556) (lf 10469212171) (lf 10469212171))))) (node (node (node (node (lf 1597573) (lf 1116978477548142603) (lf 7305703368091958116372) (lf 1597573)) (node (lf 130303739076749) (lf 954848891365916700) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980237) (lf 8486367067296275890234) (lf 13758980237) (lf 13758980237)) (node (lf 2007251) (lf 1130511269750145062) (lf 2007251) (lf 2007251))) (node (node (lf 253963) (lf 125354795368476) (lf 972862188887408666) (lf 253963)) (node (lf 34638307581975) (lf 963882476215304232) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881991) (lf 918844282260521032) (lf 122610110881991) (lf 122610110881991)) (node (lf 3187075) (lf 7231754255613330292744) (lf 3187075) (lf 3187075))) (node (node (lf 120409073868947) (lf 117660227125306) (lf 7453313359374526644262) (lf 120409073868947)) (node (lf 11732696719070832541726) (lf 9150503889449974857772) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 69825364418591) (lf 1117009264277127252) (lf 69825364418591) (lf 69825364418591)) (node (lf 3506477) (lf 792708308187611144) (lf 3506477) (lf 3506477))) (node (node (lf 1026919682161262724) (lf 15435907174) (lf 8191246185913173721150) (lf 1026919682161262724)) (node (lf 47834058006599) (lf 8855419039062914973748) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642343) (lf 1130507969470382092) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162463) (lf 7969732107153134878732) (lf 3162463) (lf 3162463)))) (node (node (node (lf 11074084997) (lf 94566456066059) (lf 7969903248337021779988) (lf 11074084997)) (node (lf 1071961176731369638) (lf 954857684640038952) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 7449731143) (lf 981886981804605498) (lf 7449731143) (lf 7449731143)) (node (lf 2007221) (lf 1130534359763107882) (lf 2007221) (lf 2007221))) (node (node (lf 14161191059) (lf 15301640232) (lf 891820483057057824) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 1080983764853276712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 1026930674659786824) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244301) (lf 6124994647185017716744) (lf 3244301) (lf 3244301))) (node (node (lf 120956816408724) (lf 131954281152576) (lf 999890383721447462) (lf 120956816408724)) (node (lf 12953567408) (lf 8855464070661142249516) (lf 12953567408) (lf 12953567408)) (node (lf 15369789635) (lf 1035947769519194202) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 8191246156226359771144) (lf 3522871) (lf 3522871))) (node (node (lf 31339370061863) (lf 981870486713860124) (lf 999907975907491910) (lf 31339370061863)) (node (lf 126458200121538) (lf 8043618185729653817398) (lf 126458200121538) (lf 126458200121538)) (node (lf 108807751488355205487820872) (lf 1130534358286712852) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359083) (lf 828739304229896204) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9740205138888510980100) (lf 1026932871938015243) (lf 6789149499130388987926) (lf 9740205138888510980100)) (node (lf 1466419) (lf 837769590141796392) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 900825487046672448) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 1130522266477199422) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136348821) (lf 11543593004) (lf 7969759141945038684196) (lf 117110136348821)) (node (lf 66524816023593) (lf 131949851967528) (lf 66524816023593) (lf 66524816023593)) (node (lf 136903762026697) (lf 8043744298613848326220) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277079) (lf 747672307484590088) (lf 3277079) (lf 3277079))) (node (node (lf 10625612834976808796176) (lf 125358016593996) (lf 7010591507102250238000) (lf 10625612834976808796176)) (node (lf 8338874188302428700867) (lf 8412535051706494795828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 125909316706469) (lf 1117019159881777254) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162439) (lf 6789068428839538032652) (lf 3162439) (lf 3162439))) (node (node (lf 89464347826474012186542088) (lf 8412526031313100505116) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 110514274869385) (lf 8412616117599299239990) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856929895) (lf 1130500273828397082) (lf 62129856929895) (lf 62129856929895)) (node (lf 3539315) (lf 6051225691885624573972) (lf 3539315) (lf 3539315)))) (node (node (node (lf 42334217805837) (lf 131948912394251) (lf 828746997589868570) (lf 42334217805837)) (node (lf 1387139475112869908) (lf 1026926274868150312) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 121510599237829) (lf 8855419045659984740416) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056413) (lf 138002266128458) (lf 2056413) (lf 2056413))) (node (node (lf 14362534034) (lf 102266795671606) (lf 7453367401470543560740) (lf 14362534034)) (node (lf 105015911276699) (lf 837764095804915756) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956382669815962) (lf 8043744303011894837332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211559) (lf 6494001586253917896712) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 126458199326806) (lf 7969876246530466807864) (lf 1351717)) (node (lf 125907840344261) (lf 7822338320538517733428) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526567) (lf 1130511267736879112) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375445) (lf 7231817308207136849932) (lf 3375445) (lf 3375445))) (node (node (lf 26941055082509) (lf 7527136358968959959068) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385855918090) (lf 981884781439172662) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856913457) (lf 138002265882656) (lf 62129856913457) (lf 62129856913457)) (node (lf 12885426187) (lf 6125057704176870785044) (lf 12885426187) (lf 12885426187)))))) (node (node (node (node (node (lf 548869) (lf 15301640199) (lf 7453223277486374420500) (lf 548869)) (node (lf 1351104630041640972) (lf 7527172387765978988572) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119860459299010) (lf 1035927978309894198) (lf 119860459299010) (lf 119860459299010)) (node (lf 132507124990128) (lf 1130507971080994852) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 112710479093893) (lf 136347898544139) (lf 84669374922778) (lf 112710479093893)) (node (lf 101716973740181) (lf 918844280247222312) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 1026926276613275712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523735103) (lf 1130534363252768862) (lf 8523735103) (lf 8523735103))) (node (node (lf 32437539397651) (lf 117659958689846) (lf 1071946878650482724) (lf 32437539397651)) (node (lf 1126002723126591642) (lf 9150449846254446313516) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810645) (lf 981901275455766612) (lf 1810645) (lf 1810645)) (node (lf 3408169) (lf 7969741112153366380552) (lf 3408169) (lf 3408169))) (node (node (lf 88253503491431971867082756) (lf 125358956118106) (lf 891813888269008952) (lf 88253503491431971867082756)) (node (lf 117111747289221) (lf 7896161325630509187124) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805189808295) (lf 137997836943368) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539285) (lf 738667307118886924) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1089541) (lf 125351036780555) (lf 8191183112428646236180) (lf 1089541)) (node (lf 1062946280693858444) (lf 1026906485403975708) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15906480325) (lf 8855337977568157040698) (lf 15906480325) (lf 15906480325)) (node (lf 2023603) (lf 137999850209318) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 10470015004) (lf 792724797103849504) (lf 3288473613)) (node (lf 105015777091763) (lf 981901273039798312) (lf 105015777091763) (lf 105015777091763)) (node (lf 122609976631495) (lf 8412670170690432434248) (lf 122609976631495) (lf 122609976631495)) (node (lf 3285391) (lf 6051198663690790535176) (lf 3285391) (lf 3285391))) (node (node (lf 119859250946194) (lf 131953878499386) (lf 7453340380972290916390) (lf 119859250946194)) (node (lf 105565935583414) (lf 954857686116761644) (lf 105565935583414) (lf 105565935583414)) (node (lf 14967070935) (lf 8855464093750886432854) (lf 14967070935) (lf 14967070935)) (node (lf 3260721) (lf 7969822176946659196936) (lf 3260721) (lf 3260721))) (node (node (lf 10846928731713944436742) (lf 16643981418) (lf 1071961172301643838) (lf 10846928731713944436742)) (node (lf 98531217821732469624815622) (lf 1026919679543509044) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273269289) (lf 1130534357749841932) (lf 57731273269289) (lf 57731273269289)) (node (lf 3391845) (lf 747674510937079820) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074183301) (lf 1116991671687872523) (lf 6493947550754970746902) (lf 11074183301)) (node (lf 62126769446953) (lf 94565113888808) (lf 62126769446953) (lf 62126769446953)) (node (lf 1974473) (lf 1035930177333149754) (lf 1974473) (lf 1974473)) (node (lf 8121147447) (lf 1130522265537675312) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 1032232) (lf 111057654333472) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1080989262411497512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549304248486510676) (lf 1080973869248757832) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3244303) (lf 7969669054559328321544) (lf 3244303) (lf 3244303))) (node (node (lf 2214846487) (lf 117661166649416) (lf 792726999885283370) (lf 2214846487)) (node (lf 5033730115) (lf 9150620983040286703660) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 1117012562812010586) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 8191327221019652587528) (lf 3506491) (lf 3506491))) (node (node (lf 57727112241161) (lf 6641602571436743295004) (lf 1071967769371410506) (lf 57727112241161)) (node (lf 57730333745223) (lf 7379562420672666271798) (lf 57730333745223) (lf 57730333745223)) (node (lf 1630363545429098538) (lf 1130496975025029142) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3539307) (lf 8191264172823892541452) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13422895236) (lf 1080980466318344203) (lf 7969822184643240591382) (lf 13422895236)) (node (lf 12550840499) (lf 100064014286888) (lf 12550840499) (lf 12550840499)) (node (lf 8043744303020015894674) (lf 918839885556187200) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66527500640313) (lf 1130514570298343492) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 954862087049461892) (lf 105565196386356) (lf 7453277329477995986980) (lf 954862087049461892)) (node (lf 105565532897460) (lf 810742499382820908) (lf 105565532897460) (lf 105565532897460)) (node (lf 1558297154224275530) (lf 8486529206778466173004) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293467) (lf 6125057697579801018376) (lf 3293467) (lf 3293467))) (node (node (lf 2885984291) (lf 13691240524) (lf 7969876242132420296752) (lf 2885984291)) (node (lf 55531042054213) (lf 7527136372163099492404) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 1130480481410842632) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342663) (lf 7969660049559096819724) (lf 3342663) (lf 3342663))) (node (node (lf 10994736881380184383498) (lf 7084369465202851627036) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 119310502109321) (lf 9150503894947532996662) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438324327) (lf 1130514567479771162) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473785) (lf 7305604288900155785236) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548875) (lf 16107044871) (lf 6494001592850987663380) (lf 548875)) (node (lf 130304007577771) (lf 8412634117704157593628) (lf 130304007577771) (lf 130304007577771)) (node (lf 182524098199620) (lf 1116992771602710582) (lf 182524098199620) (lf 182524098199620)) (node (lf 811091) (lf 1103503965503078436) (lf 811091) (lf 811091))) (node (node (lf 112160656171140) (lf 102265050841116) (lf 7305658335394219212826) (lf 112160656171140)) (node (lf 1098979476296319124) (lf 1026930672914726952) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232775721031) (lf 1116998268758081600) (lf 52232775721031) (lf 52232775721031)) (node (lf 1040505) (lf 5682227753418909384712) (lf 1040505) (lf 1040505))) (node (node (lf 85231410240267290920763402) (lf 12214681654) (lf 7305703377987562766374) (lf 85231410240267290920763402)) (node (lf 69823350956091) (lf 8486403088396713525292) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832803997) (lf 8855473099850629562452) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 7453250292487068925960) (lf 3195179) (lf 3195179))) (node (node (lf 99517413499013) (lf 136354072559706) (lf 972878681561825336) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 8855392017465150701620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108012517094375590) (lf 1130485979237498892) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3227993) (lf 882782497342226444) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4630585349) (lf 8456044555) (lf 7969876226739257507860) (lf 4630585349)) (node (lf 1958065) (lf 85770363551772) (lf 1958065) (lf 1958065)) (node (lf 121509793800333) (lf 9150503897146556252218) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 1130507971483648042) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 12482723880) (lf 909820588183601184) (lf 1204243)) (node (lf 105015777091735) (lf 1026938369496236072) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571270) (lf 981894677043822664) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211529) (lf 7010429355525432049672) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 112163071557696) (lf 7453376409769309945894) (lf 15944730714125)) (node (lf 4362592305) (lf 8043744281021662281772) (lf 4362592305) (lf 4362592305)) (node (lf 1810649) (lf 1080981565830152278) (lf 1810649) (lf 1810649)) (node (lf 3424565) (lf 7305766411889671651336) (lf 3424565) (lf 3424565))) (node (node (lf 127005875298467) (lf 16644030584) (lf 972885278631592004) (lf 127005875298467)) (node (lf 127007083520195) (lf 98964503085108) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500738633) (lf 1130493676355878932) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539301) (lf 7453277316283856453644) (lf 3539301) (lf 3539301)))) (node (node (node (lf 73735) (lf 864793387331960839) (lf 693636812966674454) (lf 73735)) (node (lf 11216124835161333661712) (lf 819754091852234792) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6107603027) (lf 1080966173606936634) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 1130512370469748792) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182836931262867980292) (lf 109962706092076) (lf 7305658340891777351716) (lf 10182836931262867980292)) (node (lf 66524279136309) (lf 1080990361923141672) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441764553) (lf 1080973870188331080) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178773) (lf 6272586614173472079880) (lf 3178773) (lf 3178773))) (node (node (lf 4228112411) (lf 13422641224) (lf 855777394668585002) (lf 4228112411)) (node (lf 14161584323) (lf 94566456573996) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727339076) (lf 125352782151780) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3309887) (lf 5534689831825006821388) (lf 3309887) (lf 3309887))) (node (node (lf 57728185999397) (lf 8412490002516081475612) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166948361) (lf 8043645207327418089526) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177933) (lf 1130514567211335702) (lf 16175177933) (lf 16175177933)) (node (lf 3309935) (lf 675621310113693716) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13422895236) (lf 1080983764853276683) (lf 7969849206241004863510) (lf 13422895236)) (node (lf 12282388643) (lf 1035930175722176552) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522515988) (lf 9150539929242110165056) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905708437688) (lf 1130514570432561222) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10256632915856606773254) (lf 117659824472116) (lf 7010591500505180471332) (lf 10256632915856606773254)) (node (lf 136352328261812) (lf 8412535047308448284716) (lf 136352328261812) (lf 136352328261812)) (node (lf 122610245066907) (lf 1026932873683042380) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 7010501413119470108680) (lf 3178785) (lf 3178785))) (node (node (lf 12013838499) (lf 126458065109076) (lf 1071953475720249392) (lf 12013838499)) (node (lf 97926681115941660810297348) (lf 864790092957876276) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029942616103) (lf 137997836353544) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162443) (lf 6124994649384040972300) (lf 3162443) (lf 3162443))) (node (node (lf 102815948431523) (lf 7379535384781250838556) (lf 102815948431523) (lf 102815948431523)) (node (lf 50033081294923) (lf 8855392018564662329398) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503521126143666995278) (lf 1130534358689366042) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3416479) (lf 747678904554356756) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864776894657298439) (lf 7453232284685629177876) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 8043735265026314502172) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980293) (lf 7896071256936496496698) (lf 13758980293) (lf 13758980293)) (node (lf 2023669) (lf 1103483074916057126) (lf 2023669) (lf 2023669))) (node (node (lf 139275) (lf 116558702215196) (lf 7969885237237047148570) (lf 139275)) (node (lf 1499191) (lf 1117002666804314152) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 1116998269160849472) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 991297) (lf 6272523563778688778248) (lf 991297) (lf 991297))) (node (node (lf 102814874558611) (lf 105565599039546) (lf 7010591501604692099110) (lf 102814874558611)) (node (lf 11732417495893935570974) (lf 8412634126500250615852) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 69825364451407) (lf 116556689129556) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375405) (lf 7305703361494888349704) (lf 3375405) (lf 3375405))) (node (node (lf 810742502000967812) (lf 131956697071716) (lf 7969876249829001691198) (lf 810742502000967812)) (node (lf 8412670172896167501956) (lf 963869283418030132) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755045) (lf 1130494775330652172) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440987) (lf 6272631652368769122316) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630683653) (lf 94565113888779) (lf 7969885233938512265236) (lf 4630683653)) (node (lf 1564839) (lf 819749693805658152) (lf 1564839) (lf 1564839)) (node (lf 6375989323) (lf 963872583295090746) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 1130522265135022122) (lf 2040053) (lf 2040053))) (node (node (lf 10134659219) (lf 14227767336) (lf 909828284765110304) (lf 10134659219)) (node (lf 135802102669463) (lf 1026940568519524392) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 1026930673317609544) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326217) (lf 666607518621007880) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 125357211287616) (lf 909818391173873702) (lf 86322065875085)) (node (lf 106115691389105) (lf 9150566939844758159404) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 9150612001129799385178) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 7969876220142187741192) (lf 3359031) (lf 3359031))) (node (node (lf 31338833174565) (lf 918820090991149084) (lf 8781560015069509140550) (lf 31338833174565)) (node (lf 126457260597442) (lf 7379535399074901999670) (lf 126457260597442) (lf 126457260597442)) (node (lf 66528037642281) (lf 1130507970007253012) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539303) (lf 7231952416195958210572) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1122313) (lf 105561572507659) (lf 6493992586751244533782) (lf 1122313)) (node (lf 16174817457) (lf 1035926877187244072) (lf 16174817457) (lf 16174817457)) (node (lf 14698586323) (lf 8412616123096857378880) (lf 14698586323) (lf 14698586323)) (node (lf 16712130775) (lf 1130511271360757822) (lf 16712130775) (lf 16712130775))) (node (node (lf 117110136283283) (lf 119858310889516) (lf 8781397866791225835556) (lf 117110136283283)) (node (lf 35737953542185) (lf 136347495776296) (lf 35737953542185) (lf 35737953542185)) (node (lf 136903762043081) (lf 954875278302806092) (lf 136903762043081) (lf 136903762043081)) (node (lf 3162391) (lf 7969687068957837836296) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 116561923440716) (lf 909820590197129258) (lf 6375858207)) (node (lf 15235342531) (lf 7084369478396991160372) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727093284) (lf 1080990361923174502) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3195205) (lf 6124985642184786214924) (lf 3195205) (lf 3195205))) (node (node (lf 57727649128457) (lf 774704906270769180) (lf 57727649128457) (lf 57727649128457)) (node (lf 12101532535098123517960) (lf 9150449851752004452406) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906480301) (lf 1130493676758532122) (lf 15906480301) (lf 15906480301)) (node (lf 3391859) (lf 7969669061156398088212) (lf 3391859) (lf 3391859)))) (node (node (node (lf 614411) (lf 1117018059967332363) (lf 909809595080851478) (lf 614411)) (node (lf 6863008549520194945170) (lf 900825483422728232) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311307530437) (lf 9150548936441364922432) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056411) (lf 1130534361642156102) (lf 2056411) (lf 2056411))) (node (node (lf 84023517546408279781031942) (lf 131953475846196) (lf 8781478931584518651940) (lf 84023517546408279781031942)) (node (lf 1414164371814629402) (lf 7084387488397454164012) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956933029675162) (lf 112158642618444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293473) (lf 7969732104954111623176) (lf 3293473) (lf 3293473))) (node (node (lf 12013887651) (lf 14228111444) (lf 8191210153817619808312) (lf 12013887651)) (node (lf 125907840311491) (lf 8412616116499787612212) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 1130500272620437512) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457357) (lf 6272586616372495335436) (lf 3457357) (lf 3457357))) (node (node (lf 26941055131685) (lf 8855274910680699322396) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979607107) (lf 8855401025763917086774) (lf 58829979607107) (lf 58829979607107)) (node (lf 16108085478) (lf 138000520839200) (lf 16108085478) (lf 16108085478)) (node (lf 327691) (lf 891794094777696276) (lf 327691) (lf 327691))))) (node (node (node (node (lf 1335443) (lf 94560953106443) (lf 792714905257377812) (lf 1335443)) (node (lf 792728653582860428) (lf 8043744272225569259548) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886871749) (lf 864793390150582330) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007219) (lf 1130512369261789222) (lf 2007219) (lf 2007219))) (node (node (lf 647199) (lf 126454307012636) (lf 747687700647411744) (lf 647199)) (node (lf 65425170161703) (lf 1026932871938015272) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610110881943) (lf 9150503904843137646664) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195139) (lf 630578721601978376) (lf 3195139) (lf 3195139))) (node (node (lf 102265051635858) (lf 119859250413626) (lf 7969822193439333613606) (lf 102265051635858)) (node (lf 106115691405495) (lf 918828890439909420) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913148743045081579550) (lf 8412697199984778100822) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522861) (lf 8781442887394336833544) (lf 3522861) (lf 3522861))) (node (node (lf 8412526040113556504708) (lf 131956831289446) (lf 891817186803892286) (lf 8412526040113556504708)) (node (lf 56630151028807) (lf 9150566944242804670516) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243913) (lf 1130512367516958732) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277151) (lf 738667311682322444) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221568645) (lf 918833285130780683) (lf 909808495569223700) (lf 13221568645)) (node (lf 1450033) (lf 963864884028997672) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 9150611983537613340730) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 1130507971886301232) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 15435874344) (lf 972885277557686304) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 1117012562409111592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 1035937872572366920) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 6493929528659879837704) (lf 3260685) (lf 3260685))) (node (node (lf 120956816408716) (lf 136352327729216) (lf 8781650069469870669862) (lf 120956816408716)) (node (lf 106115624272048) (lf 9150611975841031946284) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789603) (lf 1080983764853407834) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 891787499989942280) (lf 3359035) (lf 3359035))) (node (node (lf 26940786663433) (lf 1026906483658653724) (lf 8781650087062056714310) (lf 26940786663433)) (node (lf 1646665) (lf 8412553067204515938358) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 1130488178931875862) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391851) (lf 7453340366678639755276) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79791760605864921497911300) (lf 112157300195339) (lf 7305658333195195957270) (lf 79791760605864921497911300)) (node (lf 3691421747) (lf 864791188308672552) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 7896125303430559924288) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 1130525565012131902) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136283269) (lf 131952938975276) (lf 765702103586127908) (lf 117110136283269)) (node (lf 106115288719541) (lf 136347898544168) (lf 106115288719541) (lf 106115288719541)) (node (lf 16711885001) (lf 8412679180088710447180) (lf 16711885001) (lf 16711885001)) (node (lf 3293463) (lf 792708304429383688) (lf 3293463) (lf 3293463))) (node (node (lf 1297071879269629968) (lf 126457528238156) (lf 7453313364872084783152) (lf 1297071879269629968)) (node (lf 1613893) (lf 8855256909476329340980) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 1117024657037197418) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211591) (lf 7010429357724455305228) (lf 3211591) (lf 3211591))) (node (node (lf 1400875) (lf 8486313007608072929308) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 900819989488533558) (lf 14564270279) (lf 14564270279)) (node (lf 69826572574827) (lf 1130504671874973722) (lf 69826572574827) (lf 69826572574827)) (node (lf 3252619) (lf 6125012668180596998164) (lf 3252619) (lf 3252619)))) (node (node (node (lf 80999653353768227677749252) (lf 136347495776267) (lf 855768595756744730) (lf 80999653353768227677749252)) (node (lf 11363446580124630417428) (lf 1035933474257109032) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 119311307415701) (lf 9150566950839874437184) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007277) (lf 1130534361910591562) (lf 2007277) (lf 2007277))) (node (node (lf 117659959222418) (lf 105565330604086) (lf 7969876235535350530084) (lf 117659959222418)) (node (lf 105015911211163) (lf 837764097147093036) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810651) (lf 9150548947436481200212) (lf 1810651) (lf 1810651)) (node (lf 3227943) (lf 6789149491433807593480) (lf 3227943) (lf 3227943))) (node (node (lf 29140078370853) (lf 14362165334) (lf 8191237175415384080440) (lf 29140078370853)) (node (lf 125908377215173) (lf 8412634130898297126964) (lf 125908377215173) (lf 125908377215173)) (node (lf 127008828350631) (lf 1130512367248523272) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391829) (lf 7305604284502109274124) (lf 3391829) (lf 3391829))) (node (node (lf 11068262641749675245580) (lf 8043645193033766928412) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 99740291233317385788735498) (lf 9150566945342316298294) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210993) (lf 138003608223776) (lf 7584210993) (lf 7584210993)) (node (lf 13422362635) (lf 6493992585651732906004) (lf 13422362635) (lf 13422362635)))))))
set_option maxRecDepth 524288 in
private def p37618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c19486a3064e1bfc14b81aaa5e302ac0538d7525d63662977d2bf1c7213940a8807700a606840fa86a1014202ac0538d751b324b741f092d88d4307d403b80530d8a1b1c35086a30dc21dc437f81a90022005408883f90252102c03e80931b314bb63f6870ea5d700e4974c3e100cd4aae95586fea5cf014c96452e58bbe34f25a2ce211b024b24055920096872d0c5a485df16894b8e0a2812d25c3028404092df8d861fac35c52dd8072023296dc679188e177c62152d980ce4b5e33e803900760502953c439087a39ba354c6fb0e061a7435486ad0eca4a9a96ac6a325a71b1c05052d181421b0c363869d0d461ab43b092a7a54e017a967c7df0ec14b3638187a10ec94b2e02980551c3d4b260b481a8a58f390c962c57306920eaa961c67724c94b0633c862d0c420b0c1a08326a57f19dc2568528a57b19dc21c843d169739149048e42968b2d1495e8b4a934b267c4d685e713494af62f38b52a577482473952b99bca48246f352b780b6000c0774daf80ca00ec01e8daea56b01fc12592b38d764ac63f68722a55f00ec03252a9a5520282727c7df0db5322664a8c8d0bce3222198cdfb0662393a956c6db25571f7c36352a98d9247f407747298d521ca2953c00707494a9603980751bb54a8e6ed814d1b8d4a863f586d6a53f014401680a92537016c926c0a1249a1ab2372c7cd0dc94a3e33c81e114ea179c537527f948e29342f38a44a4fb0f641c8526d807201a2353c2ad064d041e94781070d4e19ec11f8e558466088234dc0530cf2028492886c706521a8c19386ff052e069a083c2371c024a6c35382171c9a4a7c6c480ab042238f4714816900a649b493e8129251237bc021808f00ea07d433c8e55064e0ca412587210d3a10a420e869b0e1a39b473f81e3005e0d1c0838016a4eb49d437d526da5361a9c10b8e4d008608dc71481bf24d949f6700927d253e362293ed29b0d4e084471e82371c5205a410b8e4d00ea19e472a8327065249fa72ad29b0d4e085c72681bf042238f40b48053015a07d414b81a724fa1bec6e9869d055e1c8472a833104954a7e94d804300c94a763f586faa5371a9c1169296a4e749cc36b52998fda1b8294bc67b252308cc111528d8fd61d7292bc0a10dc2492e3f686c48d4f380492582331c7a1a9c943928d057238a40b482971c02495c72a9291251e014c0de8331034e056437d87eb0ddd4a560ac80a12527493437752919c0202b4947c22d1c994a3635392870c5a1884945c2370585492e0949289249637ba944c6790cee048a943c67924b20c9a942c69d0d5a016a941c0a10d8649ce34e86ef02b51a9e35382331c7a01d433c8237045a38a4726816903ee07e47088da7008602340949273064e0ca4700927f24d94a0605b80faa4ff06fc056925700a6056437786f30d3a1a8c36186fb0d6202840d4806300b615ac1cf802f1cee47b4736527d80a6069c37d869d0d5a02ac92b927d0006016a93ec053037e03bc0d3927b8dba1f34380527981de016c93bc6d724eb1fac3565273855a38a435382331c7a19e41168e4d03ee07e47088da7008601946c481bf115e078446052718de249be3f686d0a4db01946c446a78d4e08dc1168e291c9a06fc0da8d891c2249ae01e8064a4d3102c1fc52678fe21f52932c41d0809498e35487028d4f293435386931471498601c80648f7f1fbc3df46a78d4e496611683408d4f0ca492c83371c021a9c726525f845a0d0492ec2af01f5496e38180a10d521b2a0d0c6790cee494a0ccc199003606821f3c3e700d5496670092578cf219dc0a281471bde494c6e9525582d2069a929c0bf024d4946125924f81421c84926c7eb0d851a9e33c8677015a092c39386a70dea0574094924b024637ba925c129025604b46de8da72493010404652478cee10ec21b92459cee482473f524394961a3c5265241803a48fe0118196a47b00fc8f4523b8cfa18ac30c837f090548e633c8677024d48de8f684b4a46b1a545a952338c5218842c5473d8c760dec28684828d571aac39e5225a44a1cfa918c63b09a219c2917c17302ea18d2916c63709ba19b2396c7ef0e5948ae31e8265051d48a632c863705c619c2913d1f900491cde3f88736a44b1fc43955223889e11ba3ecc7d90c291e063f28780a44318dc33747478f361e8c3a3521f8efa1e563f88794a43b18dc3364789892e1df43f887888e5f1f94397521b803e00842a252198c7215843408482a42f193418882a0a42b12f4909c44d08d9484600c8021071d483e1828233060d483625684a70191482e1a98400a4130d4c2045207816e0382902d2050b2a16a4679520599f2165c678520381c2007c0ce5201849a1bec3f58720860f19e418351ff876e196c1da51fd8f9a1b728fdc267051947e60b781710c69119e05e8466a08341047ec8493207119ce32a86728f3b1fac3ce51f7816e038a33ac4df0ce947d62eb8682a3e718dc33a44b78cf2312a258c4b70c4a12c28f8c52b0d0547be6c084e51b09479e1a691e6a3db0f641a583b6a3d70f841db51e987ca019a8f3c417080147961f083b4a3c706540c68024a3c3144434147a78fde1e9a8efc62b0c3a175c8eec5090d05476e1f984eca3b318cc30e80d9051d475e0638120a3ab18bc312858f047216228e9c45908b600928e8c45309cd473e0d282d103b5) (ReplayFast.packedGroup 6 0x26a240cc67912491fce33c8337064d0a8e33c8925121e4d6449d82a3250e0cea151c8c10c5218841518337046e08ec34681a50b162672151c7f3054637845b58e3f0cee19e409381230cfa007c00c80b91032065a5b5c23f0679206610b81428fe70b9439dd33f13511a3640c8e1485474d6446086190c5a0a8c14682930d1a1cec70483371bae377439fc1cb1bd91cee3168619052638246f0468d85da0b9449d42a3a6b2230430c86290cf619e434682a3064e2dac70381830ac6320a346c8c1059a23d2151c9a90c9a098c46086190c5219ec34782a305ee1cfc3a187f10fca1cac39d827b0542060c0dd81b50d1a158c6a6468d8c3218843378e61066e392a151c9a90d1e2eb43268263118218a431082f70e861d243f287530e761fcc15182a101da068c0d28b9717521a342ed858a972f19dc5cd86210c56144c28a9357172d4d6634989a8a6af135425953559c9e1c429a9c6cb01414d466f081a11b951dfe3f7877ea69f098413e534b84c20bda5eac3290cf22f549a584b697ab2f54186831519212f56605830f17a94d3634c8d60a6970c445e1534983d21c4438787df0fda1bfc391925525920c442b5934784a217e42fb53458d2a35829a1c26104f54d0672d84391cc54cf633c933ca67f1a3c4d3533d83e64cee00f9238a6730f44017805ea66f1a5c6b153358cee19e405c813702494c96131831505ed1b4636887ed0d5d291e11d8107046e291c9924e539bb617046f34a47846e291c0de81d51c4d291e11b8a471c32070472951efa3de35b228cc10d0a3237aa996c23f06812cce59b851516654c4e5268a410a2a28fa523ca4726254c6e21d843726354c4e11d8818a60707247014e09817248e26d6cdad1c1236340958d909c1304c40968daa9b5b36b46ea812f1b25291e11d869d148e3824980d23924ff0064032524b9bfa051c6e74e0980ca006492e8e0c968709849894a479686291c0df932c96871a7408382331b2a38245a14e0da60636fc0a28dc09c13041c119869d1b2a17040d186770c5218840d08e0d02a205146ff8d6f0a5212b40df8e089c1b068c33b86290c4235b46f381bf241238262c9927e9b2b37d40a281471bb606846e34b438346014c33b86290c4217045a181bf24fe29342b585930bbe48245a24b438cee35ac6c0814d081235b401092388d3b08fc34e482983ca1c36050924b0e1d1a8e3f5870c8d3b041c40c931700a608dc3148621105202b43519335168601dc05086c30d3a1ae499785931c1a009c01c803d007e4a5c1198e0524fe06d46ca8e09081a020a702ce0526023662706c0650d452d0e351932f103208dc31086290b26041c33d867700ca007401c803d252e181c73a8b430812383299ac6770c56188421f843d265e39cc999c529266314b425a532f87c201b2975c43d08724c2495392eb1b411a8e414810710321a8c9978439087a4c2a997c107103220a435180ad046635d403a869b265b07046c346a3837e1fdc35188c70bd623026f8c6771c6a482471946a3837e02b402980a10d861b1c34e86a30d5a1bfc02d88c7118200142f381a88d37014c05086c70d461bfc361869d0e4219e40b492c924aa1a6c2b58297251e0c9c56c83290bc60942414c81900a6041c11b86770c5218846f893071ade06fc9968dfd2412164c6fd843d0ae620a45668ad30466177c6fa928f249d4cb602980770872028436186c70d3a1a8c39086ff265a08cc6fa532d80a619e42e0925525922b6414b85e3064e0ca4128532b8cee1014984840b00520202994c1690ae606b2993c05324aa06ac2b98e32a61f1f7c37f4e0da61e3832992c6290c42162c93f4e0583fa07e47024df180ca19f400c8039007a00ec91c92971b2604fc6f88dad1baa04bc0fe81b513614c5e33c82af064e0ca41199317015a029c98392611b254c5e0d092a50cfa4c5c6ed8df501f6006405b80651b6604f46ba812b037e2222991c6f326431f7c3585317a62e068433b80fb0032008403284091ada379c0df85c111814c5e0d0867d0cf219dc07d8019004202dc0328409027a4c5c34e86ad0dde4c846b48dbb037e17045388abb02162702990d2ff1ade04ac0ac531780a61b0c37d80a1087210f498581bf259217a42f68ad8a61719dc6c092091afd4bfe02981bf25fd206608382370cf24c5c990930b055e0c9c19482331c2603ec0d08dd91be6051498e867d0cee008405b84091b6204f4710812b0b82206494a530b846e4c8498b8dc52616051c6f9532180ea08cc709530b846e37140288107263a028436186c70d3a1a8c37786db1be64c2c028867901de0a5c193832902bd4c7e2e08e20a63b19dc21c843d263738849048e1ea633014405092ad01ed4c5e05580a71ae649846cb530b815e02d498553158cee123424a85291c494c4e13d922505ed4c463f8873e9ceb15bc2b98e74a61f07dc1198e34a61b02ac05392c31acd4c2e91c8dd8a61319dc9048405083a367a6abc56d1aad4c1e05680ab1add4c16647868f19214c0e0a3814d1ba94ac638792b104994c060fb8d94a5ff00ac02d52fd9c4215cc73752b3a566020a35dc7ed0d75493e927824ca5f74b0c6cb52f98cee37646f385732412379297bcd9f257e369297ac55124cf185493387a4a5e71a146a052f180860232977c07725e2014c95f8e390cf2054497780a124a2)) (q (ReplayFast.packedGroup 6 0x3a1490486290b2610241a68405248e0544039804f0cf2028436187eb0d5a4fdc34592c3010a312c62385dd088a313a042c073009e028436187eb0d7219dc202840b021602149958d971b3615cc9fa53f7809e38a473b8e4d1cda06fc01783c500bd4d2625b8e3d2692028c9c153c58052020a9a4c68b096e491c0398151009e028436187eb0d72188433b8e85241218a42c986792782384c2b98c4702164e0c01493bd01013a1627284b7248e05440398e7f27ee38d49e28e5b046e08b49a48e84a78b12dc2728e7f0d164fdc71a82f327894f3e2728e210d160bcc0a886c90f9a1d343cf831d052e0a749e7852327f3123408053f7896e491c0398151009e13941148e45015608c47108e7f0466396c34593f51cfb15bc73e53f581421b2c3d087cf0bfe17ca9a4c0a91bf94b862b68e7c9d0b38847228517837e1a6a25bc073009e19dc9708517096e482411a84091ce638e41a68e6b005e0f149618da5014608bc11c8e491c4a07e40b481bf03c6017c9908710896f145c9708073009e39ec1178239047608d47248e251cbe38e40558169037e053c9fa8e731d0a0fd49a484b69d0b013c050925b0d8615ac3f591ed0d5a39ac99c8e84a7eb10d492d85711d094fae9f586c2865f1c841974e67828a37fa28bc07302a208bc11c823b0a2e4f0c71f8e1b2766398228bc235047208bc272815125c201cc33b8e6724121014961841708120d0c9ee93f3088a013c2fb856b27e2387c72181bf0a2d4fc6027843b25aa4fc29f9c0ab0146366a9f8c04f0ec21bfc1d283c51c3a39040b481bf03514f76272815100e6013c9c18e2b1be2384c71880a3005210ec0df93dc9ccf08d411c822f009e38d47228e21015606fc28b85f90bea39f49d98e6f23da399c01783d100be1ac43ef8725065d4ece055843b0ae24eca28bc1690cf217dc2b581a924b61bfc28b87df189e1c443a581e3048a0c629eec3c527ba02829f7c3c525a14fb60df925aa7d71fac2fb872127d317e4197c32f04a14f9e6d0822327cb07e49d453e387464f8624680fca7bf07dc52352e1a5c24f7c11d8e5ea7bf0bcc11a8e38a5c34f7c970823b27854b869ef84e502160434039804f0cee10ec11d93ab1cb6028c014840508164b829efc2f327be08d49e053df85e610ec2728073009e19dc11a8e351bea4e0c20280a90052102c97153dd8d8e4c8402f53db9d0e12546e953d98c5618841cc84b90cee38bc6e38e391c7a12543458d24a7af4b0c6d253ab9cbe367427293aaa70738e46cc84e527054f566e98e63016a0bcc08a53c79bf64f1c95353d39b96373c9e8d3b527714e0634593808d9b1b3405053b785e619e49db53cf9ba213946e753cd9d0e139492253cb9ba610e46e753c99be210e471e53c7825a4c229e2c6791255491633b9244a78719dc72c8e5f2412139472d53c19be2139471c53bf892a03c2290c68b0a414ef62058404a777013c0784e538cde394c6f753b98b820ffa9cdd39b1c71288e33b868b09ca288a4f7c12d13dd4ede2e0868718954ed61798013002a04541fb81e8a767075c1e592d1809e4b429d8d2091cf54ebe3498d40a54f4a9c73b84351cfd4eb636180a0a7574b0c72d53a9865a0bcc57b53a78142493c36187eb0e424df471781f71c0d4e969528ddb02d2496a95cc677086e10ec95c53a38cee10dc21d8e5b2743482472c539fa586369a95dd2bb1cf54e761968c80a7371a2c2728520a6f715cc9bd53778b8230ea92dd25b03514bce2e092f28fdf19dc21c843d26ed1f5e3f787d70c294e661878a5ca6f319dc33c9379061a0c4461e53978cee19e45e78c81062a30629cac7eb27271bbc0af5391837e4e3e0e38e4aa71b1ac43ef86f302bd4e2e02781b9005a016a9c4c52d1cb94e1e05481bf24f14e163e686f502b54e0e9618e34a703170473d5335805200ac6cb93351b614dfe027802f07a2017298dc67726354df61968250a6f70f141d25279809e4adc3d08703034e00440029278a56f013c35a86df256d491e21f9246a5574aac0d553798cee19e4600830f17794dde6fe92091bf54dd63e6874ca5270284949815ea6e738fc14e8dc88e2b1e8438a536fa6de37ba9afc16d26bd4dc624f80fca6df0bcc71e47598fbe1d629b6c16d04454dae1148e12a6d302dc92e47678ea21d9a9b3c7a10dcd4b7e96f80a0a6cb05b40cb53638d8a02829b0ce2b05e638fa353c6790d4d4d7e33c820b03e54d769918158a6b71a3c6a95357809e028c03f805d267f4c8435e4ddf85e6078a641c07503c5206640c80a08e7748e405c81428cdf0a8c641873b0cdd1d063f787409753013c054814702b203bc492ce4f0de519be310861913521a3c337490f854623045d48ddd121e35b40e981bf1bbe37641568de1067a2492487c90f255e36aa5d4c90f1b564abc4608d6d267e2ea419b935697534cfc151862d0c422ea439d82c0975323045d482a311820acc9ab53598a2a26a299fc22d267d4d5e6ef81d91bd94cfe6f089258cf22492360c7150f421b02648c69119214a1e10b92f0921f243c641c9a90d2624ea5d4cdd9038e37b2492c9a9124a0c3c49d490f8546243c39dc2e30e752e5e47a8b6b92e20334450490f8546032c48788c10c3218846ef88f505b619be33789a6921f186431682df051d1c2639887d30e1120663e686c885472064151890f062a) (q (ReplayFast.packedGroup 6 0x28436387df0ec21b143f6870f0dc2021433b93b50a5208bc718c48d278a0e8a70ec3c91d052ea60a7808500e619dc33c8ba924121014204840b00460d3470e89fb046208d40f9822903ea38c470f8e431cca06fc017930925664fca718c677241210f4736939f27ee00bc99f808293f719dc204834d080a0fb418581050cfa37c4718843d078a38f496184411b3204fc1178df5067a04b4715832d13f5387633b8529091a10241a683432412013c71b8231046a08a405086c30d8e1fac3ef86ad0ec24fdc70e93f91c3d387602783a307560f142b98e1c9c6f19dc204834307da013c6f88e3725aa1d825d4c14f010a399c5d4937b087a4a9c21c93c9257e08c49e5931d053a37f49c382291c894dee0a7808500e6013c33b80a10d8e1f7c3b086db26f608c471a93f11c664afc9ff8dc6a7e308c41a48e37809e19dc294848d07460f2471b537b975202149f7822927e202140a78073009e028436387df0db64deca00c04f0cee387c95f8dc527ff14a405a93f5891a03c29bdc04f01421b1c3ef86db0d861fac390830b0cee18b431086790a5212349fc92bf058e03d40df937b03e607d4125824d17aa17742ef93f4a6f71b1c3ef86ff0d861fac356804f0046058c0b681a9034e15ac14e83b71b860efc9bd40f5809e4dcc07a8dc8a7f31b1c3ef86ff0d861fac390804f0cf2390c0df93f303ea07cc00f8163034e0a5c14e80fb1b994fce125832d1bf54fc6039814f009e028436387df0dfe1d841cc93f11c424bf472281bf035206ac00a8297053a0eac9fc8dcea7e301cc02780a10d8e1f7c3b0867706924ef4294848d07460f24711c52d1c454ef61a4804f01421b1c3ef87610cee4ef29f7c073029e013c05086c70fbe1d8433b8e351c264fc471992bf27de371a9f8c04f0cee0d249dec57327574eac1d54ba9810a399c185862d0c4219e471e8e7f046238a49de92a707ea4afc1638dd317aa02d414e8e011786042c5d453bd9c7a08c4714814f00e6013c33b80a10d8e1f7c3b093bd1cee4afc6e993ef8a5202d414e93d7891a4c629dec349277a4f161e4852d1d054ef6027867707464eae24685289cd708a471e4e678472053c1178e671cd64afc11a8e131c56371c97dc1bf1d0b0a7493c4e6b9cd61b2e21a86ca9ccf053c039804f01421b1c3ef87611cce39ac33b8529091a053c03992bf046a384c25b8dc69cd708d47194e678cee14a4246804f0d960d241d183c9046a38de2968e368d9708d471a44b7816a0cbe14e9318810b19dc25b8085065e48247398e8525f629c472f8e671d0e1b2c21e8073009e05a411685731cd6496a538d2fb00e6053c53852fb81464f5a538ce870cee4824739843d009e028436187eb0d7229c472492c327063692538c677241229c47438e73087a013c05086c70fbe1d8437f822b1d0e39cc21e804f1c4a05a42b981ad07520a5c14e848d02023742742c4b7010a3a1c33b832f241239cc21e80731c7208c4712857325f608cc72f814f1d094bee0428e39015608a47244e85846238945388677241239cc11492d11cd706fc7244a718cee482473983c523ce39aa197c085065e02a46ff474d9c4a3a1c31486210cf239cc2c985198ae6310a197c4b7010a3a1c73d8439065e397c1198e390b821464365c2371c49146625b80851d0e08cc71c8073020a19e41168e49037e2b6434d851914e10cbe25b80851d0e0cbc11893b71c710cbe25b80851d0e10e4039814f009e028436287ed0e1e38941978e390b820bcc0b481e8865f021471284b71d0e10e4039814f009e08a472481bf0bfe028436187eb065d021625b8e85010a4bec365874d014608dc9d5474d810a12dc74292fb0d96491c0a88073009e19dc05086c30fd61ae43a682371c7e4e0c9d5474d84564bea365c15100e60bcc11593f30cee10241a68343004608ac0ef9209248e013c33d867901424ef436386c90d961a2c3ef87cd0f421d843a687cf063a0c64961822315fe4fbc2f993c5048a390a9f7c2970ad606ca9e2c04f0be60e9412283c51c814ef6923804f01421b0c3f586b91c9a19dc9cf938383f24ef49e2537b805a017a97dc0851d0a12dc97d937b01464eac11693f2a6f712dc742808525f6398c33b8409069a0d0c904924702a201cc02780a10d861b1c3f587df0d5a1d849bd822d27de4fc42b98e150d1a387470c802f078a074c02f537b896e398c02793c31c364dec72b52fb8cee10241a683430c4248243148593248e0544039804f0cf20bcc9c180a101464c249cf868b188e15cc97d53838c4218a42c981510cf21b243e6874d27061a2c18e8c4714ea06949fece1f27f715b471353838d921f343a686c70fbe1d8431086290b26491c0278e291cee39b49c183c50a2a0e8a9f7ce631cb2387c28b8e42a70719e4623831d034a29d2042c085270608c411b8e2ea70712dc0428e631d0a491c0a880730cee4e0c119822908124f0c70d8e3f069a15cc05581bf27de395a9eec5df0bc64b6c0858a289cc7041c7315383810a38bc7428677045a10241a693dc810b3a1425b924702a201cc02786770cf61014204840b004600741a1834d010a08c411593c11c6238ac01783c501564e0c05080790d86088c3f586b90eaa020c1b68e052693151c0cd40859d0a19dc20480230cf24d2411481f3010a4fce96193f2810b07d425b86210cee) (ReplayFast.packedGroup 6 0x1486959814f010a1482960c12d144539ae0a78073009e028436287ed0ee21c3c37080851cd649141798169276a0fe408981e3081601f409481f50126369a711c0850cee18a431086790b2629bc7118573187234f4179868b256708a471c4e698d164fec69e4e23810a19dc33c8e871cd60bcc706c689187931263af8c458fda1dc2537c6770cf239cc73b868b187a0bcc1148e328d37013c05086c30fd61ab402f800524b514969798e2e87531a2c29243319c5215c4744410987320e8c1d483430692309c97e8e7e810b042404280a9015637e41168df6810b021411b808514de042433b8e59241208e49a08c44810b29bc33b80850a52123408286791892176c7118e690a5a0cc490492bf1c1a4b04346869b0fde4af49e580b5270e4eec14b86d7064e1fac19493928d3701cc02780a10d861b1c3f587df0d5a1b6c11992b3037e1a6c02d8dc7000603c2959cdc9255b02d49dd43318c4218ac70f8dfb1c8612d40a281bf262e0cc41a088b09cd308b4711cc490bb629bc08486771cb231149049340989304247318c490476398a624c085021219dc2948a6f091a01cc70d8e591bf2482495f8235028a396c6e58e2f188a0fd405a816927761b5c36e87eb0f9a1bbc389815b021607a2622ca6f010a19dc294848d021201cc0278e59257e372c05a814d185b028495680f094df021433b8529091a0424039804f14de08e47318237087a4e246fc83c9028a028436186c70fd61f7c356876100ba001c1d14a6f985a0e64084808500e6013c31486210cf231147318593087a2ea43b087df0d8e02840a2810d1bee37cc2b981bf14dd31160428109189230b462284350cee0424082867d0cf608ec11a8e3f1cb638bc96184051b3a088c09f8df9088204b40fc89ca988b02140848c4518930f2411d9388988b30b404286770a521234039804f188a028436186c70fd61f7c356876107460d0c0038349184e017c72281bf1c4131160848145047637e2616c22b02120214039804f045e398c21e8ba90ec21f7c36380a1028a08b46fc4ba9887a0e6433b8529091a013c5d483430692309c97e8e370751309e33b8408975310f433b8529091a013c1d183ab079215cc7114af9959e2b542f38adc93ef2b3456785df15a5186633c92db18890426042862d0c4219e41858109015202ac0518df707de0bcc30c822b261237f46fd8df3257e08bc1638dc11c0227be14e85c11785186608480a90146364c0558df707de0bcc11592c3073218a43108679045e164c6fe8e011be6170428c43ef845237d2084c6770cf619e45d481df05e60fbc1f69209021218644f7822b1c864c2411c92b300f207e492285eb04462bfa4f7c6772412077c082867d0cf619e44f7822f1c864c2403c81f9044637ec09f812d139127be33b840524120fb4082867d0c52188433c92450b264c2403c8445278e04fc4fb93dd13f11866084808507de2ea4179843d0c32091633b8409069a101417981df061619ec33c822f258614b4222844104460cf44f78bd5184e2be41228c1097ab0f241e28e6893df19f4082813f0cf239046cd8df7078a27ba30cc67708120d3420281050cfa19e4736841d273e0f142208e01027e27ba084c677010a0fbc294848d08120d341a18405081648245d4814f00e6013c05086c30d8e1fac3ef86b90ec21b6c30c8e65005e0424a00822b1c864c240fc808282130fbc33b808508120d3490483430a5212345d48073029e013c05086c30fd61b1c3ef87610c32399401786c50fda1a7c35c8169002e04249954619809e0e8c1e483c50a5a39a21f7cba905e6053c0428073009e19dc30c8529091a30c41f78e6f257e373c05a80f10dae1b743f587cd0dde1c4c5ea8dfd02be0cb41158e4497ab373c185862d0c4219e471082c702d20a740f48bc524f217ac0df8e7f045e39121f7c0851752186461882f3029e01cc33c843907de0fd46168bd5047230bc36b86dd088a1fac3e68e0118921bbc389822b02be079c1228e4c97ab19e4185862d0c422f5411792a71cf238a495f829d058e2f0a5eac30b0c5a188433c92b3257e0b1c5ea833d183d4ace18586791c8637ec19e8e31865a307a618c14f009e0e6421a92a71c6e37f411782391c8a38840df832d271a018a30ccba9029e0214039804f0cee028436387df0db638c430c93b71cde4afc9ff8dce8c3338c4039814f009e028436387df0db6021433b8529091a30bc11c94010c3212dc73792bf1b9d30be33b8529091a013c73c8c21816a03c230cc677010a14a42468ba900e6053c02780a10d8e1f7c37f86db0d8a1fb438782f3061618643108679280205a40f483f3096e39e41178e810bee14b42228447067a19b46188c2b1842304c61783110b4649540df8e4a9d03013c2b5939124b539e673b92bf1ba512de0a78073096d38c65d48073029e013c05086c70fbe1d8404286771c624edc294848d1c6e4b841d44e37879214b473c4e319c6e38c411c8e7e9c632ea4039814f009e028436387df0ec21b143f6870f0dc2021433b93b5047238c42944e379c6e2ea4039814f009e028436387df0dfe1b0c3f587211d0239fc7108e45037e4b242b593e90bed3a065d48073029e013c05086c70fbe1d8436287ed0e1e1b840428677276a14a424683a307960f242968e809c6f38dc1178e7e9c6f2ea4039814f009e)))) (q (q (ReplayFast.packedGroup 6 0x4f5269ec1091c3a01cc0278b3501421b243e6879f0d861fac35680f5010a34f472c8e1b037e48cc8f68e57005e017c1df83cf07763974246849d0a3e397a69ec1091c3a01cc0278b3501421b1c3ef86db0a42021433d8d3d1c5250046a08e249a7b042470e8073009e2cd405086c30fd61c8407a80850cee06fc7018d3d0ad6388c5608e418cee19e42f385e318760c3c1284e2381ea06fc039804f01421b0c3f586ad248a39dc73991ed00be39b41df83cf07764aac7414e0382122cd407a8521010a19dc71e8df107da4fbc617868b067a4e746fa4d3d81421b0c3f587210cf2149492d829702c64de40f981f50495042670e8073009e2cd405086c70fbe1bfc36287ed0e1e1b8436187eb0d5a03d41cc81091a7a0bcc70d8e63037e15cc9644d3d8c4218a42c98521010a01cc33b8679187630f408a81131872004405981290bce078c6de93f703ea07e40248d3b811a369a084c621166a18a41cc85931c3a03d40428073009e19dc33c81091c3638bc73181bf0ae634e492d8d3d02c6177c5d4c1f303ea493a084c085166a188431483990b263874039804f01421b1c3ef87610cee04247148ba91cd23892084c085166a188431483990b263874039804f01421b1c3ef86ff0d861fac39080f50cf206fc70181090bf2493c12881f526f207cc14b8163034d042631086290732164c0428677021215cc7388d3a821301cc02780a10d8e1f7c36d876101ea042474393b31d11380e1cc86770cf238f4993857318720c5469e4b359c3a03d42908073009e2cd471180a10d861fac3568e031cb2386c0df81691d0247b472b93391cc1380e039804f01421b143f6870f0dc203d429080850cee19e41798c3d022a044c008812903c607d40fc81f71c06013c05086c70fbe1bfc36187eb0e4206fc92a8e8106224d1a711ce23046a38ba711ce1d166a03d4039804f01421b0c3f58721046a37c47098e23037e0efc72085f926fa37d2720c073009e028436287ed0ee2148404285f71d02112400a92689c3b053c0a28df8966b2cd407a808500e6013c05086c50fda1b843878e1d1c360bcc08a8113002204a40f181f503f207dc701cd9725e2380a70ec6c70fbe1bfc36187eb0e42013c0df925525920a5c2b585710bee17e412893791cc12cd607a82351c5e053c71183cb1c7503d629080850cee03d470e8e4d046e385459a8b4b04664ab47154b35846e385472686770c52188433d8679073215cc2c98d39187239040ef85c103c2391459a92c3044539061198e2a9c3b08ec07a4e0d8d5a018a07ac521010a01cc0278e3f029e383472680a10d8a1b1c3f687df0dc21c3c3b886db1c3a390c5a580f504624f4471540f59c7e39340a780850cf6385407a8e491a831a2c30386771a8218a43108d450bba162c69e4e1d8a4238fc0a78073009e383405086c70fbe1d8436287ed0ee2021472082311c56399470e83c914e214b47234e419c9a2ea47354e0d8472148471f814f010a01cc02786770cf2385405086c50d8e1fb43ef86e10db63904721823501ea4d847068e489c83148471f814f010a01cc11a8e2b26c2399408a811307920f1405780b30252391c7208db5009211fc0714b4b8cee2d2a346c1d3037e1a3470c52ad8b824e3c55d52ab891a128c25b8dd29ce701cc02780a10d8a1fb43b886e1010a009c0038003000a00a41fc81111ce6369c205812903ea0252739c073009e028436387df0dfe02140df9251034e0a5c9bc40f58cee14a4256848d01e939c69728d389cd70e6431086290b2619dc71f8e151c9a392434585731a793996039804f0a42028436387df0ec21b143f686e103be02149b08115015e004c05a83a327c23722711c073009e028436387df0dfe1b143f686e10d861fac39086ad010a384c71781bf0d36017c2b58003000a17dc08a81a70bf20c341284d3f9c9212546e44d3b8cee351469f85e71a75387671f8e0b1c99148611585209c1719dc33c82f30d1630f2610c48d009e38cc2568c211b8d30be33b86791ce638e4743920905e64ddc73d4a71810a01cc7438e3914e239ec611c34927712ff60a781511cbd148611685208a4b4aac0504521810a19dc2908525045e4d0453793a08a4b14840428073009e19dc2928e5f1bf20514117852914de12340508e590d8e4afc3ef8dcb0db64ab2292c521010a19dc1178e6314de39649048e5b04521492537ce631c3619dc31486210cf20e642b985931a7230e469e85df045234ec717825503c22cd2290c0850cee18b4310814f0a4229bc1178c231b3e482495f82c727964de4617931d053a30042f58bfc985f30bc36b93951c01367e33b8085020a19f495384052586479c2968441027e39949e38e71079e2822611c677010a041433c8399087a4a9c20291e70a5a11041148bd526de308a537c677045e491c743843d08724ec45374521829e01cc0278521045e028436387df0ec21b6c0848ba9280214840a78073009e021411780a10d8e1f7c3b086db02122ea436187eb0dde1ab433b8529091a18b431084b71b3e4afc1638dc126f2057a6cfcdfb02b64e2c094812d1c164a1c6cf41098cee14a4246804f185e14b470e81088a43021433b8679045e14847128e290d1630f4179936a8a43053c039804f045e028436487cd0f3e021433b86791c460e649048e6b0a420bcc61d93811879) (ReplayFast.packedGroup 6 0x2ac6ec81bf0ebe1d742968de88ebb19dc294848d009e0f241d1875d0fd638323afc0851bb201dc07a8deb276637b214dc0850cde19dc33c822f05363784731812700421d7c2e08b358812396a3afc29b045238ba14dc22b010a19dc33c829b0ebe4824536c4091bca0084093475f853608bc042866f009e19dc31686210cf22cd40d08127058e02bc114875f0a52123443d8a6d0b8238846e78169053a03cc36e87cd0e0239f40d64a6d834238d46e3815308a121ee0278dd31c7a38a40a9829d14121b743e6870124aa071c744475f845219dc33c8127015e0684042866f009e03d414f84511be21a347108dcf02d21a2c14e8bc501de078436e8af50f9a09543808c0d0bba06b2228c6770cf2049c05781a1010a19bc0278077087217047098dc7053a03bc36e87cd0d9202840548df4853f021407a86770cf2049c05781a1009e38f47438a0900ea491c36e87cd0d923084050429b845e0214027867710f614a42468a6d07da1014204840b00420d0c1a692391bc637bc6ec92f9005e0f1421e83ab0eba1d7c3b287eb0fda1e843aa869f0e060db41b58229010a19bc29b804f254a376c0b492c92652005c0e381b9053e0a6c22892f494db19dc43d8529091a0e6411786210c5629b40d0933094db0e649538085009e37bc6ec8de7157215cc1a4935f0756375c3b2816503721e8438181a890f7188411786290732164c042804f0cee03d453683ed081200841a1834d2472378c6f78deb25f20f1421e868b074a21ec3b087df0d8e028405192c31b2129b6310822f0c520e642c980850cde18b431592a7166a068416384b904521b2c03a8c2f0b824bf473d8dcf0d1629b2617c6770cf2049c05781a1010a03d46e993db1c520a7498c8c218152380259ac229157302147294a7180ea4c62536c4951a591b2e31086290732164c71c870f0d9528260278dd30ee238a24fdc1531ba6373c48fc5c11b8d1dc614e80ee8e1f38f42b98e128d9738f47098dc70d160a7460345218ae237b21fec3a307df4a3435640f582a6055c6e881a11bd5021607a80a9015637dc11680f5015202146fc41099c36398c33b86290c42164c72c85731a71021604280f5015602a46fb80f501520fba042c2f3010a19dc33c891e81eb021429080f502121b2c0838237022610f498e8233279206fc1fe46cb84760422122ce45086e3922084c0f50a42021433b86790212091408986cb05e630ec61e85eb067a3804370c32d18311b2e07a8245248e19dc9a08e631cbe482421e8d9e848b08e4365810901ea027c0278677048a1b849d18e1b1cbe39640df8529095a12346e580b527761b5c36e87eb0f9a1ab4380805b259200bc2b58e028dc3091436581090a42021433b862d0c4219e4179870f067a1b8460c82c7065a4afc6fd470f8e1e19e433b808502120bcc3658e25037e29b2387c0f50d964c6c0df810905e619e4042867714d90916365810901ea0214082867d0cee10d421d82451cbe396c6fc92c323ce10142968441027e36745ea812d1411091607a843b086a148404282f30e1e0914618470f83be19dc33d86791cf64b0c1118da503f22bea365c2390a4238fc08480f5010a18b431086cb1c862d2c21b8e49257e0cf416386e1a6f24e5a365c0f50a4210d421d8e45048a3922084c0f50a42021433b862d0c4204249238113075210f421c93c904621a346cf833d0fde482495f82c71cb61a8619693968d1b19dc95d43a98cee398c71e82311c520cf470081bf065a29ea089d2bd1c99042607a82351c5e04246f883ed086e399c71c410993f61b2a07ac521010a03d40848113020e08dc1d4868d07fb013c02b86770c52188433c8a6d15822aec2f381e10b82177c55c8b452412164a1d4c109022608dc08380f5010a01cc082804f0cee18a431082331c2606fc5608abb0bce177c55c8593073237c497792a301421a8492741138476042607a808500e6013c33b8e1d021208c405086c50fda1b843878771166a0ea453881131cc639649048e5b0b824ee41fe8013002a102c08881e5025207d40fc80931b39044e70e80730cee19e41798c3b022a044c00880b3016a04a40f181f503f207dc9848c2127a6382c2e08c2f257e39ba538c3a9166a3874039804f01ea028436287ed0ee21b0c3f586b9010a19dc5388e631846396c96193831b3929c61d48b351c3a01cc02780f5021208c405086c70fbe1d8436287ed0ee21c3c37080850cee19e41798c3b187a04540898013002202cc09481e303ea07e40fb8c211c16179c9d58a70984336f46d38e11008e02321d4cb351c3a01cc02780f50a42042411880a10d921f343cf86c70fbe1b6c36187eb0e42021433b867b1c7a38bc7118d3d075214a4617868b0c0e38ec2fe8d44875338f4042848d18420ea46174e239c5e19dc19c8e2d0656074c63d8c810bbe094269ec109046238bc59a8e1d0a42021469e8d41a6f20cf49cb4d3d846201cc33b829705664f646e38529016a4f5a59ac2390213387407a808500e6013c33b8b3501421b0c36286c70fd61fb43ef87210dc21c3c3b886ff021234f46a08e591c36398c90481bf1cb64b249dc856b068e380e8f68e569a83021470e80730cee19e41798c3b022a00440f181f92612350498f8e289a833874039808505e6045405786790cee30f402781bf24aa4b2414b8e4101f6)) (q (ReplayFast.packedGroup 6 0x30842e085171c410a6e07a823304762ae20d5c22d01eb021433b867901ea37840938021166a021407a866f0356386c1188e2f0b8208e473141ab810a03d49a881ab028e37e20d5c29b01ea38fc04293511bc219dc33c8127017236dc36292ff0d5a1fac36b86c300ee02bc02780a101e210dc24685291cbd03d614d8085035603d41188239053e052461881a11ba90a7e33b9209010a19e453686770cf20a7c2908085009e19dc6ee8dbf254a37bc055843d01421b1c3ef8761184e0d0c1a68de3078a0e8c24684950a5237aa14fc085009e06846ee92a51bde02ac21e80a10d8e1f7c3b08c2700420d0c1a68de3078a4f8a07ac6770356482414d8085009e0a7c04c809f01ea14a46138c31091a0d0c1a681a1093e378c6ee8de51bb22f5401781bf07fa017a14fc29b0cee06ac90483ed010a0a7c5a58de51c3e02ac0d081bf1b690a7e14d81ab0cee19e414f8521824e0ea60108408853f09141f68085009e37bc6ee8dd925f210f405581bf184e0d346f183c50d361aa400681a8848b19dc9048085009e08d46138021069a48e46f18ddd1bca37646ed802f078a02ac0df805f0d5a1fac37d8521259106ae042866f048a06ac1188ab9034227ec12281ab04622ae433b8679024e02e4057802105361b140d080850cde1a7c14f804f075249147378dcf1b7638d401580750d9602842f5833d0fde0cb44a046cb809e1b0c36387eb0fbe1ab436d86ca875309140d58231157219dc33c8127017202bc010829b0d8a0684042866f0d3e0a7c02780770752028421c83f5067a380419689348753021433782310eba013c36186c70fd61f7c35686db075217047198db300561b2e02e80f1077e114624683b487531b0c3f586ad009e36f4015805b03ae3a220d5c29f048a0a6c36581a118620a6c122829f0d961b140d081ab1a5a2d2a0d5c24505360a7c36581a10c5a188416380850cde11440ef81ab022610e41fa83a883574cf40fa80770cee19e409380af251204a436281a1009e028436186c70fd61f7c35c86ad0db628243b881ab266a01fc6cb805b04224c0a0d5c077009e028436387df0dfe1b0c3f587210d7207d4042866f037e093492885dd26f2496c0d583f3000a059414e80831b8608446c74771809e37243b88e1488a319dc33c8127015e0684228887a8d9702146f78ab91bba379c6f28dd900ee10e4365815301ea4afc6df46cb837e02ac042866f009e19e405086c30d8e1b243f587df0f9a1ab437f879f0d9636fc14e8525034e17740b18ba88d9702ac04292bf1bd61a2c36580b725fe36aa365c085257e37ac07e848d0a450a7e122829b010a19bc14f82311572068436289fb157219dc33c812701720e64953804f0d9621ac71a8dbb00ea00ac05086c30fd61ab471b805c90d719dc33c8127015e0684042866f009e01dc3ae80a10d8e1f7c36d93f50a511d7e19681588d972ae433b8679024e02bc0d08399254e0214337804f0d9601dc05086c70fbe1b6c3ae875f0b824f6c078475f809e4efc71c475d923e374a365c04f1c6a373c73d8075092a30b234fce451c561704726429f848a0a6c3ae81a118620a6c122875d0cee18840d083990c564ccc122829b0eba068436286770cf2049c0578399254e013c3af80a10d8e1f7c36d8c3d048a0a6c3ae81a10ebe19dc33c8127015e18b431082c70d8a0e64953829f0d3e4cf40fa86ca8ebf18ac3108399097218a42c980771cfe373c73d92fd092a21aa365c1bf073218843148593009e30bc928924f0ae64b6c18685248d3f39149b98dc91a7e01dc98c429f8eba06843628399254e013c34f86cb053e391403a816925fa4fb23aec3990c4218a42c992a7010a37bc6f38dd90ebe15cc03b80851bba06fc05593bd1bd61a2c569424584721d7414d8d39034230c414d875d1a72068436286770cf2049c11a80af009e0914294848d1a7a384c6e28e2100ea03c436e87cd0d9235040504d3d8cee0a6c3ae8d3903421b1433c8127004234f42fb8dcd037e36446da4dcd9c86364622383b69a7b19dc1228529091a0a6c3ae8d3903421b1433c8127046a02bc027856b1a7a06fc6c892c900ea05a43818e810f421b7c6a08dcf1b530a7407b4d418c5a1884163829b010a19bc1fa8d409a7b0a6c9b98dc91c96071c93c424585361d7469c86c5046a013c1228e151c264cd471280752636028471386c303ae4a12122c29b0eba34e40d086c50cee19e40938235015e008412281bf1b2236d46d48d3d1d0a373a6dace851b9936a6310862b076e0ef41ef84b29a7b05a403a804f0ad63a0496484370e0637443d0829d256d091614d8e451c864dcc6e4824500ee4c6469e8d9f891a0ef26c8ce851b8d34f6715824502d23a0269cc0850cee37746f38de51bb202ac0df8d390a5212b46df81531d0934e604282351bb605a403b8ddd037e02ac02780f51bd64ae40508e8127d51d7611c875d034230c414d86c5046a1a7c7228d2d9c424bec6e74c3182a605246e046c5815202ac6fb469f869210d403b86770cf2049c05781a1009e028436186c50d8e1fac3f687df0d5a1a7c36d86ff184230c461ecdc5262a03c2618c6770cf2049c05c80af0342013c0b48017005636d46d481bf053a4952610c6770cf2049c05c8e2b1b664bfc709475d810a379c11c875c8ebf05246ea475d869210d414d80851bba) (q (ReplayFast.packedGroup 6 0x12dc6b592bf258a35fa290c053015a0cb40a78073010a19dc6c48529091a0ff437986f50fbe1f3436d86c9014210d473c80b51b510ff601c815d0252186404743f78a26053c039867d0cee04fc294848d07ee37cc70087ef1b26014c05380a1096e1b1c6e087df257e1d849628dfa87ef053c039832d015a0ff46cb812d102e0fda1fec14f00e6014c1fb812d1b4e10e425b80a11b1e1b1c97b87df069215cc3b083aa87ef19dc1fb410980f60cf4033810924c2021433b8d891ade47bc6c2832d0d163202084c33d0cfa04fc1fe867d027e04247008dff14464abc6d643fd865a14841fe8da50bc304b43438a048a4319dc7438da709ca04b44ff4109810a36246b781091b09044e70a8df7022639341fe8e490a42014c0a780730cee366c05280a10d8e1f7c3b08529091a12dc6e492bf258d0ff633b84e50d162642122c0850cf236246ba8d6f0b820bcc7184067846a01ec03380851b020cf46fe81e3007201a40d5c6290c420f8422381aa83c738d4722867b0cf24f9a033c07b029e01cc04286770cf20cf40f18d731c2638546f982f3065a02b44278c1f18320fcc1fa8c1301421b0c3f584410dde0574095812d1b62365c020806683c701ec19e8677048a14a424681e307fa0bcc2f092610bd1186622080688bd314b404286770cf235bc6c19307065a307c60c83f307ea304c25b8429088235ac6be8c11257e0f046bf45e180f60cf40f18521810a49846bb43fd810a49846ba41e380a6053c039867d0cf619e4111813f093e0bcc0b4852107fa17846c981f9014e2bf40f183f50e1917862f082f307fa19f433d8679065a4ea460f8e0507e600f460991e90865178604286791ade4f946b3452185e6014c03980850cee19e46bb8df71b36029409689c913ea27cc0fd83f307ea4b8c0188dae893f053c03986771c5636646fa812d014e0cb41fbc15d140227fc37a83f510310a6e36480a0848b01ec19e824524c219f433d8679044604fc14d82f307ee0ff42728dff27ca36921fec6770cf2306457d832d03f2364a1fbc6770cf237dc6cd8e49025a13944f9429b8cee38ac6cc8df51c7204b419684e513fd091604286770cf235d46bb8d6f23de0bcc37041ab8b1e17da086c4d300cd04269608d6680f708a403d40f58d2a3512041d2df010501ee31486210cf201ec1178e53029e05345fe8e5b1c3638bc7318dcb257e17042c98e59021215cc0868c4280f74a94042867b01ea08bc72981ab048a01ec6bd8e5b1cc617041f08069007600f401c92d71b5a08947038d9d03f6274a03dc62d0c420b1c33b867905e601ec7108dcf1cfe014c0b480b5053a2f145e1868b0bce39ec0d685290e0612343d086df01ed01ee3168621058e01ec24f829d276e374a03dc2f30cee19e44258bbd17860fd4272875d0b820fdc05a8e291d0e05a4294848d096e03dc36e86db0f9a1f7c35287130dc6005c0f1810f004e01ec0fa81291a7509160d5822f1ca6188404286290cf2164c1228d7b1cb6386c72c8e630ae617041fe8108848b188411786290b2606ac729862d01ea0b1c33c82f3048a38846e78e7f25fa0a745e04245835608bc72982f30c5a188407a82c7048a0a6c33b86210c5614a425a84d300d914664f2831113d9127e9db8e288537021433c8d731ad627bc6c441ab845e394c316862101ea0b1c04286771aea38bc71a8e131b8e38f414e843903560e6414d8529091a12dc1f08df5014a49b46cc429b8cee38e49e0868b180106ae71e86290c4238cc2c9870f0d0e301a07ac0f5045e394c14d92bf073206ac33b849f1cb637e49e18e630b820f8496c926d1442145e0968d9c893f4afc1cc8e53254a127c9db8e211bfa1a3402992471c164f3c1f080a124da02946d0449f85e64afc1cc86770cf238049e683e125b249b44f9812d1b4d0a6e31086290b2606ac33c829b1cb6386c72c8e6314de15cc2e083fd9886042c51492d700c90a6e31086290b260bcc14d8e211cde39fc2b986190663111c036429b85e6188431485930cee19e41228529093e0a6c2e08c431cea4ff214dc6210c52164c33b86791c5239dc7418e89078e15c461c8c43184a0fcc2208c2a848b0bcc33c82450b82312c345874c848b188431485931cee3a1c27286770cf20bcc7058331187106ae04286770c52188433c8d731af636046c482f30b8230ec8f792bf0b2614646bf40f59c6a08bc71e84391c26014c0428d751bb64a946fa80f5014202949308d9881eb38f421c8e1300a619dc36387df0ec203d495f85291c6612341a4870f075503d636487cd0f3e38f421c939b1c5d01be01f806e810b03d411b86770cf2091429080f5010a06ac1198dda835706ac0428ddd1bb206fc33b824524120fb407a866f0c5218841fe81070b264be49478a4525864a5a122c0f504660a6c0d080f507fa0914083429f8f9a1b52122c245010a19bc6ca85c12495091607a829f046e091214fc51701e9091614f86770cf2148414f81ab0cee482407a8085009e37646f28ddd037e0914083843d0ae608cc9d2429f81ea08dc07a829f0a2f08b4362429f81ea08cc14f81ab01ea0214337804f00ae19e41fe81070d3e10f421c931d0bd217842f58df1037e29d40f08b4487fb08ec07a429f81ea08cc14f807500ee38d214fc0850cde06ac07a829b046608ec34f8107009e028436187eb0d5a) (ReplayFast.packedGroup 6 0x308a3e9c07126ad1f4602392028f9f19e490747cd828e4eea3e4c147270d1f0e04291ee8ceb18dc33a405f809e017a02dc04f00b50186027806080bb013c02e4063809e018a0d3c053034d079603a81e4822301cc088411580e604521d3c055074d0e9602a83a480ff01c403f43fb80ee0fea1d1c05507450eae02a83aa835b014c0d641a980a606a207bc05101ed03c602880f081e7014407940ef80a203ba1fcc07707f10206038808083d301d40f443ff80ee0ffa0f3c07503cd127e31b849e8f7b1f943ec478b8fca1e2a3d4c7e50f511e3e3ef878e8da71f7c36947a38fd64eb23b7c7eb0f911d4e3f5876e8e931d4c3a447358ea61cd238fc7530e3d1c2e3a9870a8ddb1d4c376479b8f461e6a3c2c7a30f091de63d187788edb1e8c3b646eb8f461baa3ddc7d30f851ed63e987b48eef1f4c3bb476b8fa61daa3d5c7d30f551a963f886a48f731fc43de47b18fe21ec23a8c7510fa11e863a887ba8f271d443c9479f8f421f3a3c8c7a10f711dc63e6879e8ec31f343c846f58f9a1bd23abc7ed0ead1be63f686f88c2b1f7430a475d8fb61852352c7d50c29005e35280168bc302a402785e08e9f0bcc0a783168e9b013c0a280ab037e00ac09585e08e7f014c92a410f828a043a38dc657246119ce31b86728ac718e42b142918c7a0a42149c63d05250c1633c8304890b18ec24244f78cee13da27cc67709f113ee33b84fa89eb19dc27a45618c7215822b4c6390ad1159631c85648acf18e42b3448b8c76122a243c63b090d120e31d8482891318ec244428f8c7a0a3a14ac63d05290a3631e828c8ce318dc33843098cf20c22181c679060513f633b84fc8e270fb40ae470f810a4c2a386c65524391c0e31e91fa8dff0d4c1da46fb810a3622370c0851b091b760428d828db702146c046d7810a35fa36ac0851af91b2e0428d788d9302146bb46c7810a35d2362c0851ae51b0e0428d708d6302146b746a1810a35aa34fc0851ad11a360428d668cdf02146b6466d810a35ea30cc0851b0d17a635887df0de6056a2f0d35d00b5043e03980b30256043a290c7310a2f1f4c38d44b78bae088224fc4d70cae19b21fec0ad065a092a1fbc7a10e9d078e9b3870283570a6493c415d845a019a084d3af18f5028603880a703fa00cc03f406780ce02140ae8067010a06ac0848067260206840428d77260e35ac6b78153065a38246b480b1010a06846b5805100ee19dc944812902b21bcc37a87df0f9a1b6c36480f10142123421b85291b0906ae9808d8082c700841ca4109845604220aed3011af5042603381a10c5a188416393010211044e02880531b89042608282a3010a36041178d890b8208a46ba406780ce044c0848de11baa3774196833d010a35b49358ddd0462376c33d8dd7044207dc39f8a388227019c11880850cf604240898d7b1cb638fc71782391cc617040ae8069007600f401c92d7044238146d689d282bb398c71f80851af618a4310867b07c2181c73085891cb217f46ab411382120cf40338231010a044c6c08dfd24c2078a089c06702120cf4089816303560bcc0ae8064848b05ac0cd41ab867a08c47158e3d1bea0cb40d583e124da37d433e813f0bc236620d5c2311c5637d419680ad0872053c9528e3300aa028436187eb0dde0ff402a867d027e127a0b1c23900cd057633e86770cf619e401d803925ae00fc6d6843313e627d41f989f0822708c40428d7704720912084c22b00cd01ee1d884b480cf019c6ec80531bce01dc03d8de11bba243c33c833d1baa052419680ad02ba044c7298def0872028436187eb0e420424928937d03ea17740f9816324b5044e6f08dd9121e18b43108113086a0fd46f286a1257e0b1a089c0ad029201dc0d585f90212044a0d5c0ad0292014c05086c30fd61c84084937c82bb01ec0338de11bb237746ea80ad1bce01dc0a480531bd64ae405086c30fd61c84084937d0bf2044c6f785fd1bd9044e02985f7046a15ac9d24109838237b2033c06700f6396c19e8df90212398c71f86290c4219ec303858b1cc217f419a8c88821338fc6fc8e1b00a602146bd8109035605741238e0702ca044c21a8e5907ee17e425b4113846a044a25bc0ad028a02146bd86770a524afc2468dcb016a03c436b87eb0dde1c840ad824d025204b40fa92dd1b390fde0a280530cee17dc2b58529257e06a42468dcb0e0602d43d086df01e1044e71780ad028a014c03980a1022602b402980851af605749d38247807a01a20aec0851af606d4034803d1c0d044e36387df0dfe1b0c3f586ef015a05140428d7b02260ff428b815c821337e40a2833d00e6397c21b84e5046a02146bd8e3f015a014c05086c70fbe1bfc7178109022639840e092c9274e15c401e92e91cb1044e02985f9048e17dc2b592c8821338bc71f80530cee19e460c8c7b03c249440e08e6080cf01ec19e8067029e01cc04281091b0238847228e7f1bfa014c19680ad022601e41fe86f50f9a1b2497580a0822739146fe80ad00e619f46d0813f025a281450085eb2529042603d833d00ce044c08483f7096e02149308d6e896f053c0398085065a02b425b8e291ae64c741fe86f50f9a1b24050805125964afc6e244b7815a0cb40a7807300a6148421c80a10d861fac37783fd029e01cc05680530872028436387df0ec2021433b8529091a))))) (q (q (q (ReplayFast.packedGroup 6 0x6a294fc4a301f94a561a283c107454a3e0b281a8a50b039c07092798a1e120a1f3c03f07cd49d600e802323a6121a858d0b1037e42b2934c34d0801496e04691e1012149562728114a4a3053405a80f6a4970d6c31a52478176006c13480e0a48b13c4905523382a603da918c13f1a5a02e409352198f761712907c7bb0f31480e3dc872a8fd303f416345498e561cd435287e90a9219a2804c8f1113a4016066896c9fa3401480484931fa1480629b853919cd47ee33c8682a3df11548f4c65f0c6945361de83eaa21700ec035507f8cb24872830c36708ea1e0c3c387ab0e6a1554308827e9fe70d9c7f1c5370a9d38ee305860d1c753f861b285af0a9d041e11d81069f9f1a0409f813d008202427c9c53b0ac13e362cc85350a9e3dee2078e898ef21eb26e4c5630ac2012c6e44e878cbe12ba741c26b01ae0a4a740c7b90b8939fe2ee85390b8939f62eb808b04450e0e1b983830049058e00c81629cf7011404a4e79a3063cac1e291889cef3bfc88c83c5223539d6884911d0b824492739c5370aa237166e287ae983f307c02f4e718302155a26bc4d71c5128a60a28a289cdf19549104e6d89aa38a2735c3690ebb1d74734c78508d9399e3c2875c9ccb17343414e639fe23f840968f5c9cc313642414e5f8aa239763d587309cb7097c13e407b8cb601ea72cc507099a369272bc4390be61e7c9a94e539fda04b47aa4e4d8302392e29b85509c9316b42a84e478a6e07842e34e4587e6139a721c4d11c83195c90e4e3f9f9a3d3c0968fce9c7b07841f9914d20c20a748854e3b88de38e613e8e378e6a1e1a71ac681027d38ce0f082fb0b8e38c63dd87449c5f1eac2a74e27830237b2712ce271c4a3fcc0978f8c9c5b1d0439c4e279c4e41fa715c63d0d0538a632b86709c4f3f8c0988f7a9c4b04ac0968f5e9c4704bc7c94e21808a024254dcaa915360d94544417982ee05e431a4c4980ea4d4a1ffc43506920eac62483fe9c3f10e41a485730755387605a8c2c9c37100c20485031bb908360ab92d283a7083404841bd837a3c740e19114837b07540de81d31e11385634a868f199d324e64a8e150d221a4c6494e159aca1a6464b4c958d2a1a3c34b8c949c2711746cb4d738a16133422a8d729c2314dc2aa4e0d809629b2705c6571c13135490e479389921ade3c986b68d8307e43604e07808e039a360c07f0d82320a4f2c03713c917c62e085f08da30f3c235805d0da20342702c0c5024d30b60288c2c9c07012c0124e018a8237fe32e86349bfb059c0fb81e49bf710f42b683a49bf302fc0814df78cb20b843384d6f80fa10546b781349beb086c0484df3863e09b41814df18a22022c0a14ded8a6a15426f5c5771bd31ec43d24de38a0e1a0a6f0c5070905377e32c92209bbb117427b40eb8172047a072c0eb003203926ebc637243a18843414dd588ae1cf26e9c4570905374626d8db69b9f0d4c1db4dcd8c4248726e5c7a90f810e5e33b8682871b0e3400e83969b930d341c74dc7a43a188c2b14dc58e6a09ea6e1c6310acd370629385309b7f188c90e4dbd8f3236ee3bb84129b6f140422b84849b6b1dfc3d3854f0c1e11b26d9c457091136c60c882929b5f197c25c4dad8cbe0b026d5c455090d36a63c0846c9b4f18bc2b1856100960d3c1c74da588aa12126d0c7b90e2d3676912934e9b37177c2e44d998a0a365e08d84f69b2b0dfc90c4d938a7e00926c8c07300ee35c42278d8f8f2e1e042374d898a7e14f40124d8788ae13d26c2c0dd0525360e3758d81819a04d26bfc71f040d35f612c833c9af71ddc3cc4d7984c20bea6bbc07700ea35d629b85ca9ae703742424d71889e13b26b7c7770dd135b60298765259e498c969800d035135ae03b84390f4535a600c81969acf0d2c1ed83b482b30564537807e9aaf01140474d418516011c0ce4d3f874a0fbc02f4d3d865a0c5a69dc02f0156075c1e8805e9a730cb49a983f7062d34b62858142991300bc1e283a507de017263dc039011d310e05f811e89df13bc8eb45e1865a05242f04c3d82a60a740774c3b88ba13fc29384f4987306640cd8269051d30c61a584ad076930be08f8123018e13d243dc1f702ce21ea2c0c3e900d915ee2bd85810c6930ae2a286349847143c3414c2186ae0d5431a4c1fa4ea06a260cc7ef071d304e10d890e97fb4d540f44bd584ca0a325e2c05d17874cfc0404bbd8c0a1a0a5d4c5350aa92d2e07180eb01760a325a2c4cf08aa1cf259ac345074517a62f4805a95fb02dc0814afb80960e3a55cc15b010229be35d86f094db1fbc1c94a29805204b42f04a238eee103a510c56f0bfa17ba504c4ad0775280636986bc93ff04b40ad47f1a6421b4c72787f100b904e609c842b011d27ee1a5838e93eb008c1c849f3a3f2066a4f8c6370d05033e5a180ce93df15bc2fe9201035127b624a80f693cb11ac06849d3891a15ac1de49c98a1a1a0a48fc6a50e55243e216809090f74ac40f2486b87c2091a427c07f270a1afa425c34b072120662148090902f0d2c1c94335866a17823f8c0d1097a03c23f7c351069e18d23f6c043043a10c404847e5843a1a0a162c1b5014e00cc0fe87e4857b0af431382c48fd74b341d247e580e24ad2041c07101051f7e029925a8a4b014c29246a980aa1aa23eec147253d1f6e03a8dde8fb301dc9dc47d580ee) (ReplayFast.packedGroup 6 0x20f600e8402906f1a0441ac11b104f13dc31983069047218440fc18302fe20d2406c71d0e2e01dc03885d50ba221d44118d768e3b1c5c03b807100ea21f441b85cd10e6061438e82068b9301cc03a8d78866b203441085ff0a261c5c41e85c90b9a215440f819900ee01d40388fa90b9a1c5c289883d0816436c19a8df522ae00e478781d110c10cd603a807721b61c5c289883d0816450c038807500ee3ea4000809d012602440948039215e3c3c0e48334903f208438b85ff0a2620f411888550b92173440f8229033201c403b8f9b1f4a17347d781b510c1207e11885cd0e2e102c04980910072010c0208233045204a403b807100ea217442f8827103e2114430c827030a207a42fc85f1dea06fc873485f836a06e478c485da1a2449c80b911121563c140e485e090ab20842ff87170a2620f4205807300e201d42018405004600741ad835309e221540488f7690ab01cc038823103e608cc11a8091060a3e147bf8f750c4e210e2b985931015172638b8513107a102c41c85c90bb120ae03880750a2e081c0bf882a8b9301dc03880751086220c42a87730ef61ee438f85c90b96081c2ed85330a7205f44058655243a15942c4885b893a359a42ac07700e21042421c68f110920f6340807300ee01c42ea85d110ea35dc3e287790f36104c275835f06d20d94437886710b6115c730483790fa174441b45ff904217fc348888090670614103482582364d1a2ffc7170bfe01dc03a88251aee366c41e85d510f1209638b85ff0f821ea4348883d0baa21e429b8841105d17fe03b807100ea17fc2e4882390461f122ffc07100ea20942ff8204904b01dc038871d8e3a208e3bc84108e2f01dc03a87170baa17342e9885f10c220cc4118d9b10c9208e03880750f8e1c7c102824310491c5e411807100ea21742eb85cf106a21d44398717040a090c413471780ee01d438b87b91b3621e2411c07100ea208c42188550b9e21f441c8d77030a35fc3e34855908601c403a8833030a217c422c2071b4235da421c5d10bae2182411c8231086175c42f8d770a6e1f043d488411049208e0388075030a081c38c87170e5e1ee46bb88230c2214d413d880b0d2a0b24737887e904701d40388185040e1c5c3dc8d770e321ea439788410aa216542d4880b10fe195491082c904f6097c34c88552576208a421c8371aee14dc3e087a9103e21060c18e48907f136c338482190424e0c4224831899e120a410c8430b9a21046bb87c50ef201dc03885cf107e104c2e8883100ea1f1c38f88210a9a081a410c5d11062173442088431aee1f043d485370aa2060441053878c4a48729c1c6911091389e3e3871f04091c1e2cd8e2683bb07746f687a70e0d4e0600f801903390aa615481b2a6f705ac0d95379828e3a122f0c02b0bc134fe1a283a687fb07dc1fe46a99a7e1aa29bbc169035942161b48e109b7303341b48db89f07225c44984c31149388e7c18e2321094dce2838484a6df265c4b1836912e54d762d5935ca6d7197c32e83b8a6cf32fc66285dd199532fe2f185df197d4d869b0859d0b6e2a429b0ca970b42330a9afd35d197616dc547535d8b7216d4564535786d20d9c543535587d249b29a8c03b23ed4d1e22b84f6a68318d43f7933f8a86009297fc34b07694ade95b81bf25fd271e99f9341138e060c4e7534182fe06044ee533f936226fc0c289b2a673142c9775335816e0aac07d42bb8b1a162415d865b020537ae29a8ded0bc637aa999c57303514cae2888142a65314342445327889e11b296bc03125ad4bae0b292eaa63f13c4090531d832e159a98dc5030241056605281589f4b01c403b8fa49f0704c40958f82a62f14bc341531582aa1254078530b882e479c6db838ea613142c341530388d20e3a980c46901a14bfe0dc90e4a5fb04c40528080a5f710ac34152f98da61b8a96bc1311571280601880a514011f2614e87c8a2f717347c94f258f0e1cd41414f239e463c941e7917a9e470f241e08f229e6b0f1c1e68f34a3534b5c8d483d323554b5e1e792d6a5ef0f141e583c9235d4bd60b487dea5e739742ab4723884e1a0a37cc6f90e45493e0fe924ea5e33cfc1e08f38a5df174434152d9a5b23cea975c1b50fbd4b960a3815ea5c707e40fe8ee8a5c307ec7864083806a07e404152dfa7be1b1a96ec7130db54b6e31c85d323c14b6679b83c31e914b5e1e891baa5ab1d8c96791fd25a6002c07852cd8a76158a965c62f0c4612d2959d2b31e11164631e91e08b1b1644311858ca10700a494d4a0182622802765cecb210604bc7c84ecb826204ac7bf4ea586920fe270ec14d1c393a460c193429d1f3a3c7528e8b025a3a8a747ce8f1d2204bc7654e8f826204ac74752c9830a155a500c08114020342963c5cf080534fe00a80051a7d4b162e68560a58314d42a752bf84b20d0295ec5031c554aee32c82e324414ae62ea8682a0ab124c82a4c89868a322295bd0cf0392443a48fc91f04f53c6e0da81b91e354ad60d6927b01ed44fe0e39044a27b4ad489e91330ada44fa95ad2b5237a15bc8df52b58ae215cc8e652b3836a3c72958c505023604f2956c4250d054aae0e08eea9dbf3b740e08edea14f071c0eb90a6a03f14143414eaba03e3aac0e3900ea54f06fc0dc90e0a54b17540c88dc305194a8e29d858e9a7b052469e46a98d52)) (q (ReplayFast.packedGroup 6 0x111c65e52a799f618dc8fd477b89fe1dea92ac2cd14991dee0998873108a0fb44139255019a19e43bd92a706d24e246f989f1271f2bcc12f938f04fa288c398538f859a292a9c4c693026619e44f88b06a54f19e44f88b3e8ef704cc33c89f116a91bb606684130eea1dec3c086ed08e63604225810509ed49569128b1c904f033434b868f174a495403e8d8309fe209a6c1c18506d24a9a413c0cd190e37cc60288271bca04146c18732a4ab319c6778df30a6e06149c487310f5615442d88aa2974b1a3c34b80cd16122d0458f8df30a6e0da457a8de50e621ccc3d5878524a921160998845072f100c011801d072d2b9629c85e70b89211627f8845026619e41f689f1174a2e0c572836900fa104c3ba87a9210a060452c531d80fa104a7f0c5db0b11211609983ed108a14dc3478ae7170a01f41b484130eea1ea47f0844716f521163478ba682834c7441e88450281286e9be8a1aa70748945c84dbb938e42124f0d37d13c1302e5a78c0b00fa36ec3984c0b969e4e0c6055389963e2fa49c1c18504be0a029bec4ff13e14d1e136831f0609050608d80e702814c760108402872f0d6c1a6931c826711141cb8133268d4d3672e82809407280c724c6971c914bde3d687af0e6a1e1497b8280a68f09542018223268b0074047533784424c1611192fd8086023a97bc61308e54b5e3c28474a54f4214744841282671114099922510fa100c1ac84ff09ee0bfc6be41338266489631b9224a4b70d6c2a24133826636e631c92248c3b0b345414133888a0e5c0998403004200741a680e91b7235345d68cf50c3a28b26dcc68f1a9e2ebc67b8a2f0c3b36e4912413383be11141cb83ed09fe489430e84f7020a0bfc6be886124b64a7c0998a03946a1a4c5014133826632146ba836906671f143bc840e826703343498d551aea0da43e087c70e5e1e0437684730266184c199827ca53f31943498cfaa4b71a3c34b886118ce28146438369019a14dc6ba87c10f521e0492ac54f0cca11d2912c4ff23f547be232811d09ed46a60c18deca2af0da490951438cf209b4700512786a6100a1cbc50502360e5a6c8c0cd1b2144462dd85a3158543e68e98483090a0d3406a8024a1cf179c7c045e9804a03842f450db8f821ea47f150d18172038263fd0d10d261a3c63f50d199021a5c6a347478e8e0bea68cd0d10d221a3c68c50d19a361a5468e487da1a21a4c43e50d198e21a5c68e50b1a60a1a4c99b4861a15e1a5c43050af976a1a4c5b650ab8042007407350a78f7635d2851c01d0339405e22f8024a00f14244f84fc789aa12be32b84ae9f7f1e143d64faf86b60d342b04fa9817e04827d2c7e30e5a1dfc13e861308dd3e5e29d8f849f1b487c2394f818a2a3e027c2c6550b113e061d091be9eff177c2f38cc09a1f177c2f38d0e9e3303344534f0f88c218d2730c44f1ae2487c2364e498d1e28126d7c46101f236ba709c0cd112137be30b86829bd708a419e4873845221ca6bccd79244a4d0a636cdeb18e21a446364deb8d261a6468d4b8f97261a445c74cc7874215d261fc30f187d32fe1b39214991b3234349934c992332fc6634c8d992232321cbc4f70c3a0e5a6f3c2cb1cb537961678e5a9bb71cd472d4dd98712064e0c985669b5336a4348868f1abd36a69a28d629b2f1ef43e04bb38d1e1a545d9486f90de1a4434a8bb49aff24cc1d0893898df3c9423a49ef8b563fca43ec68f18dd21d63478c8690e708d4303486f97661a3c5d84867889a36a43e048658d1e23ea430c68f16dd217e285923090bb19e492d484f814a213a42ac5951bd5214605292d68357070c0d546c1814e1b02421d0a7216120e61b28f8c841b014c10648378152056a415c1c113dd20960e192a690474bdc8d4482182a2495240dc63b23dd2036056937c8fb310e43ec47d5886a1f523e9c0290fa51c762838e608e2f141442e42a98a0220920b9c17305511ba601892fc8bff02fc94f45e18a0a384a19ac0bf01f50856039867700ee379c9048de500ea376c1188dd9046a37bc31486211085084e13383028273010409c41358ba2173c42240978bfe2084039807700e201d419a871d012e04d47e38fa91f020854109883910561d142e4885105fe3efc3448884842701c403a80771f521c5c2ea821310ea3e6c6bb87c50ef2104c2a68fc8842b025c09a807100ee17442e68821042a06647cd42158b9a17444114135904217fc19a871708161a044068215107220ac37487450b92214409a881b0bc220dc202413580e601c409a80cd0196219c40fc4050806115c2f4c34d09111786202840300460d646cb81f2842b085404b807100ea20842ff880d0b9a06644118f96842b20842ff871d0e2e102c03b807100ea08c4300841108061dcc1a9858d0f72202c29c85ca813b15cc3544097904217fc19a88550e3a085438b840b0d0201cc03b8e21012602440208097107220ac3a287990b92214442e886f09da35c4225848910cd025e38b85cd081602440218039012604a404b8001013a01dc03a85e121b63c3c40f85e9215d178620580910082010c01c8093046208cc1148823025201dc8738ef5200e434487c81bf0bc2428a42ec11b09f1085638b86810cfe19ec03b807100ea17542e887e5042a21d486d8d770f8a1de4209854d22ad215641085ff0e2e102c40688458122) (q (ReplayFast.packedGroup 6 0x2b8c5be8b8d13b62e4c5c5807d0a6e111c1c68b7306ca104c7e087730d0a3a02279c0fb09710d860ef8d7484fb04cc2e785d107da050413e88a10b9e1a0447a836109e61dec4b044f38b9e17343408ce900fa1bb41b18447196d0d862e888dc84fb0fb44d9827d09e633d409985d10b9e05042e68361113916f671c847486c313cc4d9827d026617442e78141224e173409a86810bf20fb4066807d0dda0d841b1867f0d261a3c62b882713b2186c2b580e51ec63da47b5843b074a16f43c887648c37173430d817f088e2a3a30dc5cd088e32d430d8bdc904f1734679467f89e60fb40998681136609f403e86ed06c617349c444f384fa26cc09985d10b9e050489385cd09e6283c5098537030a27f43478a11088e276450389e906ce097c3268e110f4a1a94225844d1f8e2832279c9b304fa04cc2e885cf028217341f680cd09e619fc29b8185095e0d9c41c88270caa28bc0cc873101ca1eec5d7900a904f1a3c41348398d26173c41c89b113b2111c5ec8c9b0c37097c30d8ae49363173c2238c5290731a3c2e78827888e327a33fc0cd224e0fb4349868f18c633b44ec8be304be193433f88270e1a195425d922108de0b246ed8786904f48046858ce68cff112c2268fc719bd13ce2e785cd19de06142578367088e3282257c0cd25ee384213ec1330ba2173c0a085cd095e209c1b4827d088e0e344e58199138e2ddc4d84333a5ae1eb213ec4af104e0da429b81330ba2173c0a089b306661a048f7867f07da033441c868f139a13cc4e7827d0eea103a4e7c0cd0ba24e3a4e6c68f0d26173c2e685d1160e1c3422384bb071a039423a90310f061a1490c4839904e0fb40998681095e0da44d980cd0ba2173c0a0833323de173433f8839161213cc57a89cd16aa1c3425d925513ba31ba4e6c0cd174a37940ef90a70e6120e62e8869716aa1c3425d847514461e0a413c4af026617442e78141136617344e680cd088e0e3458580e514760d9c2d99032895f04cc2e885cd11b10cce2e791270b9a17441f684af139e0ccc4e88b8113ad0cce1b485d107da033441c868f06663dec1b485d1210a060c13e87c115ca291213ec72f0f0211d423984bb0c2647cc164827c86670ccc41348398ba220e45a449dd830629324ecc26d1be60c7c32c82e304620afa41cc5d107da111c41c8b14939f173c2e88b19163e2b943e087a9088e287458544af8b9e17342e88b171682273c59d80cd15ca1f043c0868f167e111c5868363242a11d42398b310976112c25749b3826617442e781410b9a04d46d189dd14aa0da44ef85cf0b9a1744223838d13b206644e389b316ef16cc88049df87da04cc2e881350b9a173c89381411b46277c4ee8a5506d214dc03e84130eea1dcc3d487b9210a35d42e2818103ee176c2c68a5b0d0a08ac7d94a558b9e23aa4eecb7f13ba01f40cc8a5501ca40247aa8f6b039606ec5b8cf5b14af08ac7ab49df8b9a17445bb8b7114ae278c4ef8b8195ca1f043d48dba94af0da403e84130eea1dcc3d487b9210a060452d8ae514ad2dc65bb85cf170a2e0457287c10f52111c50e8b7096ef173c2e68b7f174e2e8c4ee8ae500fa1f143bc8b7689e7197433c93471be613cc41e8179228600926d1c1330ba223220a0c68102812dde2098363088e2dda6cbc53904be19443524d938a72179c6634d838ad2158c1c48d929a3b097c13d4d119cba0a0a685cd9715c92f9e32e82c2975701e41044133888a04ca517cbf10505289e16b8ade943b16647f94a1b976a179c5d549d584be0b2c13d484584be0b2c0c2827a906b104c74485548ef70da403e86ec8c371f043978280872f137c90e413390e620d433c877b026628743478a1a82671dec0998d170cf21a3c9be8d14826704cc1cb877b10e6449c099867907da186c9c1884513aa289c29b8a2f030a4df45f34c0b8e5e09ec5f8c2c924412f9e33c8a2f17ce01f46f9883517e2097c27f8683181617143428da31c1e33de021809498171f043e3872f0e3e09ec10482c926592f9e9be8cd8945f4df45954a27a6fa342a4eac67926fa21f2422c77b07da04cc89388730c3619e49be8d1c8c3719e4331887d0d1e37cc27f8b93165a34345f986830a6e061412f8647059e187c30b861b04f60c0c398872b06161eac3dd8737054215442e281a30ade176c2c98d108ef721cc41a877b108a28bc3479225145921160998397026621cc41a877b108a19e41f68a2713aa2f9c6058cf5830a0da47bd908498174df45124be7a6fa28425d7c6850b8927f6509869313f9275633c937d13a9289e41a8e490d1e37cc4eb8a13144e27ac0c2825f168f0b3c6e2908493c3097c167827a908b278c33c868f13c120d628288348ef704cc1cb813310e61dec422867907da2d1c5d78be700fa302c9be8d4c98170da427f86ec97cf19e49be8b4c975f489467a435986b2492a5a3c0cd0cc61a3c8588cf71a9e37cc1b48c0a908b2ebc347922517591dee09983970ef5209e5aa8ae5168d1dee27f813310e62114953877b07da209c066867917ce01f46c186ed06c627c4679c4471975315e2238c5697cf21cc893867907da4e4429b8185253e37cc8fd89f10c2e186c5f3825f05021cc43dd8ae50b8a3f84679529f8cf227c494f53918cf227c467652a789fe1dec1f6813310e6211441392a700fa360c37683632713) (ReplayFast.packedGroup 6 0x3294635c18504be0b349d94c698212142c33c89f10bb218dc1728bbd068126c61b2939a821326c43e7811b020a142c33c89f10bb2111c08489710d0a4c9c3be879518d234c43498c7498d3114c9ac84e898bf19641cb49b18f9e046c082850b0cf227c42ec8ce11362111c6358c6906c21a4c62f4c698d2631a2635c51508a631ac1b093b498d71a4c49849b198d61a4c4d84c6b8d2631aa670c7cf023633946928d0106c23382692c7cf020a142c33c89f10bb2114c692937d86c2259a692cb2d19b64df48ed87970f5238441b28d07888e32b2672cce51a4a2ce46838369089a11b43c187ab210a06045604cf399e64f0e22293c1935e47be34889aa9a871a446a14209a3de08225fcc64b0c9a2fe28a4c655072d33ce33c850b24322f648a484411b8a041467993bd12e2113c9dfc94f06ce11b43be879509d214543488d2ea77b110468b8b4f1ac2332c22783670b5611b43c187ab1ce22b62679d1490a16110433c9219277a1a446794dc58a1637146dd4cf392e6113c3e7810512a20d9c4e5846d0b661df46798ab0a77b142c2208679243225dc22793bd277225529c4c537030a097c9c453bd999e0d9c4e585b315b94eee34c869118ba4ee61b385ab13954df60c08aaaa29319e4285921922924df44c693b78d2226429bec11b06420c128a4c50b0cf2452490c8c8199024a7e34986991a8932066408c7d8d2231f28a4cbd90a16046c8a48dba97c30d9c64f4bdb83022afa576c5370f524df45768be1253e2f6a9d8c36727614ed627487970f024c9c1b38942a7670d9463953b18b6639c264cc36906ce326267fc44f08a633fa9d7c50f0909483e90791daa75b01e40a14c7398e609ea9a6c185269a38429d5c25706814ea61d98588a74f196c31a933f8a824cfa2a4c6470a914e961ba8488a747012c1c893a18046066a912c65b2681289e5138c968e5f1ea4397828304f6032c308922509114e7e08d87cea73b284c5cf539b9c220fcc3d2879509d54e5e2678da4a72b2a8c9c78adca72708ec11b858ca7230b3456f50db86d242147df9326975711bc23680cb0a9a2eac99547e1a1b648022a4c25f059e1a943ae85490fc209ec2a68668923f097c167891ea71f173c30d4e399c72384258fc25f163e4e3c67049dd830a2772639ce5d1c2129ee7df8e10881f35ec20749b198c231cc53d8369089a26c48424e679cce11ca9c7c4530ca6061448f53898d4a1e94725538386ce1d72509c18314254df612f86530f794d1e082813ca65b195c1729220a5af37e407f82750f9d27764ee8ae6a54f144490c529f830a0d94708527186ce336a92ac65924970b84910522586be15525d2cba505960b5c45652198b9e27c2900c5370b8d47be38f87aea293046c6e25143884604fa853c181115540c672e8e4a9fc306147394a898b5616b45444fc78a7219442ee8fc1834a15da7d9c01b003e039a7d7d20f0b893dee2398fbf1fc53a061f9840e9cd3061468e4e6189a21c323b6c7ad0eda0f5a1b0c3f306d24c9c7308783020a1eec1b083069ccb1fbc1c844d785ce135a53dcb03030229ea71cc7950f49383e61083bc9bff0da49938de59f7e155a6edc3691395371613387ce9b7704f409f8db58082039a6d1c5610096065a6bac64f089a1d72688c091027d342e22f91e29a13030c07f4cf588be18d2679c5150f2a13a2677c403003a039c09e4aad97ea2cbc556867f84be19fa674c691165919fe0bf867e99cf0d8c90a4cdf8a76159266bc5cd259932de2e68568993b052c0ac4c9b8eee1e0a647c44f23b5318e00d8023071d315e31c853b1bfd1b068af8fbb229200cc3604c5385ae231230ec61d11ca239c16988f898132f5c1814ba3876a16325c0c9550d1e254a30ecb81174618725eec6410c8e190c60341f183e22f725b7cb6f05ba296a5f1cbd706092f765eb802517b3045c3e74bd784e609d40124baf8a7e05ea5d2c8ff059a22c25d1c2d90596244a30ec61d17ad2e364bf83f312b12e0616782d911fd2dfe204843296d70b9c3384b49846a0c0a59dc0d124e2056a598c6391cc92c9e1c28b19869a100a586c45509a2120a585c3b50b1d2b9611c858e955318e42e9861a8fd30c0c1828231022e1fa252ac679004a09cc9a04a418ba247ea51dcfaf080527566a68c8f169a33246ac8c09030a16644ea8a399cba37b2517c22b0c0d04ce09981349447008400e80e0943b19742a18634941f18bc3128a0e943318ec2e7850d23f5284e0c28a40941f06bc2c949e98e5e1ea414089e90aa927f62808457090636dc1a682a980920e42099c1330552115c28091ef088a27f2506c65b0c69281e6888e1093fb100c011801d0bd127a61af80cb0911277e13683250605276e05692ea93af19749a049d18096011c24449cf82fe2aa24e6c7ab0e0d272e4d88fe293670d9c7f989b19cd21eb241cc369095d209e0c2818314711dee31392208ddb1e7c3b2468586d20d9c64e467f859a09ea30dc67923c109f6025839282830da46da4135888a1012099c445080a09f409985cf0b9a04d42e881410c3619fc5938cd71432342403e8447071a32a40728b6b06ca3d8233fc1330ba2173c0a0827d112e186c099827d07da19fc29b8685030a1bb403e883506ca111c4a246ed8b9e255a342c5d111a519fe2e6896c8c3704cc2e885cf028209f42e6813507da)))) (q (q (ReplayFast.packedGroup 6 0x42426d861d05d2133433c850b0c762ce4341938f01b6067c4d38685215e2d5c1808529165a04cc3008b06858b1d7408484db0c3a0ba426692d70c762ce49c784d90a160b1459590af104e42c418283030462050c1b0926d04522752182c11b0c3a0ba417f823b080a066458342c58eba042426d861d05d22ce426684d901b61b041828303023604dc858823125ae14a41624827904e061457142c5821218ec9c7875d0a1604a433c8133177a01a40cc89d5163e0b12360c1090eba136c30e82e90c762ce49c782f10f9e046c17f822d047608dc20286c121612d5e2858d109673042426d8c928d8304a409b8199160e2c7c36047198a1619e438c4b2d830a060c5254b2b8a1604f2590c50b0a612c7658e818517050b168788fbb22be45d488e90b7065a0b1258fd39d07e62c8458e4b07a1b243dc2e090f094330d2c1dc46c1a23a059436049d98a6e17124eaceed20b2433487090ef0f9242824d8c9d51759209e4138b6c8ebb042431d850b0cf2099c06e82931c56050c3ae8b5f0bb11d7650c83608a9331dc6328c9718b614544d843618a16050c021850b0122050a167c5af0b6216a454a427581ba18ec28586790d06176413a826701ba0a3c26d82ec84eb109c245410984ea042434789a884eb04243478b5706c2097430f827504ce09b49c78b1f165a0b3c57a8c0116c62cac5f442cf859e113c2a48b0686c32d5c084868f0eba27645b2939f165a2ce46008361088a2fa259cc2cf06c2113c2a4844517090b3e59c8ba1030a0b3c12f8c7306ce111c6594b2d97262fcc59682cf04be3f842d78d0696cb18f49c78977273e4df44c84b618fc619a25abc109168f1a54591c68f13592c1e227853716c62c1c5c24b03889e113469049d9863e095c19e487d9be60c7c6f5475d8212198c858875d04da099c30f825d021214dc43e8697192a4e3c4ec8b231606113c2a48aeb17922cae0c290da96072c0c5e78c61030a2d1a591cb6916ae2d9c2278b078c8e39aa4ecc61f271e27623aec1090cc642c408486970eba042443e939f088a198c3478c7f06c2319a43ec1090cc621f22a4c5370a912bce12f8fe08ebb3254084471996be04fa084c10904ba187c13a826704da1c64583938f16462c7c59589a70a6e2d84227844716ca29ec3ae818516aa19345794b6586d22f825b0cb3719c62ffc0c2836918e60b3455f4b2b97062eb45b08b9f176a0da429b844f0c9a1d72591c50b1656345466c8b91030a14dc58f8d0507e6111c6558365269a20d406593ac963f142c08d8dba960f042438c861f0a1619e45918267163e34646d485e1160d2d7e2858b2f885a1a0a58fc26d0c3e0974319850b0cf21a0c68c8b5b1b5214dc4d78bf91a8633fc352877d08de032c544c42d26551c6638c850b0cf227c42ec826704ea187c5448dbb05fa2ef419e4a8984da099c3138a5385ce488251ec1831479284e313921c93b3099c13a86330a16046c67784fa8e331c643138e08908b2e843488b9c8e33187c9c782750e3237142208105023625c44c5844f277e4ef238cc61f271e09b4133827504ba21146e2844105fa046c19d833d059208fc4ec8a531426113c38c88df089e4ee43488b148e33189c12e8185181609ec38c87310e661eac3c28bab1c95284e509853704f631cc39883670f5632c44208a8c94a72c7c22788f727721a445bd49d9971e272c0c2897304f62a2481848458c3e4e3c13682670c4e09744ec8b5f108a113c5b28b2f16e6294c9dd869316a52dce227818514f60d9c9dd8ccf0d2631625b2c4df16d521165b28441108a4a7c5294845830a2dcc1b38e110f5e1cd4484884512692dce659869318a92d962208b1e96bf142c33c89f10c662d6e08d914309f52cbe2278537165e2e645bc8b5f0ca64e0a597c69927722d9258fc537172a2e745ad8b75089a194c93389ee954f177466349d98c3e4e3c63641098212382c4d38b1f02122a9c70589d9165e0d8458e8c9f06ce2c8453d4b5186420cf2597c1091c1617844c749d982122a9c70585e1163e111c4ec8d4306c21a4467c4b238bb21a0a590c18115412c7e0848e0b12e9178629385e0954f04247058aa6960f1104576844f16020d9c9dc8a7b160b2d440c28bb09577111468c4aa7954e2aea580ccd10d223332576cd431a8d2aee8588abb160e2b8e3498b5495774e7c43e8c930b9e19e42c88c7f10c206142238a7b06ce2ab6668869318b529ee53d9326954f0c84552cdeb0605294e5818b051602113c9dc4a5185ce39b24e5cce916510426679810913964e7c4d3896506c20da459b8d23089a11b43c187ab17b642124eccd4706c233ea4e5ccf3021225d2342c50b02363442084c50b0cf227c42ec810913b21f3c082811b18d20664223838d139629442278a530d0a26a4993877d0f2a13a428a897e94a7111c29b836114a6256422785152769294e2fc8637170a2fa49ca82cd163d29464b88a51154a334c5908b8717d631ac6514a5188a62a9c28a845314a613a43cb87a915da3844571818114a12a9e5968cad17262fcc55585b30ca64e22529c45314a61454274879715da2df41b28b7294a732b41b28cda93972a9c64c89cb15762e6c657818316ed272e4e58b2f19ba2e540c290851cba2ab24e5cc99089a11b44e587830f5638445098b750b66294a553ccd51a062c8c5c48bed154e) (q (ReplayFast.packedGroup 6 0x19c1168aba97770de422c8488976b196c7874bb3976645147d881fb21d12ece5d981f703fa3eaa5d9cf9d03f24372574c311061e2ba25b4c6c900ce2da4361461b8b76168c56941198232186a5d8c45d23d12eb63ae8ba29757078417a4ba1a47e0e3a5cfc5cd0ac5291e1198a4703f21b1a5cec73b0d052e6e0b681f297331a3c5b94b958c6205bc6d14b9384ce0a3a5c8c1e11af12e3e00f8d6897130c7c1754b878096158239dc73b027d2e0e1a6802496e72dcc47d4b7d880e14f41a6856696f302c40784b7784b2089a3a6d0bf22563cdc8b3902f0e9a424a5bac5cd0476181a5b9c2db118d2dbe31c868316db18a42b14b6b84b20884119833c96d308cc96f4b6784b22d96191833c83cb17040f24b63984e019a5adc0fd05852d6631c8b510c722c546854b57888a02425a8c26523d10b7616e88c6969b1414232811906012ce633c9308966f17d43034b2ba3c6286c5954b2d8cba218431a4b2b81a60a3a571c30f176d297e66285a5153121f6571939914bd209643e8eed104a433258fc17f03b52c760bf9342962b197c7874b118ac618c41464b0d8ac618c429e853f05262c160698024943709a4135802490c309bc5824819808a2062252c4a5093618d238bc45d0e2d0b6616c868f10c121f650d887c960f472c8d2868b23912c16138802495e73b2424a8f3e95db418c24a916a95c70c4418a8a6895774c243038aa58476019a305d159234a0bcc84e446d8c1611b2528c295052609941764a279d060a4c1348024943707240da8efe93df037414a49d59e52458c0df91229397197c23082710c6926c628791d3004a035424242d992820b645138bb485b30b645b7493d861e0c445dd491f861a24aa43ed10d104a3c4a430c8f918a624fa422c93f12260b4446242d385a60b7445641d5982a0c545e541bd837a07640ea81c51df91ef65d288aa8f2f142c4f84719817602f431a45e18bc244340e38f128e2f141427a461b88ca13da2f0c1c103ae3bfa2a4c97712aa12f44c244e99b321c5c231840284eb09d443e80f5097609d422284e90cc61c646d484bb0f2e11142a485e10b5e130c5c7832106762a94164825d1fc2272a2f0c50b097614c43cb85e10a261104222854906420cec55282c904ba187c30d842d027e34b408280cb059e1ef47f08844904f08a418147e992ee1a444b9479786420cf411482128e33142c3f444e981ea111441384e90e3236a2274c50b01ea12ec29888270bc2111428984410a92218438c87970c3e346430d8aed085a113c09f8d2d1602041406583671f1a13a23cbc5e10f9e2aec0828aed089e2c0427483670f2e1ea44f78b051c21211658a869116211ef629b8845171e113c2748f7b0f2e0d9c3de8b590c9a2dea430c0f504ea209c222932d2781217634889ae904f142c25d87e98a6214a408d939f027e187c043842d10b909d622282748fbb1f7434c869313591f7649e8691128109d664980f5097641fc13a4109821225d213ac44504e91f0646984c3119d1b062618968858b235426088ce84eb324c13a80f50d82294425d82c48d8309d452880f508821b023aec65b0b1509d607a827508821b0464980f50e3312ec72046c198da07c425e89850d2624ca0f8c9510d222552084c953097a260a07ac0f503e2042431d850b0cf21a0c2ec86790a1618ec342461da5e609ea07ac1f110fa142c08486790c761a0c3608549099a4e3c30e875d01ea1c62397c68f122903d63318da90a6e1a3c07a92350e5e1a54606472f830a191c48f869508a634ca38cd38f17651b0622b8b5a8c3b07c433c850b021218ec341861d0d821a142ec46c190fa152426d89a709b618ec9c786c123de4e4460746c189b6136431d938f160247bc5aa8d65181e16ac579461d8cf2142c084863b03e21a0c3ae861d0bb2142c33c8685977a2d4230ec61d0a9319e4285863b0d06109c241845708aa152230ec63b271e136c437430581f612d20f8c1f105d31a3c34b894084e719043238c0c83e31d74084863b0a1607c4182938f0d0a18cc12e862704e609b424284830196036c1af8b6b033e0ba430e90f3163a43e48c586c10e322d340c28bac8e330fcc5cf934d166d1b0608d84fa8d0b042431d8305271e07c428586790d0a396422a80db09061b0432f87ef088e0e42360c75d0cf2042431d8305271e1a1472c80db0a1607c422a84830d820d7c065939f17b21a0c174861d088e42e409a8bbd0c0248f491280fb231645848c791911e4e26c4833807703ae286c21c87dd140d1b0624f86571cc91a169cf81f10a910c161828c928a9314a459043058a1619e44f885d902120c142138b0c860b0424285867913e207c42ec82c58c761c64590811b0a5107c63ae81090c76136426684db16724e3c0f88861104e0b14595811b216204142a442c59672042431d938f03e22cac26c84db0eba133408d90b110c2209c082850b060a12241af8c730c260b12182d0b110c2209c22582c598fe0c146688cfb06ca38e48ed41f1858a09b45ec810909b61d7426684d90a16036c23c847f01fa42c429b8861104e1a1418187e903be08c4311865d057a0b2439787c10b960fb41dd835d03e11a1619282c48a93289c182cc7f0d261522180c40309f50b16285810909b61d7430e82c50c660974180848906be42bc5968c7321610c0616282730eba) (ReplayFast.packedGroup 6 0x141c1ce847f0a6211ec91e80790c7609b473280b7009203ec07e82df056e149c0708117027d399692c833a9af3395c6bc8ef49caf00cc05092e100fd35e67738efb1c3e3bca136c67723ce019c9b492dd0681045e92981211be60c7c13681790fde045a28fcea11fb50e7618c850700f234b41ce853109b6229434788a6873b39642968db70a510c66094812d02620c641df8d791cb24bfc28f839d1cae3fa41e48fe6873b147c18c83bf1af2396497f923d025a04c4283863b09b614b473281311ad20e740a581471fb10e766b483bf25fe04a4096866502623a341ce8fd908763f521cec3bf069e00a497f8131014a0ca40af86f32642016c1ce89830b76411421d903a873b0e7475081d720393a86822849520753a36194804f0f3b029403892928a3f0c641df8d791cb24bfc052923d025204b409883291d623a8c6b48ea1028e395c2968eb5087612540af86f30dde393c3ce80f10a3e02bc27181209caf141c7464d799cae0c846bc4e0987a60f2483a4d798a0e11fc298812901d618ec18c83bf014a48f409686651cae0d3c024807106521a0c1a093691d72051c0af86f30dde4c846bc92ff1d82382476a4ec19c1200a402d9091037e08dc8474d7980a2109c1df852723ce08ec22487a30b9a35e41c8834b2132425c1e98ed49d73413475c83d3209d3a3629884ef090939ae991805a9ccb3f9c1e58fea9caf18ec2838319077e48f4094812d0cca0d3c19e4e0f872200840704e099c120f241e38ed89c133b5c1e5909c9bd7072402d4665a51219ba1a7c683084e38e218cc12d025248f419485070c7611a41a7847f1c1e19ec213831901ae199419d833d05be38e41ec8e0901f602945808deb1d72412c66c8149271938261728dd301d5199618c8e0f084e19ec283863b0cca1adc71c8e09068138e65de84489c130b944a946b78d1e2552332c34f08fe0c6406b8129247a11a41bf83d90cca0c84075466785ca47ca332c447025a0294194866524be2c046f58eb919b21adc2654665825a497c1948b011bd6413c3339049066e19926f5c0a51c11199675c904f208e075c46185a911790c661a7847f025a029491e84691c720c6419e834126d237ac75c904d19b21acc3b084cb0cca413a6f5c34f009204a48684319814a48f41a7804908fe38e470784270cf6141c096812900e218ec5de844907b20c6466c86b321a20ca437a815f0292395c19b8dea9caf08b419d43198632434476a43198a0e14c4234822d0652395c18c80eb240e3ae218cc2f10631395e7688ec1017e038218cc14902be1bcc37b86f50f1e0fdc02a829b063210d472b868f0995395e76b8ec719c23d0a71cc34f08fe0124094923d065211a48688e389c7f124c2624e39828e03b409680a51602057c37993210f1e3364262848d09263b5470ec3d925fd383e283834f025a04a491e863b23f603ac33786829c134b9437993210f1e336426284931da937ae903904a9bbb0d2421a83a499b300a402e4b01814a3b5c8268029028e33640af434f826248f4283863b0d3e1a0c580937309b2109c1a78ddd0ba238526eec94300fa233a580c0a5247a3964098812d025201e4194850708ee116c29884ef1d4600a402e86b30dea4b9407e8e3e869f3964098812d0252141c58084db245214c42428101069e13bc1da8fe71f9a3fa464fc493128d2c0658085d10b9e2c4c03e8c9e9bb301f44704dc58032371217bc26305ed374e11482131be60baa0cfc04b004a0de40cf4dc580420e426ccc023004236626d1c8a50d2a228a6ccc2770fdd35e621a843d213535a605f80fc9a8f00ec0734d4386a60ef23d0c56f251e1c143d085be9a7335b41d28d25801e00543ef4d2383a23aa2376c6ed0bdd34562e88220833f012c0cf4d11835e065a3bdc77b0519342e2a083b30b1d0d6e31784fb06b6100a683d19f22d63f1411981f922a934168e984829a07118425a4d0185be48aa67fc2df17a933ee33b92bc99f3012c5c14cf58ae615bc8c344a78956129c0bc4c55a45e06ca15ac02b016604ac054811118aa01720b9c173077a383c01182b503652de60aa849116f133ce21d929499df10d41a483a299d30f646184ce5816605140884bc5879e10345e24ce3829620da670c0bf263d1b4601586d093db05544f64cdd9ee23a340e38f6e8ed31dfc3b4405f8156017a66dc6b300b93366991805c99ab09843524cd384c60c341504cd18ba209643034cc78c7618d423c829290ab192442a4cc58bae37625edc4ff17b504662828118996314046e94cafa412019a652c0771cad328e02892a89933052469c4c9780a24b523f5c5730fd64cca64ac14716f1001638086b300b600140d44c7f80e6387263bc0492422038a63ac049071d31ae129822698d3208c96c4c6781f20edc25a4c6581f20b0a630d1c923720f2c7a34b1590c22c5262dc6250c4e032262cc53d06f2158262ad2990d5d160e2c1863498a7113c2394c15861e23f2607c65d0b1d303620380669803050c09f80b91c0d2ffe2b88a9097f301240734bed880a019a08bc025022e2f8a5f5c65f19e92fa68828f49037244ea595c19516552f8645882d511fd08060f0820097b7149c6ee4bd9a1ea3ef40fd914a9577111455d4bcf83c22c745e5d2030b8d2aee55d85cd0c722f2633b9308948f1b24523868c9577173420286392612))) (q (ReplayFast.packedGroup 6 0x71c0eb81d121952c7658e852104013bae2b88f409d9704bc7c44aef9d962bba74bce971dd63a4c0fb8e989dd707e40fd8eeaa0a33d542a68f60a09f13fc27d4f0da5563b9a774c47f07253a5e74b8ee903fa3c3227ec45d09f9360e2e98d82a09b189c146504b8046008413b50498ba61582604c5d113e12f8e1128229044d047608e81ef18110476012811d17c5064e2ea838b032539ae047822482c339ac0b0504786d23f8a822c693135d40c64728905019a2232817c0b102aa03c280ec68f15553a2620a8e890aad1ede308827a8d571aac3db4ffba51a1e3216cc2c91cca0b621f7c3ef19dd3fe620e84489fdf23dc34888fa9fd7499c2a74fe98d761ba27f3c3eb1fc310a46ab4fdf8c7218ec40b4fd991f206144cc4fcd91de226406689689f8319741634fbb84c2078417d4b1f8ca23f02517c239145d1c263848b1e9f6302e498f4c238c76308a7d5c183059a097c7394f8d893a1bfa7bec30b05e927d600d89f49ef7010404a4f798baa06449664f758baa158a7b8c50d070a120a58acb1500493dbe0d2826305412a9e2cf8aa694a329449598ef894a329440df81b921d5294686a81c922291be652882ee82a305340a2815120a1059e0278166830f19ec1108b6882cf014402a8ec2805b02ac0b3802d03ee072412586f9030d3d1e02780ab05353d0e011801b18113c4e31d86770a021a0a59dc0b1028e2cea787c4ff0a16048277ac681044534162878d049db300e40484ed780860242107c20f04b53b565b1834d00cd3b4672c8507099a3b3e02484828f13484c22687889d9b0c5413182f49d73114c7224a079d72281c097907c9d93174c2b44ec7817202f427b4ec18a1e1222418c45510613ae60988a06991704c40958f74983b1a3c4a04bd39916307418a8bd2813b10f404e4ea389263252669c651034a334a412c1bd1049395e286848a9bd70d942a74ddd89b648726bccd51226e46d42b991c69aa33544897856d227135462b8856f236d341e683812f02563e3a683cf7d02624202577caef1ec52b865708f56973b00740344b5d9ece3fa40968ff896033f940968ff495df3fdc0968fe695c33f7c0968fee82cb3d847ab8f63087a05941a283c10fd5281e7c5812b1ef116a67fd8f6b025a3faa2cec59d0b51203e098812f210d16a64078ac915b61654568459d940e16a4563859d158529be5378b5d02fe2bba537c18303022b822d4c5970b522b3a503c5a50b6216dc6a4480f901e35442d08d4a901f166c2d68d5a900f16cc6a84727814a04c43748a6f02c11bde0df8fa6898f0a2c1a044a7805a37aa1e3c1d700c50e76016805c86331f9440c419f85161f42050c6f50e4d02160df800480672e3c0704003806648f41ce880f0006141c23f863b0d061b7436b83c70c3100ce0198003101e201c7508329063202940b086f10d761bcc99092cf0a0e0e7491e863b0cf60d3c19e83210a0e11fc298863b0cf60d3c19e8341084e11ec02480eb09f6093c2e686010ba208cc1c88023004208dc294848d0142067c6bc808504db00a403f419f8516067a042c0791766021408b40a182fa0282127c42708910286050826d1cad045e77c83c9220500ce28380790c76201c5ce84270066174422440338a0e0e74403863b00f22e7421380d501ba0124019855f13ea067a019c507073a11fc06a8079027e18ec4039239069e2e7419e834101ba000c4078329063202940b086f70e521bc435d86f30f1e045c91e830b084e01e4194846904660c8c11b823b089217e42e6858d05d6198c0198bb3094e131a019c07f1152093c46c88db0066166c87544a780f20214683849307923b22042c3c707a64b8c78b4003900e141c1ce847f0a6211ec03c863b069647fc8f692ff0a4e000c503813e800718ec0018085100e0d2c1ce91ff08f647b402480a506320ca40b086f10d7600a4040840b072214ec31a871914360382001c507073a11fc298880725fe149c24691ed069647fc4078329063202940b086f10d761bcc3c78e4f022e11ec91e80790c7611a4503813f1602131c00180af0176129c0a380f0894f1a8431a853b1d9216bc44e400380f204fc97f834b23fe01240528025094e051c00144a78696012401291ed23fe1a849239340800712340788003016a01fc33284a723f23b3c0fd8ecc96033b1c76b814714ab02d40784a07809202e4503480f900e0ca418c80a502c21bcc3c78e4f2642045c283839d08fe14c423d8049247a18ec2348cd9101e0d2c8ff91ed25fe123429384c51d8e051c07880af016a2c04503ca55024d203e40780a506520c640b086f32642336440386f10d76141c1ce80cb247a01e41af863b1126037406a813f11d248e41a78341067a0b24119894f1cae281a407c0a506520c640b086f3264233644038ea10f1e1bbc08b839d08fe48f403c807108d2203c2658ec700a23ae2407c50708fe18ec234894b11262e742e68ea312a216dc45948079d420ca418c80a502c21bcc9908117073a11fc91e8071077e0dfc1ec8cd908d20ca40b086f30f1e0efc7518447259e1bbc403880f132e3ae426585b11185201e23483bf1d4637744038eb9099616dc45e4eb99d8e3cec7a18147086a1e8a6eec5a90b2a132c79d8ddd1e853a8e7648f491c7e3cfa750c41716313a368fc8d4084db00cc66c805b27164adc1e49112822f) (q (ReplayFast.packedGroup 6 0x8405f8f5100e630fc1848f6d045e08ec11a82391eb63d7c7ac8f5721320bcc02980c101863d8c89d8f691c363d94410843724ad030e1848f6d04723d5c06182351eb205a400c822f1eb6078c3ef81a883c706fc87840c386123db411c8f5700a602fc7a8823b1ebe08d47ac82f3045e3d6c84c8c3f00e602bc01086fd261e4a648a192d281830c247b682391eae08d47ac8169045e3d6c84c823b1ebe02fc7a880c3018236346c5856b0af63d8c7b581c1228a078c0d44309867e3d6c114822b1eb23d5c20486fd061215ac9738c1b21f23a2a184c33f1eb608ac7ab80bf1ea208b47af82291eb20bcc06083090afa3d8c2b989228afb0cfc7ad822b1eae02fc7a8822d1ebe08a47ac82f301820c2401083bd241a3da47b5868b0ade311a204c0bf1ea20cfc7ad822d1ebe08a47ac82f304563d5c0b48c3f015e0084976929903d204542e08408867f030c0608021003e36346c585bf1eae0cfc7b18583077a03e40d9433f817e3d442df8f57046e3d7c1188f5905e6426493f8e8b01822034184823f0afa3d74195833f14d115f605f8f510182030c00f82b30afa06ca406c1d71ed516fe84f8c3f017e3d4403985bf1ed210fc85b8f5300a642649a987290be63d64119880d1ebd424e84c857325d600547aa47a187a63d9a3c8d0f31ed516fe84c80210032007c849843d087244e47b18f650ad612b41da8ce914860efc7b08e8b1ed617f469d87a10d6a1ca43c8824d0b7e07d49a4509380a6426461f80bf1ea201cc9a9872921263d7c7a9880da1b22032849d09921263daa61fc0bf187d452e3a88f6aa28b053c057802105e617cc8a1c115086a102627184091ec9386e70d83bca27712b41de5139818202fc21f843d08723da47b18f65241a350a642d2091ec9160e2bf85870c6915f66c58d8d0afa3db421e856b00e63dac1e58c8525a115f62be8582a26f051c7a94a0f84de283c50e50cb892a15cc865405f837e017a897c0a900b944ae64b83a2a22b498c9bb50f9838e3daa87bc0a91ea543ce0e3869a894f105c89340ab8156129a6cec5070911288621e843f08723d8c7b48f6507be3e32415c5fd04a11d461198237045a3d647ab8f5b02d236740d480ab0e0a1d4451085c110563d92878c0651d1543be24990e1a1423da25ffc1c717fd0fee1a383fa973b0f845ce91eaa1bb0a7439f87050ece124c69f47a19eaa41443d050db877e0f441db834b1ec136762b78d9c835b08c47ac807504563d6c02887a30dde06b286cc5fd1ed506b67a9800d865a057a005c15300a20a7400592d326324c3c00881ac8017002c00692b4a1ab08ac1168f571ebe05a414e90cb835a49ec92850bf9eda10f421f84391ec63da47b2852724110ae60a381491e9e0ae47af50b9878e3daa85bc56f1ed542c66968ce0a15f0f24850c52d1ecd42460a487a29c0701d49694d3998424792521c35323c91fae3f78e028fbf15c47b547cb9eb23d547ad821f03ee072c52145f380ea4bd200ac015077e091a00ad0991ed617f421e8573213e00543e585f30e4a08fc69c825106263d7c84887eb069208cc3ef8f64a13f07047b540158ae610f4967930f074a005499947df9eb63d640b4857303524c3c3928f6b0bfa1f7c7af8e63901a3d4a3efc43d0fbe3da47a980ad0296424a3efc7df1ea605147318f51213713c420247df8ae2070403a843d0fbe42660568f52a12f13c490450938ade07043ef8075183d1f7e3ef909182d2307e1198f588d3715bc60f869a905715bc0e082331eb205a4973882b253a07dc3568f55224e105c7b08d3b10d63a2a847c157029e3da42788f50983f00040068c1e9f9f054c7a784ad1ad13a167428f4e9cc7051c0a28f4f1ea24cac6704d9d84763db2642c335187f3d440a28f5298373dac0dd926b1ea9301e2b98345087a0eaa602cd9d26952f4e10b881897a3173c7e74bc1851a48ac5dfc04701c5281e5038e629613075c0e4910495ff30fc6424af797a6311c1868c0695eb3014643830d18812bae5758bd1062a306a575c311061e2efa250cbd306220c3c5e044998942126431a4ae995d22bac57b831516112ba65748af5061a2bfa48fcc15123e250260acc1512293d067a08976a10f21846d6508591a6222c06688c89f5f114c7d74fdd868a37ea7d0c04b07293c2602080e89ddb0124074469b838e1a6a773c14d27093b7e45588b7019a222274cc41d224d27566168c970def004c1d141cf839e43d489181b91e51073e0e781c703763bb20e7d0cd03a23bfa0e6c1cd21aa076477341cd839a073c78445e18bc21bdc74c81c11d291bde0e381d71f4117867da86f71d3d06f60de85e113a9305660a88fe9087210c76f8ee49e833c6447d4efd972a066276ec58114a13b6e0dd81c71df5363e6c7909f038e3b6a6c7c1d103763b72273c44f1b1e139a755ceab1dfa3adc0df901a9e1b031408f4efd9fba07047544a5194a23bf47a08f0c994f15346535081912231e634988a695c70c445714c7197e630d41868c70986f30dc5fd830d18f13bf652881cb03a206ec77e507f92aa41f6349892ca0f30b3445950679b920e32831c8b10d26231a82cc4551419388e1ec856096bb388c5ae500f86fe20c27f6c4d926e53ebe1f98faf09cd3f760e381d7201d3e262eb91e09f0f189c31885889ca7394c7ee412f9f0e41e40978fec9e83) (ReplayFast.packedGroup 6 0xf4405932f1ec610f47b5923d1ec20f0c1a283a50ece01547a981e3057207a436641e384623d647b5822b26f63d6c10f8f55039607dc522403da65e3d8c21e8f6b247a3d841e18345074a4b3c02a85db1ea600042c681e3007a05ac012854105763d3c1158231028e3d6c7ac90991c05078e2ed932f0b1a48f466f82311ed648f4828822b0f9506b60a48f52822b3d3c0a98e8481ef142422440efa1ee3a2a063c3cb1bf503061188f590d6a1ca4356876f009e08ac11c82371eb63db47af909903ae17f421c8d6b10560c4c2f8409987a222ca002c22f1ea63a2c7ad823904763d5c3e48f5e800300840608f4f00023d8c0028f51013210f421d84351eda3da47b284f108023d4c2208239045e08ec7ab8f5b1ebe01b43e48e8a813304540d68f5700023d8c0608f4f018e02640f18f6d0ae6002c7af822d04663d6c7ac909f25ce1c143b38e1f180e3d948f38f60813304540d68f5700023d8c0608f4f015e026484c8f5b01de08bc11480f71eda3d6436f85732229078e08a81ad1eae03047a780af047608d47af8f5902a60a7453840c7822a06b47ab80c71ed200147a880c11e9e02bc2788f6500ee078c1288f6d04763d7c0a9832e84a3078c0028f51018e3da42788f6509c604540d68f5700023d8c0608f4f0ae6002c1ff8f5f0b82307a0f1c115018e3da40608f4f015e026484c8f5b01de08bc11480f71eda3d6436c8c4503c504560638f6900023d8c06081151e9d06b61158f5b213203047a782371ebe054c0d641e3800a3d440008f6309c613c43ea8f64822b124c85040c7818e3d5c11b8f5f018e3d5c1158f5b213203047a781550359031e0638f5b00023d8c08a8f6d0ae600047b180c11e9e02bc114822d1eb23d7c14e81e313d90456063822f1eb5031e0608f4f02aa00047b18495015e42640638f6d185a01d411a8f58818f42640608f4f02aa00047b18495010b15cc84f808481871f7c042cd6d1a4a0eaa002c005018e069a002cf5b2132031c7b680051eae03040828c5b1e9e05340008f63015e08ec11a8f5f1eb20a7417980c3010a045421d84e31ed214a42309330818f00147ab80c11e9e053403980011ec615cc21e83091eb6426484980c71d160a741288f5e861300047b180051eae15cc0608f4f045208b47ac8f5f02d2435414e90cb21dd031e0008f63087a031a002c00503d342641158f5a800b00140f4801f046208dc1158f591ebe3d6c184808483d300047b1843d07e9031e0608f4f029a01cc0578ca2810b03047a7807300a20bcc64c8f52800b041400080c10472316c7c385890c5e0322000c0c11e9e44dc0638f5701823d3c042829d1ebe00042b5800503d23a2c128c22d04663d6c7ac9099037e17ca063c1e91d160014000808501823d3c0288585045608c47b68f6b1eb63d6411b85fd2132075c7af8153018e3124186872904a107a61f0801900d50016002831d1ebd00160028e8b000202140608f4f00420a747ab858503d10c760028e8b004208ec0f4d0bf23c900160028f6b03ae071c5b8400583d2026c04f80010ad603047a780af0042018c1df83b5091a03c48fe80051eae16147b68f6b14421e820f4c0851ed603bc7ad81d70d6a1ca4356929d0136000404281e91eae161411b82311eda3d7c7ac882b061a031a0f4c0010ad602140608f4f053a4b9c60f8f5e81df03040778f4e800303047a780af00420ef41db848d07c23a2c000809f013603c493b831681e708ac0e38f56800302140608f4f00023d6c077c22d1ebe08ac14e8f56800300841db83e11d1603047a79099226e00841db83bf077a12340608f4f015e03c461691fd0002336a042c01901de02140358e8a810b07a47ad802101de0ed4230848d076e03047a780af01e612747b4815501ee47f484c856b01823d3c6c68d8b010a3d5c2c18585018a3db47a8843f18fd03ce0f48f5b2132008407783b51ece03cc8fe86b31ed60f4c1e340ef877e03bc8fe86b307c23a2c0f48f5b213242e218bc3d91ed64dfc7b040ef81823d3c89b80ee81e703047a780af091a03ca077c0c11e9e02bc07741e981823d3c057822f045608b41148f6d1eae3d7c7ac8f6b0ade4ddc93186df1879078e93d9376818f031c7ad8a5701823d3c14e8169018e3d6c0a9807500a202bc01081e30e221d2c96981e9063a17ac0d3c22f1ed9031e0608f4f02a602bc01080c71eae0a740f1874b0811031e6c58d8d034e3d4406280c70b060c5c7b28075067e10e41fac2391ed90c5e0d38f51018e0314010801f1b1a362c18b8f570b060ef4246830901823d3c05792330dbe0fdc2044317834e3d440608f4f02a601d402880af004205a414e81e30e221d2c9698c83062e0c7412090970e7e3da4380851b23fa48ca0f1ce4f261e03dc4e99376834f03047a78153015e069c08a84e3190a02bc0608f4f02a6069c08a807509c6078c7ab829d02d200842be83bd091a4c6492883f517f915f62b593770e024dd4204cd3d1ea5078e03a80c11e9e054c02881e318921e7c11c8f6d067e15ac9048f6b1eca17f42e085ee867f03047a78153015e008400f83bd091a4c64184c2970365078e11c8f6d087232120d3c0c11e9e054c03a80510dc61b94990829b01863d5c11c8021217e3dac8f283b51d160efc1e340c38dce0fdc38a86e3261e05a414e87db034e09043a740c1815e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178c6ac474f9aba35942ee8d628d8301c402780a3210512fe25f84c10d8112fe4a284bf128d1d2e28684828e7f01d4414472980923ba2392c53b14191c8625a80b706091c562d08fc68e23012423f921101cd1c1613082808e03442417991168dfb0b845ea46e785ca1dea372c2e5051a189c33846df89b647ca36cc3f3241e17120fbc53503ed1b4622a8da5090601241c8802106a20d341a584b524ba03ec99a806710351b361328b588d6b06143d3872d0f6e1542355c50f028507360cc819d0ba24db20dbc1cd036d1aa616888e68d371a3c56e461d925a185e34c89508be7051c0ad45f19446151490d801b01c11656130861c8aa7154c2ca8a9e8bdf2404168892c8bd730841da45c78036007c07145bf803e008c6318d830725165654d855306c62a3a2c2c0d901a64cfa2bec04914d9154e9ab8a9a8a9f227c4b780cd11e514960668c6e875710ec24a83aa813713143c6878f251a1bcc1d1809f0136056a290c43b091e0e8c7fd84c489cf0c3418a8c5c893b0f3c6719323225d103e05986d0881304fc020813c87ff02f480b43fd9ede1aac58f43f78b8e38c417a43f58ba23c4a1e3cd89032202121d3c0b902410e96020808e870f0b84915437b98420ee219fca990b6232f2061c1910d02030c6e18292865f18f491082850c690c7631e8a1b16c618d218bc93d1799073e18b85950b3e2a3a0e6c1cf038a073218bca910b562b0a189c5990b4e2b1a0dbc1cf039a070c0db8ef88613185c31091f483c7060c0f18282857717445e842b9803e00640cd42098412154214ecd890ac909462869218849b173c8ee420d841a450488381b91e99083676d8f0b03a2435a0ffc5650c620a4a0fbc3690a9d07a61c3932883c739742a941ad8a824ea20d4c1831ce5001e0038fb51f3e07dc7d641a7819a139a0b2c6250c660b020abc639257104562e885d7089103de1f9840f1d71030e1bc838b0902289a060c1ff0a4209ea04ec37b1cad02162ea856680c70784766405f83c2456201ec18f01be0a4a00aced3211a06e4844400b982a247c1888315122d001e003914703f643aa003c1fd03f2437a002c2670525000600080051ec6018c01e8f57002a3a2c0df9099009e001c7b582351eb201d400592d30be64c842b58d3b23da3d82005c007000a3d8c11d8f5f02ae053c7b48fcf1ea1001e7b580071eca01dc7b680051ec60004031803d1eae005474581bf2132013c2fe856f0ea23d7c0058ca51ad6149418887211055002e0d68f5e800f3db400080051ec6018c01e8f57002a3a2c0df9099000e3d7c0058d431b9e0efc7b581150d3612b40ab8f68801700f40028f6300c63db40038f5f00023d5c00a8e8b213215ac00583bf0f22423c904400b807a00147b180631eda001c7af80011eae005474581bf21321bfc246800b1e9e128c2568f671ed2055c7b583d30d35001e0028f63000200547458063007a3d5c0df914a800300147b18063007a3d5c00a8e8b037e426400081151ebe08cc7ac800700be3db48f68f61005e016c3568f6b253a15bc973405f800a3d8c0038f6d08723d94031803d1eae426400a8e8b037e000408a8f5f04663d642b590bf25ce1bfc94e86ad062d001e031803d1eae426400a8e8b037e000408a823b1ebd00060028f63002a3a2c031803d1eae06fc0008d8d1b1603ec07e82970952128c2568f671ed210fc21b8f6d1eca3dac1a983d3046a3d6439f929d0d5a017c69d80271ec221844eb91ec800b0004003809f0009001e00a8e8b00c6426401e8f57037e1f7c0b28f6a800b00149f080850876001c7b4408580c600f47ab80151d1606fc84c80c2800f005474590af00c600f47ab80151d1606fc84c809d1eda3dac11a85711eb24b9c382929d0ece1ab41d3800700bd001600a8f4f010a00147b64085802a3a2c031803d1eae3d3c0df9099013a10f404283c9092a438201ec063002a3a2c01e880d04723db486c82311eb208dc7af80c101ee1c8473140f780ea426400a8e8b009e42447a940c184723db411b8f5f002a3a2c21e8f6307b203dc7b5403d84623d6411c8f6d00c6426400a8e8b1ed6075c2fe80c11eaa21ec01e85c10e4a3d949908ea11a763d82060c06304723db47b585fd002a3a2c0eb82371ebe00040b580c119f203de7b08d3b0d6a1ca473140c182d6018c00a8e8b03ae08c47ac82391eda00047b285c1018234ec7b0804b004a0d2c7b183cb1525018e7ad80631ed503ce22480f723e903be20b844880c7295c031856f034d018e00a8e8b01e608bc7b680151d1606a41158f570b1a08a47ac80ef045a01d49738f5f261e4a743568063002a3a2c1e883d31ec23d9c42d8a21041a3da20d4ca57045e3db400a8e8b04523d6407792e7253a1ab40d48f63087a05920d4c0151d16436c00a80631d1505961e586a8802b05947b18f6b03523d5c2b880151eda00040f18f5b038248f47b0823504760f0c7ac8f5f0b024b9c7b3870521ba1d9c7a793e11a7d078e00a81a6835300541fa4165802a3db41178f5b1ed63d4c11c823504763d5c7ac8f5f038205a45ce856b03524c3c39283fd10d63d5200acf6b002a15ac2b68b9d1ec500f60fb824c802b3dac997923d0b023d9c01e8f57002a3d540dd8164802b4cbc7b1843d1ed648f47b083c3068a0e943b29263007a3d5c00a8f5b04523d6460d92e6807b) (ReplayFast.packedGroup 6 0x281230dc68f0c36297a828c2ef05853b4e33c8ed290eb1a5c43a5033913a257403e88d8a02f0dc44d84cb589fe1a0a522c023003a066a2cbca450b2e291465a4ffb88ae140432380b909f516c634785b089fb1c5c62184fc867f1a3c19f45b1918e16c44cd4fdd8c7618d433e84849f9f18ec33b84570c693f1e31d91d316593ed619282be9f5b49841124f878d1e1a5c5424f73898222e27b2c0df1ec9276611089d904450cfe19f85bb0b5e2b2a7b7cb0502853db6317857f097130f65388c3c9d9f3b3c2424f6b8d02181a7b4ca71099a30f61c88c3c9ecf02e40924f6581ae00927b1c69526b53d860d78c0e9ebf02dc5ae4af5816e0b0a506c44d019a2bd423743ff87fe2832669c45f274d311e05c80e2955b1adc5564bdf8a0e2f7a608c4cd18792f7e2668530978f149c6694ae38116144409f46ab9ea2022c35544e78a123ae2186c30d178e0c342738c10861b311c1868ae317bd320e64184028e8f07843a349d980860672419c17903e51ea613d87310f76276466845cb8a6e1d0c3a287a90a2e1eec2aa8833081a172a742c5d10f2132d67428cb48e8f0fcc229810b0e8e13b27aec04b23a53ba677487ce9eb71a5c4964f5992020b544594f578f4a1ee49004f5588aa4e9a7a9c4891aca116c22c818f031200927a8c50f090a122c22c8391008a050a7a7c091024e04fa61cc2851871316e317863318b53d1e0d2901a9da33b444494f078b8e0a4a774c121074e0ae40024d3b83021c1c12087af0e1634ea3dfc7bf0f653b6e31e824c9da74ce407a4ed1819a23a2766c36912853ae62eb8e2a9d4b1f2413a4e91855e04025b0cc2f09f127662ed89d8828305045b04e8b8bae27c2403c8071c952a462eb808b0449201e40387ae8b2f16c42cb8a909d0b16945474e63812a39ec02084888e970dd43a54b0581b22c12729c0b701f92a9e29c8aa69c6f174c718c5091c5538be2e789c89c5b097c13f4d659aca0a4a70fc0dd1b0a18cc7604e1b81ba361431984849bf7173c7154dc19b820a4a6f5c0e30525373e7d381d91d291e3e1b385350f1d370e2cd92c09b8318cc9b94db381ba3b026cac5011b65363e0dc905a9b1b377426d862526e5362e6c790a51dca06e48564d87908604c42f04d6d89c604426b2c6330911358e06e8d0a88cb119483842278116175c1134d5d8296056a6adc5d11c55352e0e48f069a8711948374cc388ae475a65dcd431976352c2d98cc29977169c2cd8cba9a872a5c564859915a134fe31886270b1e08e47c34c39809630e269ec37d209134ee2cd91ce9a4b487431185649a17143c24544dd8c46189426e8d94999b469c8d085c1229d32e629f816b0ac504be0978e5295b7430484a812b206504be097813102563dca403c71f04010b3e40382cf26be32e42dd8ac6900f342c666880715b5342e9ae935f0b5a2a5a4eac07d000119163b380cd15e9003e4ea800f22551906322864099f313645f5c50709152c565f58b1488cb119424a8491233511968ce849323450dbe235803706dd118e33b863508ca118c0124c1b8c5e306a679c4ff1b812bce0838066885f10bc6ab4a9f87422bba4fcc47f01c9279e5798f4a85fb0bf4786424b8496279c4fc49c98c762722099c133153d33968d991530b8246b266dc14b02aa414a66cc18103062b9a669c45d096532965c9922b064d326645180cd11ed325e34789848ea304ec0a18505024d1d3e3a8874e841309040c08208990b123c248906c97a3189c318858a9473060c5e8859b1471320e511881e8db3114c08586d88ed312f490a876907a931fe62e853524cd31762cc85351bd5316e2f585929893116c0704bd185ae3a4217bc2f71c5a2f42623cae3185131162618a98987f03e40644a05876e4b2a4f5c9eb0de514664308c3e8497279c28c40a1815a092c050815e93d7393c4e949e793d6279c5024c3f8cbe4a2c84349e7862a279a61ec4551bc130161858c04983f25d445280cd11f1306e064933e85ef0c3417b49eb861e0c344f541a984c206a260acd57043d2bd671b828095d72bac57a4c078c62189c11882350b15191e08f84fa818b0314092449788a6145424b46418c8e19045fd49ed828a27b2189c59f06250ad60a282b4893b00bc24e4bfd8c7641625e8c2d119a52f3603a8f4684eb151c13a40f58a8e03d25d8c4351d491f5628387d48613142418441ad8cb606b25cec50d2749291e94b8a4696ef028c66c4b7184b234525b5c65b1a152d662478cf296a304ac6724aa58ba22dda54fc5011b0d2a6e1f4910a94e311547684a698c4218a42fb858f0cee48245524a578ba22daa3f8c0b10fe1277613c89dc94ab18f45a844bf8cee2ec2084c4bf021128761378a1c948b16bc8884a2186960d5424449ff808e489a4f6c0a513fd275e07080e5009232c24e9c14d14a90eae24a8053192e0eac0d2929a84db07e413640a7814e493a48fc3c31fb921ee06d80d5267d21ae1a5927c8e371344368871a9057174461148298ca23dba410c5d104b207345bb480d8a1e20c23b6cdeb06ca1db23efc6551f2e08e495147db835e05ea3eac4db09091e3e3c78cbe8f97032c9a347c98bae47ea3dbc535163d1e8628384db0a611e7e1b4878f22ad1e4631d8de28f1f38bc3c1476f8b4e069489a4767819a11d23b2c5511cba1c123a8c7511ab6179c6af47518bbe)) (q (ReplayFast.packedGroup 6 0xa3c02380e300420ee48c4824726f63cac5ff91248bbb1ecc1728e6f23e648842fb86210c4e0a341478247008e038c01083b90bba0e3c71b87288bbb39e42ee85df1345438622693b921bf1a444cd50af8d2226125a5c69112ed1ece4a887b313010cce1b383331fe51ece95d87b312e5267e3258d928f67113417289ad1222230c4cf89b321be265c3d98b4b0e8242bc46f8063124d267e2d3899ea1bf192c6c9899f9cde267a667cf7f199d437629b9382a1b70f3c1e491831432462286ccc8d11e93c9e8c491250ae2464a6f2cf27078a46126afc3671bca32fa646cc8d21ae36a2664ccc91abe16e456b4b4ba54a06445a582949923324466550d785ca399280fc3630ed136261728e6e977719dc5dd4b2d9b12218440d430188ae0c041a684fa8657380499f8b2c844f089c1148a9084030cac1004bdb870a16ea307c60f08e52c7e29c85e7163d13ce5ed8c3b0a4e13ca5ddc5d50c72407a1e3cbbb1aca0e2c51340c3818606441e38db117760e2c50d4307874e0c1a6c1cdd323c6360a86ac1e9051d0c0622b8300a19725642608942a17f226426088929a3b060c68e50b984f6183433450b7a4da442c0a150af84ce1c0c5c987cf032a311a709ce131261424611b82310425326633b84ff1ab52efe64c8972875b189c5df83ad14353d7e32d8455099a3d7a794c3c51e513db631e9308878f3a0c1e380850c6200f259bc0a3166d07a631981e8940b14ec5024ea58c463db265dc5111d49165e2cb8cba892f192c24b426d814609b26c1cdd31b05386e2878e1a969b00845a6473b8cfa1cea6e9c53d21210eae21d83aa978b0c846e943fd8ca20ff238dc6570e352f061328bc082c302a40b04b37806a2f123f8c02b0fe116fe00d85be954f193c5534b2b96562cda5a5c049169542b657e80ff04d60a3a852c5d30ac52dfe00e808900922dfa850d1b323820f147a64f4ba36246f41e28f4aa13f467c79983c523312e7631982871739046661d912702313fee2018ffaa13308d42c6509780920e5284ac36706ca255a83dc65b076211542678304a03b18d43f7847b18e93916722871c8987130c4bb4fed8982261264bc63d08aa396453880d7274d30ce2608c96814f01c40534bef98662fba5cecb9d03d1117e01083b308bd07a61348f6503d2286a722c38106e23d948e98fec9a37142c69680b9027d1176283845c9a27143c72244f3866a13ca619cd131a362ca40318c328b77037470f8ec1032a16ea7c3c2eb1cc91fb626c850f01ba386c9b98cf91a5a18ac3f68e2a8233149c08c4f55842e0242783c35523a9116e07f8afd08b64dca76ac4d91bab32c46ea85b706e2100a591c695067e2c8a4ebc0b913ad3b2e12f861a9917133c6d54af78ba24c145b844a189422bda570cae119163b2c83d43838c6209a413583832589391606e93969bd7113c7224cb984ce3ba264dc023004200740cd8dea89e7449c258445d8cb60ec426784550e424e5a08cc45d023213ca22fc45f06092efe319826b06092cde146829501b2286a593cb0514360a3a16ac2d512292c36146828f05722efa2fac5f50b1929d61348f06867f111c19f4a4d87122c32515cc9b082527262938bde8d6f1a3c515461b819a16f219fc61b067e1ada43ac6790f211d1e12386ca8b7706348e945b79ff636da2d7c5d713910cfe76a85bb0b62198c19f85af1ef20bac95f8f868b5f0cfc2d7909510e9131e31d8f54867f131c19f85bb0b6e141c2e68c5919ae45ec0c68e2b166e3d943108e59211116de66b84c70c76173428391fb22f62aec29d85b719722c9c80e8746948f291c19e47478b62425c3478a5b138a29d456c8aa3158229343a38ab4a03b18ec28391fb08ae2e3c3234cb9a2f60e2c2fa8cd70b9a14ec3ae8cb9032d3d7e72c8c3d07661c8267dc5d319f53d6e02480e29db7206469644c7898e38542638ed58b7616926dcc72b0e6e485a263c4c71f0e16ec7ad4b9585d64afa263c4c70d6d299e70e858c898f16ec263901c8e8f097c3a344c78b760cfc66b817d157616c42618ed5098e3de43478ab514ce271452d8afb84be2832263c33f098e19e466b917b157614ec57d82670f9e2e5476d921102412e56263833f0b9a36e257dc5cd0c7247ec5c78b9524821f3c98d8afa8c8f13fc32344c78b76130c76a833f19ae45ec0258abb0b9a18e47af8b37211218847188e2b071e484473d84ff069604942c68603262e131c3478b5d13892cde1158b369ebf0cfc66b853b1ebd3b5676a90958bea334276ac33f0a76196c66b917b009618e47af9095088a30641c78ed5046e2daa7afd2411ebd425e3478a66a12b34fc1d98a1a93630de44d850598c72157482c5093817238d2848c377209108861188220a11f1c64071508d8086011c0a150898a764a8c1a58b0aa10f035406d829ca10711846334fc786f23f1a2dbc385209116d61c185648b6316c42da85b7164541c62018c3aa0b7231c660c69111851a6e34788c68b6b16c42d2c6950d35088611582208b47168c3319361152a169466045a38b7616d42d18ace9f8f14ec1c58fc68b63111c2d8861b0a76416a837c2ab183141b6033822d148d3d7e2228afa9ad335a47af505b8cba17d40d8858a98cf197c6334afb8b9a4b1457d8562a0b311dc31a50538cbe11547ee4a5f848e01bc2b446cda3c614f43664a058a7a) (q (ReplayFast.packedGroup 6 0x121431584591c5e2cc41c8434f826a19c473282e500be18f4283834f08fe0a4c00283c704d22e7452b81f31cf6141c3168e1d177a34fc2cb906b06bb001c921434f86ba017c09a8e650ce218f428382e51fc23a845528e8916620d3c5c08aa5192229441188c33067e0f4c74b88e086bb399402f8dc101be19c431e8507026a0b9436e8e2f1eb21e446ad80951eca0d2c36e8b31069e0d740fe8231067e2ecc5898a4b0b662cfa1aec6dd0c022ef42c6859703f904d63388e6505ca017c09a828b050a36542838a210912122c7a991d50c5611646618e2f166238ac2038b9b1702165c300852d1a5638547a541358ce23994172805f15c204d425d85071bc21894315862f08b238ac5c084bb0c020ed42c48597215904d673282e51702017c8698d650ce211141ae8135074a2a921aec05f21a6359487484790ce218f433b852d0d0a03ac27b41358c7a19c402f8e6505ca43a42228ae121a6359406f8095026a3a24715835d0c020ed42968bbd067a2d3c119859716652d3e2c6823121f22cce7a58007166634ac3478b4e86bb3994338863d21a6017c17290e9026a359406f8445012a2b84011826703e60d742cb852d222a0eec835800726263d2a1aece830c7a359474480df08f20a1c57082e505924cfc663835d0c7e0e642c18c8ca1f30cfc4cc85b31189323631e911514a223145918c8d0cd143a6732805f21a60b9424184592255434e283805e9fc718ac22c804b1ee738bc1c84cc399861f3a133c26716130e9c3e74ae196122b82744cb69066e019a619c35f1c5e30cc4708999114a25940c0807d1d113d66717801b004627d4513848116612c262e6853f0acd2b862e685670c6214f47ac41fd9f9645b48828f4903fa2c244544acd9ace34fa097c12f03722b82553c7e70f6a1f8c3d38aa725823f8c5664aa795862b1c5578aa7158919c65a386709eb33d941494c8d8fce1dac1ea88bd06ca22d2338ce65059219c46464f0b9eb2254a5aac37923c52cce5998b54999f260c4c78515135d32467b988c49437333c64845dd94361772775ceeb0ade15c48c44eeba23615b48924c619dd63c0c2b68f0a94cf2d7463088991136145445342fd8b4a231214ac1a515c1017e036805f0dce138408486dd052a3bdc17e8267000a04e43e7825701720cf452880e305fe01045d988a882732a9409c8d5a85fb0a5402f86e709c2042453a8ef714ae43a4869833d03e61b74533838d05fa37ea533c29500be1b9c27081091dee295c87490d3067a2e0411d8a66a1a7017c37390d3052943a602f86e709c2042436e82950b9a15a45cf86310a7a0a4c71b8c74a1a704242708b810dba18f43018bbd21f2299e63483bb17a2299a7bfc33f11893c6e5d992429def08ac7bf4d4b9a963c6c77b81bf21d1352e8898d4b21a5423e024908e99371a6c46242fd9fc210945d98c7705260bf45ae888a974701241c9405f848e017a533c3b5077645ec64d472f8e5e244a2a4c6271619017e14a805f05ca13840848a67067a08dc89b86dd050a111411d8f6b16622e8c1c6854917012e8e14a8e2b1662180464d8ba2a26f0cf411d8cd094cf017c172810909c2299c00e804b22572e041da8c6894cf017c14a8259227208ac17284e102121b741428d010c7a2ef453383bb0cc244dc6348b8094cf180c31e858d2256299c1da8623258a326a89dc8a1111a223c44588951c7a226a02fd139052a4afc1a0833b17260a3c943823305fa189c91084e102122d7445288a1111e222c19f805ea2730a5414593aaa26f109460c512b8c0617ac2c65115888a181498b8677080a4b72888c6ff25b93bae2b78eeaa1f310941c64f8b814602a47c550f795321a3c54b41fba19a3e8c0fd9108a1c3106420149959e9244145f481c9045645b214ac295132a199c6d44cc99646332270ac97f26b2262a4cad0d709c125864b88995131637fc4b04c07a7420e4a581c22b046e0ce214ac06d052915261dd8c68852b0a542a486630212138436e87d79c6e1122393c5c12395170e39390c8852b152433184e102121b7414a838d084e38c214ac5490cc604242708b2321c233fc3208e1518d21bfc8e183bb076a3c1c010801d01c60a5414980050592097460386470cd245643f185c30d2a1f5c5818972a1c3152433184e102121b74870804b071a0e4c27393a0a1c3152433184e1164604248d786dd1c2a31a41da8023003a066c273909521c24dba879c021003a038a870c96d21c225ea878c0850baa43c43414b538d2a1a3c5a950f1885e31aa3a6cb5d0e9a224c44b8363112934ae7888ce5078a34aa2a4c54921df0b2473250eb805600a40004ccfa6ce333a86dc0a902bd4356024804b05293c467a28f110b823d32856c82325e119c62a48671278141ae76e8f7f846e0cf2795c84300061782510c28b14420ed273cd1cd22b617048e24de59dca000c74f4d2ba38246d42e091549a1f442c123806f1ac9327e7de800321752afe23f837521a91ece885824705291b9631984868ce3136c33345dd9eca0a3a2a4c5dd097604246fb86e505ca42b433886270caa152414785f7008e038c01083b922161ecc7bf906b193e46223d9c7b321b63caa3d9c5df1a1e179c25e8d2a8bbb177442e87b295432a841f98abe97ff37948be47b39356177617292bb0f66177473792210bee4d9c3139193051a) (ReplayFast.packedGroup 6 0x1f8c3f387410efe1dac5f7922307aa0d9c69a404d85ca199a00ac01505720b7c07d80950b76017c00a828b148a0ae4943833705ca0ca42d191ff0452084c0fe804d170107f62dd82e5088a0b3a026cdab08162f1c09287c12086170c7e540158b76025419b82e500be0ca431e801505262e0477b804d026b10b497d404d84d618cc0028dab009a07f478685970f8204d220cc41b08321a0a133d1c30e4e456200ad249012a16ec172805f065218f413c88231c562ef420d82cf045630ec6088229045e0e9c5e28b81026a099c46290d9002a3c4209acbe90269208e28485ba901f36c40c886311ee91d760978c9a8e9b11fc63b4685899a0e32333cd2b1b5116ee04a82570891168e19f8b80825f04bc74742fd95422b5a09cc9af14e60c54532409585ca04e414580950d3e186459186c9251219bc358833d025608dc4e181c10d89025619e809502720a2c172863d046e0934718842d05f90cfe63488231e6a42b204ac33d02720cfc0c882e5051608dc0ca809516ea0bf219fc2e5067a0cfc09c85bb051608dc97e82fd9b46265417e433f82720a2c02f833d046e05f4172863d0572291467b823324ba291c3a6833f0bb24c5a19fca47262e1a0425d8e590a5a100c300868518762e04093880f067e199c2cb85a30a661d72333c3d10cce17842d990328ccf0e3456b86671542341c816480f871a258473c8ce519b6154c75585e11086203c8198851112e37fc44d474d867a04e415c8cf7046e0a2c02f8e59050a0b941948cf31dd20e345c081270e9a3e0c74783cf07a62b6a4cacd871d551f067c18adb0edb0f3c74746678aa626fc4dc89c114f626f22ddc23315ed168e7478a251416168c2d989c28b4728943b68a10869f2bbc74783c51a0e00041a7812d1fc913ce5da8cd300490d3e7fa83c51fed04e609c834f1c6e174c67d86290ace479c0338233030d0d3e09c82e500be18f41a78e59052600140ff8a750c5a18c48788e7b03e63bdc52888a9000e2c8c462434f8272017c1a784cd18ee337c2b2862f0c4614f419e9369076e017c29684b8869f017c09c82df09e60a1c172833d26d228145cf85650ac63dd49348c771cf619ec1bc8c97074e0edc11d823714a2168c1a790f68b470b9466485a3154235e4568434f8652379409a83c9236a22d446083f3117504e6172805f02720b3c30c834f1c62139c2dd84cd14ea199c00281f31dee2944454842d000d199e02f85bb099a29d41728139059e18641a784e7067a3bdc52888a9064207cc92480068b770b9409c82cf0c320d3c2738e3100be16ec72c800514ea10b43e045bb85ca04e41678619069e139c718805f0b76199a3e0c1f3000e0d744ca88a88ccf14241678329067a3bdc2988a510a4e10b411983a7026a001c1ae45bb9c62017c2138c10869f112409cc445069e04e453a82e504f216ec52b81f3071a0ca477b8a510aa63dfc01645bb8c7a19e498b86810d090d3e09c82e504f22e04194833d1dee29441198a5701260d3a1c9c00707a63a5a1aec7c111c10d3e1c6855306ba0d3c016cf39220245a4016915286bb3cdc8b390ff005a45421a7c3d3067e3a5c5254015879e00547c1898f021624a2133c68f098504e6222850700be304472c84cd05be27241728f5f0da227d42cb81b30c4204e45288e7b04ce07cc1ae431d80420e4a0fec65b16d64cfc18e41359e9243247e58a292139017e036805e8187437c4cb405fa1ae39940fe805f09c2030c5ed805f03fa138406180dd1a5a04d431e82cf0c322d7a061c05f03fa138406e8d2d069e16ec0618818869f017c0fe84e101ba143c69682df026a18f4167861926120d3c0228df51dee199c3f293a28ccf13841af82cf059212ec6c28b8114a22b344628641154e19a21a7c0dd0a1e387c7a98ed683fb199c73289ef069e07f402f828b1be23b6a4f7c05f1c3604240fe834f026a27bc167899505f927be2e98a4c8ce30f1c1c689f501ba386c7ae848483fb07f402f8d6302121b7496d834e88fb15940ff853f0a7a2c1214ec0d905160a7223bced7051634b20fec05f1ac604d408486dd069e144475c85911cca10b41678d2d05160bf40fe822b17d10d3e224813580be0d3c09a847705ca11f42e692210b0f18843cb447d869e017c09a847705ca435423e838d07260d04953834d25b911f61e382e501ba27bc55f828f274618b4604447780be138406e8d2d1576011423b80dd0a1e04f471783751be24cec0cd8a2688ef0374287813d157618f46e28477274648e499c447781ba34b40228a5716ad04d63338134878f143c288838c826b0d3c02f813515760f1c06e8e1b1fc612121e3c05f15760d3c084838d0dba37ea1a7c34f026a0f1c17293aa878f017c27080dd1c3e34b47a9908d16ad0d3e732805f026a199c55d834f0516342c08486dd1ab62914895434f80be04d4333863d1c3e042436e8e2b170231a41a782930c4e18c45de83bb0c020cf411b858a869f017c3338e1f021218f409a86dd1ab638ac2e78b8118d2036414383bb177a02442f5833d03fa161c119833f1a962ecc52541358a16017e02f81350a0e343a09ace6500be19c409a834f05160a141e3847d08ee28842e6838516aa2cc478992692512019c74880c8944304d41a786711fc211149d18cd104b2174411a8222878f04d41a7804b1cca0a2c338805f21a6)))) (q (q (ReplayFast.packedGroup 6 0x35f493082eb055a2942236c40507e61b6a162c68f12ce1a3c5998a4913ba27f467f846d0b62182447186b50fc61a5416287af0e6a09ec141860d019619a425d8b2d9db6342a519cb2d15a118264fe8cff16661a3c2368507149227742d888e30d6a1f8c34a86090f5a1ebc3bc873504f60a0c30680cb0cd212ec2458db706be2d3c2238a331a8a4c741f98d60969f396456846098b620b1672585570aa20d7c3048c110cd20b14596c4471359292634789fd19fe23ea236c96711f627742d888e30d6a1f8c23687af0e6a09ec30686691492130a236c55708da0da4555446d9ce23934596414186d211b40a049fd964627f434d4b3f9cba4b22599c68f02ee266a596c3691a2d2bce03e8f9e95430da41b28cac93fb291c0bb868f0cc60bac4cd8cd921e915664f1807d1709130634a8d52871708dc528437984760cf2162c68f1a621304665417785d2292404a817704a60b1216dc38b06f22cb2162c9fd089201b45238b130a0e024c16d84bb0c72173466b8a23217e0b14865807d0d1a1a0a0bbc9fd0ab22a8416d8a47162627f459981770d1e2b467f6895482ef30440bb8b4e941f4dcc76790d093fb293416dc095167e094c5a38b3f05b627f4523809316461a3c5b98ad093fb0cdc5af42db967e094c4fe8a0f167e08a452380931646198c4378b530b4a0b6c5ec4a0f84ae2cfa4feca47167e2c8c33182c904ae2bca0bbc06f07160de432e853b0c7221847e7926916d23f1c0bb87da90672b346ca47db84de1f6a0bbc65d046608c40f98235106605dc5078fc10952316a2accb130a1e0d0419e82a705620ab41198b6f0ab2159431790871d81156633d8639071615644fe4a2388aa36947678a2296bf17343c88f1316ab2df40334b4f9cb229c422a84cd1447288c63380e0954317545508568967f2d945894b33863e0cf2579c69510de34645df8af29363064c4d84b1385d22c065238aff8cc63e1a579ce3b1f4a19a2570c5d525992b6e2ea8b6d02ad2b4664f8cb6959b288c7fd40a1865a028255fc311061a0e842504aa78cbe18d425a82af00cd2a866ab8c6a94cb00546494a4d8d1e130e261895485bb0b744a04a49888e2d1a523c2e914531a5434787bf135913de27f84f6944b404c75781b920010b5634782d5118d288603281b6942f1a546274a15935e1a4422389aa94231fbc4df4a0b94ee1a6454a49fd8c6a05ec8e949ef931e0fcc4b242d385a62f824edd2b71e0606d478b49c999da34dc1f98d4c93873d5c72549c1a3ae1f3a4dfd1f918551fb60218f548f4f1fb400a47398e721e9c6e1444f889e28542298a16937318c460d47bf888e00522eece7f0f7e1c52227c44f089a287a01ec03d051a06242ee493d87421dba425c0df098d208e741907a903f4cfc663431787420c5a3e0c81f1b8a191a3bfcaff1aa91d766838b0100011d062aa8e110a6a3562393c3bb067d1c5e57783cb1d1d1a1625f925b187516de4fe85b68ae715cc4ed46718a0e3784767884a8ccf08c484c45c388fe12e220dd3170a5a106c27a45bb93320d9c4ba45a38b46427a148c63d0fd60a422d1c5a31e5a0f2c8ca45a387a20f0c7974575928a3b344a544b9a1e62e8a24dc38d067d0c5e29a85751bd21542188cc37062e0c5449e8c1683ab31c40ea830f06222ee223bc69111c510668cb8f3107a246921ffc24d19250f5633b8cb485ff411449f42bb8d22258a083c74f020d0a761b48974802b01b400a4273848e442c14941fd86460cea0d6c49b0585017e2668c11069630f200ac0151cc900b61d98d3e802b017c16f8015005a06b408c833700ce19dc904867d0c4218ac29692c309720cd409f41198d62068419e81190d9106860a281470cde068435041ad8d6219dc310862b009a2bcc03386db046608ec19b86c70d92170434e8145054504d61678618823308ec34e402d802a0b9402f863d005a38c408c8419026a30ec68d8e35178a049a08cc02d002a38c4544805f002a00b4718833d01a606b4296842d08361c5c08c41ad8a2214c421685271a36046671a8321024d025655d8448805b18f400a802d0892142c5de402d802a0b7c02f863d005a07f4285833d26122cc40ab82370abe15645288095023204f204ac63d00be35cc631833d046e484428582e501b20a1c63a83ff17060d2c61d85f704e6025404881ad027e0bfc003427396462b5c5688aa11aa107f6016801505be017c0fe850b027a055c23b8119800a0a4c31381191c0907f600a802d01a60a7204aca490d2a292a016c01500be00b43428670805b025431e9317005a03cc2ec41ad81a603647a7402d8c7a0b9400a809500be07f498b833d065209e499c8601046608dc23b802d0b2e06b45d68bd10b0a0a4a016ca510aa600b20fec4551b65025602f80150c7a142c19e85310a4e1124984933905760c84093801916ae346a00ac2e5012a0cdc00a867700ce1014033867724122e0420b81398dae048e36a83c30c31013690483a90609005631e85bb002a109c95640158b7638dc2dd84e7002a16ec04a82e500be18f420c8135088a0b3c1158229045e13342968c3b178a048c5c0804d0516368c56d81390d2a217209cc99706ce25ca026c2df05ca2e0416784bb059201341cc81390d2a07f4065875d114504e604a833705ca0b7c6d48e79199a26bc09c868b041907f634a82730cd2) (ReplayFast.packedGroup 6 0x1c9c335837b06c208c411b81b31e86083a1b0c06d002a096c5288bda833f08c4115821e8143001c31e80a106c2012c142819f071a301c53685d7084a2b320cfc361000e067c29e4361800e07c4050806f002a0d8429e838d0b7e06cc3728a5109ce096a18ec01906391b9645b88b9117e22f426088c28a7b00546c682ec86c3005417684b909020d8408a89f086c312e4240825b00de27c421389f503660d82189ca1b04190286003801505da18f429e866b0dca02840cf828506f607c431e8247262e14bc0e7937b02fa0c4c3f28219101d0c4e123937b002a0c4a407c53f118e22dc56c88bc8627096c5ed8449085a14fa050c53d0b0202820e7c1cf0b720c4c2d98d488143001c29e86e503e2028400280150faf0eec2adc327041f002c2d140a1802a0bb4335863d050e2bf488590f30b8e0dec0d9855b0a5a14bc98b87d703ea139c1d28545080618d42338b61041e294410f81cf0aa608cc7a590c122d2168c66d80a0841f083c11683028faf005412d8a51039e31b45428ad5156d073e18981cf159d1b9600a82ed09b614f629e86e5048e1c9c30e4487a70e121a372c01508fa0bb236cc6e5052514f6145853d221643cc1dc833f0b8e06cc885855b802a17dc50d820d141514f600a82ed032b3784097c6251bb9001e3eb85cd1eda005417687d7000e18f429e866b08c6136c0978195050a093460c412f901e17345178a1900de00542df8563000a111431781f31fc23a84296852f242213d407f811f136a0c9c097913a819330bc064453d802a0bb43eb85cd000e371c145853c8a7f265449e888c8a7b17344f88dc7032248743138a2f002a18f47f08ea1084a2b4c908853d17360c9c07f83d5024a002c712913a8a7b3c3c3e7447d94260a4a231c63d15161d32090c1210f9d0d86528905a831b26ec54e8d6f147d02162e98dc6800f001c042818d08fa4b6c1b0418d800e0054176863d0a7a19ac5f081ff050a0634125c5cd262d063631e837b03fe06340ca8085002a187404693170ab60cbc231853f23ae0c9c1a7824b0b45187600a861c8a7f18f41978463138114f600a82ed0a7a36fc962453d8a7a091c3938015000e021412d853d032a4dec1238893116602344ca453d83fe001e145847d0516442c143801505da18f4546866b0ad215947648cb706f61a042ea862f0a6614f429f8f7b0bee096c62a8a510a5a100c27a8a95161207cc19386d90b462ba4250859f000d1b6650d86d8951b0a2c00a8d2505d92a2e2e991dc810b36c40c8863101092a1e4ed90e4936b22cc45c88bf153e222249ec89f127a226236cca6b150e2a2c54989b50db22a325f0d10b048e01bc0ff4bdb91621a644614bd99e462ffa5e8cfb91d360f147db4bc792aa268c1d08984978b3f644704bb3a23610ec8904b4f89fe13d22f1cbbf1e82178c2a742dd8b3a1862111c233045a088a0fecb4f03fa0b725a7cbc503fa0bfa57cc63d07a92b4e2e68790958f19645694ac5958e2b1438e4add912a25644ab8a0d11d521864308025162a4a24558446d88da307a563c5d50a7e062c2b34ac58c5e064c8e94ac38cee140c7454abd8cbe2eca558c271169d2a565588add159e2a5457c8f8115792ade5638691159520fe32c883e93ab23844b280e5183e024c4ea88a4955f19748bd8cd72112012c6884a8fa67636ea1c4cacb158a2a3c5618aaf21ce2ada1bbc377071221820fec2c903f9212e06b884a96b70e348804af58d26239a4d9c9b311e92b5655889b315a92b666af869115612b4e1328af524552a1634886991509270e2ef89c2956b2ad45698b8915b10cce45983331181034e1328bd524560364069824516b52f1632c8bf095eb2f1411b8af516b52f1672982c08c8b22dc444864511552dbe45a8369116d23265b788a9030623225dccc510d2231325d9c27118c92cce2678b33173b036c1c08ec09733136c9144317830a0c5a5c4c59913652e1632785991fe637a46c943178b320c5a5bec4bd1ae926ce22684bd136510ce37f92ff08652dd6550927096e705e47354b6f830a429a5b6c3a1220516960f085a51f752d7e1648e6505b92d4e7a08691177d2d3e2308c3e8c3f18b430f93089667405c682473d8e7a312404e4af788820052579c42708521cec9844acd8c4237ba560c02321452a8e3f28c0094bb06640a04a5b874a2f8a524c5151f5d0b7634782dc88e70da423942078302081a16ac2d505d128a612f8fea942f176c66849fd830a01f47cc42d585aa050467f8b9893bb25744b68363129515d684a85749067061457942d585aa05023edc4851d9e383c2414289851206623dbc59b0f6d0c0628083008f830b3468e474b8042420a331c5430fb5183622c874a89bb1374916415d8cee48240ae46098cee14a21d5c15507550a261448c388b97096457b45a5830a172a260c5ab0f1d11b63478f40858b097c1308a5c82832c8c34782c5028213042d28ad915461744552879107ea49842368ac089830b1430682790f82130434786630c12060c33188328283130434789dd15462aac56c90470d2a1eb456e8785088e31140a049dd8c1a09e416286630c122d1a419ca1704c239cc6d444c18d1e183413c82c502ee198c565860909811f063318253067a2e241a046b58a0e115c76a8acd0f8220ca306ca290d1e296c162866310de182612c8aa5257e)) (q (ReplayFast.packedGroup 6 0x5436381870d624c1c0b485c1248206840fa873e829f1bec36286770c521884904859307121862041c01d00d619dc0108023046208ac11b86c70d9219b40338239261a0fb45c19239080a1bec38786d50cde102c02a843d1ff2053c041868c8347007403581a312a218a43108619054629a437d858b26cd0a8e11586c9047217f437d41a3803a01ac31081a30d96488478541a38b42007403586790b561b141518a6b03461612151c01d00d616842d586c50cee18a43108679062a1fcc11492dd0e2619b436392090e1e0c34179858f0ae2096415181e1161d0c562d0801d00d619ec30386c90382298454c8315047619b22d5c67b145d068e3148621034607045b5858f22221b222d0c01d00d618622c2cbb714d60694612402d805a13ca2adc55b002a23a42b7d07903fa24022adc61703fa17bc53b45598a6e0334140872b0d4a113470589468a7f14ec32a8b0b04720ed47cb453d85c2001227cc5a104860694384867e87ef0c541fb44c384c2130c3e58e32898707845e5934e8483090426144e98cba492a261c17f163912e647286a9115512865688c110985126e5bd9343185111f6173865905dd119e875805c88cb07140ec8f0088c73c8488b81c722f1116e2ac8ae6837f116c0df8f3f03823c0a0dfc1d7037e44d222dd16b1e2e071c88744319e761244761441ba262124482f43c785da0054175430f950629cc1878ade8763015403b843525a50b4e0fe82d310890e262fe856f03822b3a0a1c143027e02e46a3437b8c5a0a4a1adcb25139e2e2a1acc37b07860f447714333830a2ea2197c639151508060c2826103c2384463987a50f5e4c4438f820105e90a1e26c809c850b166c29a857884e70ec432d872084a33b5c10e91f0841f12b46fc41ffa5424a3424a843b0dee4c520dac1ff041e09440da89db09263af2128cef309263aea107d2b7039206fc82a41ff950e124c82b8d8f1d7d03164c286911301001e6428464800b005417680070caa001433c8629064e019c37f8ae51f09001600a82ed000e083c002853b04a207fc23e4005802a0bb40038273000a0944062862f0caa142c31e9339211a27ca139c005002a0bb4003820f0f2e09cc544844884e70a4c69f863d26720ed400e8b571a59028605090fb22ca072479940a184e63c540e890e2800b0054176820f000e0014128853b1b1a0282128c2850caa18f419785eb23a902860028285002a0bb400386550c7a38340028285002a0bb400386550c7a17ac003801505da19540508005050a094414390910b1a4e4c5a44287850e1872128d1d504a242442fa42518c7a093431a817d002a0a1c12884ff06b6326415c811e850f091c00a855a84a312ec4968693197a332c656843114f632ca002c20f04a202840038005018b00543ee4005800a09ac3198d3f0dfe191c06282870c7a0934002801501260c9c0058e25210107fe32a81ff211208e46b38f96850f14bc6ad42518526083e00a82ed000e0a1c107863d0caa09442c285eb04723e12139c1cb03ae3bba128c5850c7a18d47838b0a841f0a2c143801505da001c32a80a104a2083c74180df103d083e2e184bb2216032c32a80150c7a43cc1e3827306b20ed4297931723aa0e24273841b1972083c52888b7118622f42d58332871343cc1da83a50bb2199c10f437ba17a0f2c7704359802a18f40c6931684e743cc2e1910b002a18f412693170d0217441da852d0c020d648ea84f50b1a32e4107c237041d0946145846319bd063608a825a81430054176870d000f0054003862d04e619e4193806707da19b455f870e800f02840c6801505da001c145863d267216fa003c01505da094426d863d031a0a1400a82ed04a219ac1bd828b048e4dec0508007049a0f1c97e852f177a14fc45b88b9117e22f45c488c084a3063400a82ed0142001c31e838908b6094429e93a288b709341c64389831a091c00a872720fd063600a82ed031a0e2426d8e1a8713063400a82ed0712442c03784db0db10d661ac84028713063400a82ed1b1a02842228007078e063400a82ed09b60eec19f89f5036637141af85071ab618f4065828701be2ef45c18a5107121f3c08288a9116a35bc44443898366294422d85b703e60c9c45488af115a22d445d8e3d11810c4646b88d107e623720c6c0070142063400a82ed254e0e3403683c70f2e1c9c1dd84bb071a005431e852d0c0a18041888ed309d20e248488edc86230c9c2d184a103aa0c4457583a106ce16648d5418d80da063400283c7002a0bb4050800708ce005431e8a75049a06cc1c6852f13e20eec3028a51064e168c43e893c88cf0f1c0508007088a0eec24d418d802a0bb405083c7000e12e437285c7036643cc8858287019618f412687d70cd614b429793170c0a4b1c52885450aa618d423384f9020a0634407893d95962ad4555480f8d2629e453e8a7f170a2a023ebc3c7000e12e487983b922160cfa372d0f30772442c6ad852f067d14f62838d5a886332f45508ca0878f005483f4361845a084a050c0a1000e0d8400a82ed0a7a0f1c31e8683078e36341c68431028514f61e3863d050e03742be838d084e2b321b0c0a1002a0bb41b0828b0f2e14f42dfc7971a5a10b476b453d8a1608740a14361802a01b40f88361000a1f5a1b0c01505da1e5c08a81f100da0054176863d050e) (q (ReplayFast.packedGroup 6 0x2f488d8081223200d401d80210172422c07692af1dfe00bc03086ad0d664a8437a89d308a211041d290a913da3e8a076c081223200a488f80e3879a448a01dc081223200a488f803b077e0f3c8858efe807700ec84586e52152020488c8029006a03a435986f513da3e8c0209249074a038c070860d03d200f2075c0351c322ddc7d19249025a0e9201dc0eb22420554014911f092202f488d8081223242a401d8eff005e03a439f86b30dea436c19482e8807700ec97440eb810200a401a84ef01d6378407280e3008e1c0a074c02f225d02f604091190052447c01a83c101d211a42838483017a03b482e84931c7e1e3494692a103fe33bc4e991210c0e4472076c0e90a0e02040148483017a304407e40e9806a386407480f11f464924076905d016e04b62738f0881db03a4014911f010244641e0849301da11044a340ed805203b4074803501e23e8c92485d70732385c70c91f1096103c60748029223e020488c83c1073200d422080f120ba124c4a384b10a4e0e9c854812d211503c6074844101021114014911f22320f0401a935101e23bfc88e80a3086a32242b5870881d300a488f808122320f0401a83a51f4603a488e840d042241749a88eff166e2ddc356875317621a34854421181d2447401a83a51f46020488c8029223e0f0424983ef0dc903a601a83a51f460e64014911f01e2417424980e9176642a40968fb1211504b64f589ec81e300a488f808122320f0401a93511dfe2ddc356928d16b2448467083a281d300a488f808122320f042498b350ec61d84057c4c91646448a040c0af09fe020488d80f123ce4472040c0af0a1212043408049006a0d2c04083951dda03a458840f18dca00d4057842f1f4600a488f86a9091e14ac89040af8052447c01a80af22363f847d18ea1223a48f477f86f70d5103a68f180e8815f020401480351c3a0f647368f5b08f602bc2228f710f9502be1ec80491c3209b44354081806a020404ccfe11f4502061a583d9016e417405c908b029a02bc22880f11c9e1bcc1a24029806a385c70c8081025a08440149119009211fc1a58f5b102e31d405d85090ba610cc1db853b176900a6296912104224abc77f8099224a10fc30b852d224242a40a592af1dfe04b47d18029014601c4027924d00b9026677f822f013108461ef8080825b00d470b8e1924920e942eb9316810302041089119006a3f847d1847f009214b489090a90a5e1d3462380e3082e422c763911d025a139444d4211a15214b4890814b255e3bfc0548bb30102446c02a83c5005e017499087ff25a5020688d92af1dfe0f8c2968447215244645d99123015232242b585f71dd500d60409119006a3e8c85481372116051409492af1dfe02a421e4081806a3e8c85481372116051402081290852025404080aba47a3bfa040d11b1c2e3864054815b0de61bd49908081219a0e7405583c9221a447c6099316810320642148e171c322f4c1088251221a44245d98bcc806b42a424e8eff006a4464024850b1c2e3864040911f08fe0f8c98b8427071a09b659884488103028c0948081012a446c1e48b770d5e1acc35d86f502b6052488b8233045a4424136910c812b0f6404a886a810300a40518e171c32102c213808123e21afc89086f519c5127601a83fba47a446201ac035014a42a201ac035223e127482e8a9b02523bfc85483fb0be5127601a911f025202dc9b89121255e3bfc854814b087b056c1fdc7cf0de500d601a86e50747422c1e78b770d661bd41a2c9ed215100d609490a9068a446c1e080350816103488e92af1dfe127484d9120806b00d43eb86e4868b42a41a2905d006a04a41d1840b01021afc37a815b029644842568e52874742a401a8129100e020435c86bf0ea61bd40ad809f029605248909117248a08cc11d911d1cea0fea1a2c3450926446c01a8129087a102c1d1443d806a04a440383a381020e8c35f4345806a04a421e87630d7e0d14040911b0816201e2069127223910f609483a38dea17cc8544345868a0f0401a83a3013e10f489290a9109e08bc88681f9046a44223ebcb7701462f0a030ceff00c22ddc0de81b7250e3e8a37bc48d0ded1f3e990937f22451f2e16791228f27097c6dc8de68e7f1e4c8974727a3ee4172384ca1b0bee449237bc4931ca64172372d2af1dfd1b665c689788d530f241f7c3ef16ed026689181bd01311a3609684e3074e422a333c13124e63252323c06f223118761e591228c2f0f44891460f87a6448a303d31f2115176629691208b8f09840c28e4b03c2201c73987a5047e0b249888f7d067116fe1728acd244116de32a865b09c116ae1be832e8b43403475b81b920350df63148cc50baa15841be842900d2105c83641a183421ac22c9c63901161cec7c4458f97da1a0a2c2c55507131e1430743158b3a464a186c50b154a4234410419783fa241c45c819705a2005449942f381524a0a151d381211a0a8c547819c85472a8c0cc41b59da225120d1c1b51a95001e0038d42832f22e416688ee829f00e460991f082471a4447b4083a11a065a029c01d00d6068c029808300ce4b7411d867b0c0d020e00e802100460fb40914053810629a40d1801d00d60084011805325ba1c4c091cb8302461c3a029c01d00d6020c36286fb00a619e4364814f00ce1b6c19382330872) (ReplayFast.packedGroup 6 0x3bfa04ac0450792446c7f08429012900e60099117029200bc88e80770052404401c80a39dfe013c01580a9013749348974039801244648908e171c3220641f28011822a47c2004c013222e05242ec911f005e447403b802920220d7c235807f1dfe0044028800900aa417488d80351f46020401c840b18f6342c1f08858807300bc88e83470052404401b836b0eaa1d6c3a9829f07f20344271812902563ea48454035881a2802008c02f223a01dc2ec911f0026445c0a4807f1dfe00a4808801101023e8c052840d1fd24d8a008c02f223a01dc2ec911f0026445c0a4807f1dfe00a4808846b06be448400880a5015a3e8c88680391826448c01a8755251a247c88d83e1048e14ac86685690916329a01ac02f223a0d1c014901108d600dc1b7836b0a9a102c3f690cc802300bc88e8077029201fc77f834700524044235803725a64d8c6b586d30eb24bb4377836b081610347d1803918f63b6409481f5006a2794886801103a60794884407f809e0f3c054924d01d1004e2ec911f005e44741199109002644641a3807f1dfe013c1e780a901d21ab499087530476449470187d9028a051c271908b20ba494c05f832501f501fe03f823b224901fe00982330bb208b48869109005e44742e085db0052404488f911908d6448c1e685fd00fe446c1f089511ed6122c654407f923e15b437640138156176488f860f015200a4808802b046644bc35786bb01363e8c098807f03f6004c891409b8d5e49bc35686a3264202a401490110056013c1199109061600bc88e88191fc208ec11681f50252449473a910d03ca380c0f38dfd002205140674081877e49b202dc0a501523e8c01dd26d1dfd00be017803b07be016c7c69120807702047d190a900524044098803b223200dc01780b7081602bc77f8e770fad016e854814b01023e8c0149011014a00bc02d848d0946199c82e40818102108c2108e171c321a0a040d0a9005e3a6405b405b805e0fb437f80ef00b500ee075802f805e00ec20e8fa2807f061451e402f8052404458c9119005e422c01d8fa3223e00fc00e803908023bfc27183cf056a42a201fcb19223200ec7d1808f025242a40149011223e00bc84580b313ca1b4c040402f80763e8c1f6841d007e448404d812918f63bfc01780a92151026e01d8fa3007e448420e911f2152100c014901106860d341a99119223611ac1e0848f013500fe27892648077447c014901100f200c485480a5026200fc890803b211613c48f3911908d642c459d905c807742a401490110262447c059814501021b4c4f2803b22321bc48f392991ad902063798080807f0fb40518029202200c488f80a5029604c455c815b081600fc3799119259e0442051ceff014600ba077c3df0dfe42a405480a51dfe3e8c01c810c80b70f7c1f0802fa23a447c01490111dfe00bc22084171cae44641e7846b128900be289911f0052404477f802b005e016c35686b3251a4a843b08b7920ba3a8488c83cf08d62d6426284cb2236123490591230b6237e468484f6805f3bfc014812d23ce36dc08780ef037a06dc1ec87ed223600bc7d1412da23e00a4808802b22320f3c02e86ad251a04465ac91272235043e1a68447258e419c1c6855d036d004e00980aa818f1094283838c802700a480880310fae2ddc3e9840b0d5a1abc946926f021e44340258029202208bc892811110d6446c063834300264c047d04111a24a1574750911d0222446c1ec834b175a47b2088c349018d043e0fa804b005207e4884936502da2e4c0f940f1828e00c44288b3b08164c0a076c02920221234251902f20b903ae2538417016e42a2057c029202210740578fa30d7a1afc35d8071014a393c37a89ed211603ac2ff8a4320ba123464a40eb8a5a446c02a91211766052c9b140b7a236385c70c80b71dfe0fa42968449224200bc7d180bd8072024499c8c7a816f00a480880a9016e1acc37a80bd025204c47d1883d011d02f62968d5d224102de0548029202200ac88d861d00b900ee0149011025602cc88f803b13ca3bfc01f9118815f00a4808840b083a1ba47d1408180524044371810f01024434114822d0e0102060a280ad02b50186117823b221a00d488b403f869a00fc1f2930a807700a4808803b0152338c2079121223233a48f3911b09c60f2415a403b828a00a480880b320ba00ec77f80a90fe2103c37191190222138c8f3403b8052417480880b3247a44644f286cf25423a8c4e9911b091a290a01ac0ad0ebd00be8548071087601540149011029602940989282805302f488d8081223200a401a8e171c3202bc01d85071822120c31286331a7217ac77f83bf005e018201dc03b20ba02dc04091190052447c01a93511dfe0f3c07540af817a446c01d905d01024464014911f006a1acc3b080ed01e20ed42468c1126a23bfc1e780ae81e300d40148081017a446c1aa8de1003a00ec39340ed8d5e1d5c05e911b010244640148035077e0f8422084471dfe0e9489191f3005e3e8c076834306a60ebc88e840d240a0db2076c0bd2236448c01491f308820f8401d905d016e020488c8e171c3203b431986270c6227fc86681b70aca0b542a68ac881db02f488d803508820e947d186b30dea00ec82e90a913da422c62180ed095a083c1de865d1f6903b601d905d016e3c3c01485308077))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4422288a28137020404c82c916be229433a88932442195444f8e0b11320e8431f86230c4a1b7c44b91f30976229c44a8ce706c61e0c34887890f56228c289851518ba226c04d889c81330b2404c809f1c1619d48f986df2442195425d86250c4618fc051894312be259c4ac8957015602bc1af92c5057502be4a183a112ae1a443c489630a2614542e6895b1b922d3a055c95d0b321e3a051c09f0592488431085091d16027c16492210c4647cc25d86df1c16028c055825f015e111446f8973130228340be8185214a265a057c09f0146020405582c90dbe039491091f30976195433a8e0b215e02bc34889a2815f2d2c2fc855b0742167c12f80cd0982283481d817d14321a44764899a815723ec22281228147027c1648675002a11143ee409f81322d7c169896515ee0b6204cc09901462d7c16482d3257e26ac348809e8147026405182c924424afc31091f30a5e356c02d40a3859219d420584488133102c5af82c901322384705867523e61b7c910865511c6235446784bb11a61894311863f11b6339c1d083630f061e2434887ab0a26145446f8c5d11ae236404dc4ff0b9a372427a409980fa102c5af82c9013e1a4434980a3013223144588e0b0cea47cc36f88b9002a12ec45b8afb1155026604f86930d22102c5af8081059a02ac16988f91356005404d863304d20e0c04c8e45133225d41b48093015e3f0c1448f9e815f07140ec8f9524d63a5204dc08105920a341478cf724d62c0c04d8cdd0532373a055c40b010207f41648e0b0cea1b7c9108655032e02bc00a89390bde02ac49840af881623cc47688e901570e841b185a701263f1450c8fc281472d7c04082c902fa02ac166818101464884311904d11e22e7c47b40ab82fa231446188b10dbe488404986e70c4622ac07288c9173e401400040a396be0b2416988f9002a0a344cc863104d209ac2da409f96be231c16882cd135e0b2433a88fb002a250204dc1fd250102661648b02810307f416490ef05a619d4040812921de0b4c70582c90cea488432a91f30a5a0eec0fe81010132091c04d8621174a091c0fe810105a618dc0cb809f1272243416888be813f059c28581290b3e169c2cc809f118e0e8405590c31e7a41cc0a380a9014606ac2f69133047246fa055c5a70a3a146c0518ee3250602b478b822f04563182051c6c105e60d6418c8f90813f20443fc88090b9a3db204dc16703fa027c05182d1032e231c45f87f70135028e0b387fb122a241c04d890c813f059c4a089330ffa24e404dc3a113ce46f48628cdb0a360bca02dc1fd00b5026687782d303fa0b249108627051a016a01cc13f081200e204ad26d028502062f788b280ff402c80c81b91d690186317855d09110176114836080b72e9425c40559ee609f2028cf93259a1f7c02589fa806b3e4c1ed87de805314e42f3802880632364478817f117900be28482d48057292c56b8a73178a2e4452c402983c2098c1fb4013802600a47a681c9220d00a60eb81cb1df5004e8b78f1f03a243b2006c00919ea3c9a004d0a90012052c017911d005240440069119006e004c01583bf07d20f7c77f911b0152017499083b08057003488c8009029600bc88e8029202200ac01a8fa28057004c0068031223600ac9aa8e768063004c017911d001210dc0a580771c2e386402a84a301da41748fe805100620a6a015c0292022003488c80370012052c017911d00b60ec4967932100ba33bc0158efe80ab0ed400e803b80724bec01c9309011d00e62168115012100d62068850806302a401d4013805e44740069119001210dc0a580770052404488f807f1dfe00c48458035002602fc00485131e1e14c201ac02f223a01dc0069119001210dc0a5807f1dfe00a4808846b068e0efc1f08521223500c6059812b09ca279497c8b50805700242478581223d0036004803120ba00ac0149011016200341df802f223a10dc0a58077185a02a40378efe8057123424a802a8063003491e8eff22460f4c1e5911f2236128c70e402b9c3a446a006c00d015600240a58029202200ac8979323106d00360149011025204c404c4009805e44740149011224217640048435223600340188eff005644bc35692a1006a44641ec8c31069641742288c94806b1764017911d001210e4892800d223e00a480880311dfe00ac89786b30dea1abc3ab86ad0d46027c235834706d6102c20683f11f4608d4117910900c244340948dfd25fa4332018d1210bb200bc88e8009086a446c006911f005240441f0923d223211ac00984ad14120ed4339802124ea448c65585b10205004e0149011223e11ac017911d20ba02c493680351f45003688f860f1dfe48f407191188013176488f80090c1e3bfc1fd85d9223e038c004c013222e0524017911d00ee00a480880a3001a00242ec912100aa446c028905d095a447c014901119d20f841da911924ea11ac42c400da242385c70c80a5015a3e8c0a7910c801300248928013222e0524017911d00ee1e8c377822f001a4432004c013222e0524017911d00ee00a48088009223200e47d18031014a0204055804f01350206014901100723e8c09880a50012446400991170292176488f9121005e447403b83bf01023bfc02783c925a6446c3f88c3120b902061df80090c8d00e600491190bb2447c01c80950102) (ReplayFast.packedGroup 6 0x2e642bc88e5034a22aa07bc86511f21c3407b84db11d903de478886511f21c3432a84d5072e23bc47488ab0b6626ca078c8f110ca23e424f88e918ba1e943d8859909aa22ac34988e72452239458f88f481db2bd447d402d8c7217341ea802c81d30b4c00a82d8805b03b401687a10b9a28bc223802d01e2043c705844524d2044407b8121021203a44a383cb0db225f42b88f048223484470580fc81ef0424074844501e249a41af802d021e111c090811107960e844ce898912be03dc1f984951d890446223802d01e20484222810901d20d7c091894d129225144a789430a7215b47d785c5091e219a084c0e9073217340968111088a03c4934835f005a382c040810f088e03b431c8619024204c46c68109024a05140a1814f0246051c8e2414f874226744c4895f01ee0fcc0a3c49520ed050e0a18946828b484470580ff1bbe196483741438db225f440191c5218e3d1483b839f029602a40588c2c824b484430c9269207e40a43358c19024a0aac07f410981e21114223802d021e186409081311b1a4844074839924d2382c076853123e64874285853d0cb203fc084903f024b147c36c4109836a153c1d08fcc81d311140789269005a382c087844701da042430c8121077604c48da8d8d2422048c36c8125243a46ec32c80ff01d1049622280f124d204240168e0b0b9a111c0968111021e186409083bb236a4314098903b1e7e1b640918d8d071e02a407691bd029610dc03b8081230e14f45cf817d06be18e425d866b183209740928d991672153c5cb8add0a720fcc5be896a824b0a5c15590750162328a090c4450b9a0482084c5cd005a1114223810902431c3426d8050821300b40788e0b021e111c076844507761b5c0988d8d028648440a2853d028e14c490e850b085e189c0da81090e2e04840924109972e153c29c8108828f00b470584470b9a0eec08786d70262050c07884451b1a051429e8da7025a2e7c0be835f0c7212ec335863504ba187c0da854f0b4e19120a2c10f0dae17340168639262e47ca098c02d01e2382c22380ed088a051429e813123e5051638885310a16141c0724143821e00b470585cd088e0eec36b812d088a03c4934808101da18e46c690351d6240e48128da72422050c07f8fd50db2124498b903682873fdc05485cd0c7219645178635202a0aac15381c71faa4de48154109836a153c5cb8f410b4e179c084412d805a18e4314862304964872091c949129e0fcc4a14109937627144de8a49136d03ee498869312ed03c62e68639005a1584311921d01d718a498b4047918e22d445d8a49118100b655d802d088a00cc2e68445147600b4091810f01da011c0758bdf01ca307c75940eb8b9a111451d802d0246111c0758c1f021203c2075c10f0b9a111451d86db01f5011e22280ed088e048c01680eb008d03c607284e1207903ae4a989a712ca263c45288f9135e0f441e583d31d021dd43c0878b0ece125c4ba806197be260a023c0470b9a111451d80eb00c200b40788d7d0466172a078c09301a23f22023c04702460bba075c445005a00ca030c10f0c32173431c9308808f17342228a3b005a02048c6803393de269a016c44502ee18e40878b230c3200b499c85cd05d235f412c92fd252100b6222817702462aec019802d008e2f74223844502ee05f4091808101da03ac5ef866100c103ae5268b230cd21cbc3f1872d13c22192030c44502ee043c591861901da173428380610a62158477e9058808f00b42228177088e2aec67b85cd164605f4091808101da18e429d917b02220d7c023850718b22f7c29891fb0c8212ec38886690fc61f9c396876b01d60f5c0968b8f078e03fc09290bb1f7a281c7c580f120d104b634780010506116a075c68f0935011e2e6853b022245ec2228177088e048c5d0402d888e2aec0878b230c3211140bb81230b9a18e4023853b22f62abc08889cb01c200b2023c4471576048c17485cd088a05dc4398df3021e020407680eb0066011c2e68da702ee2aec67b8b230c3205f431c8b8f24823bf409283b7025a197c31a855d02860d3c0da85a882872c8c35b86430cd21f8c396868f1e820a0c4f1412d89c2410c53381b4808f043c591812c8067011c019402d9cb200b2075c4bb0a62141c0758da7021247b474341238246111c00a82e88263173431c9316825b18645694123888e005417f4111970e158a087c447048e48f465b410d83763a52081cf9f1f4e06e474f40fb8c72378a076c5cd0c7203b431491f081db111407684471576024c20285cd0c72158c12380fa805b012c29d8639071e318c01640ed84aa2aec22285cd0c7214ac07640fba0da47c2077c9250be5038e0719241076d03b62c78233266d03ae34784a081d3279c70483c9092246f2071c3b723da0d5c2b340d192ca376445240cf883606e421840bf93422acc1d08a96816f18e439240b394de293c51b818514c500c64648030815f0c8418140ab8d26266a051c2ef057d027e325844d1ccd026e00a850709b248ec715409983fa0b4c489801515fd02060fe82c916be02044898e0b0cea47cc36f92210caa245448389010976241431286230c7e24341d080990f121a4428985151222242404d890b0b321da204dc4ff09ea173496284171b9102661af836706c6242c82489028103020404c809b114e)) (q (ReplayFast.packedGroup 6 0x49602d80810c6e09e403186550e1a377425d88d306ce011c46485b320c216548428b391195048e13c85090a16141c27f909511a2222c84288d311ae314c3c187ab18ba236c3868e0b0976238c18888d50a2a069a02dc27902460b2495f805a824718dc2a382790246141c26d8445024a4ce4355862b09060aa403780471582060c36141258a0e151c22284db04f20492091c63702464ce428584450a8e018c84a838d216e1b52091c0470a8e018c0978123071a42542e882790b6601b436a918108fa27c4297921c8247011c2d986370a121f240c1812304c239cc4b8818306ce1652091c91b111e0d9c091412f84f203942e8863700c601b402381830b6604bc80385090f921b2c34f82e3172e3eac739826111f904be03180470b66060c31b85d107aa425409781231142225444d8e4b0f5a1de4740412f92ae051495d890482470334075c1830506078c1c4873280c7253c0f88b810c6e048c03185d112aa179c4a6870d01d6048c2ed80630ba22e044aa85e7129a33443868e6f0caa18dc7c2858b262e19dc3538cae80c706b44678123008e2e042a3818112aa179c4a686551cde0b2483f8015257603b4480825f18e6302c3a18063123219e4097412392aa41f409885d1005a25544a58047170218dc00a80ed0306048c48c867925762ce43c889011126251412f864d0ab1048e5c08637026217441ea802d1296011c00a80ed030615bc13087a9088a048a098c02d129614dc4aa80471702233c0a7907f002a03b42b78bcf123219e495d890104be05b4639894d0caa04be31b824d1bba15d2092c12f0fb501f626e8120808f326c03e84bb243a04c4023820f117a04945b788b7005203b431f86550cae196445f88b9115a14d42268a28826301f425d820f117a231c348921d1186195445f8599088e22ca092d05b193601f425d8047116a00a4076820f117a1c3445f8131093e48b40a388b923e6189431088ad024a0b249d78b9d04be20ac06a928500620d7c63988c08263083c45e807d09761c3445f8047116a22cc2cc8c5d0f4a1ec409888b91182267c4634131841e01f425d80470cae38a428386d080fb326c0ff8155041e22f402388b500fa22dc2268ddb118101f664d807d01963632092c029041e22f4098812482ab231c64d807d019600a40aa8d8d1dbd05560aa88b90c96416c64d863700fa032c02388b5005203b410788bd0102363476988b7115e455c22682610efa1e1c35287350a964d0a0aace0b193501f664d8081008e083c45e807d16de22dc23a87870e6a00a40768e5b115a4aec831407d80fa363464d407d80fa00a487781f880fb1a6c4628047116a00a40aa80e500fa136c82d8029041e22f4098870d117d01f601480e5041e1f4444488b501da22f445480311ef601f47ce84d908fe22cc1b289fc82ab1a6c4628637005203b410788bd042222a4463869111863b4c0aa88ae8423418c34d88c5008e00a4076820f117a084445b8b6f0b7a097c12542118a1e036c1088c0920b5084603284db0db9011e83188c70d36231402386911186090410888a884974aec45642418c6e173c28491fb115e2224561830925de22ec1cb9289021601b433742118d36231431b86911186173c28491fb115e00a4076820f117a02040aac1551181011e10788bd008e09d445780291152230429b851101da171c04084c30bf611144614047841e00a4045830d20b500a682d8c9b0422083c45e850b118214dc12086210c4e195432b8acd254e22fc45c88c70052179c457939f008d09061cb92210473382c29e41c5838a39ba108cc9b20b60844107906305ca488495f85488423084400a90628423084434d88c505ca418a108cc9b09b247ca107c8c7005a33020ffce0b117104c60988e43117104c62e881ff118d049609288c7026207fe205864f01da151c31b86931162136c2838b99088e47ec16288b30fb6112c63f41318a8e00c4454840b01da22dc5b78edf25ee0cca092c40b118e03b4444864f0a6a151c2e888c1115200c42f38839062e011c45b88b3024a137c0988cb0805323042e888a9005203b4463808102a900a62e888a9118212340ff88ad0052231a0ffc2e1158d043e1ac810e83f70b2c3c941f983fa1ef20f9c2cd09f107a616b8240831b18140c6419fa6f6067a0e7c3bf039d079e1bf8ac483cb150c7b0411982320d020f0c6331381076613283ac83a71e9c7c341c9877e0d720e2c2e12292070e7058004837319dc0298c0c836f14fc6e992410baa316402841b588c6119479981c3225106b6016894a81a718f432c826505c237dc1c386fd01a61ecc06c82450d9606b44f941ab88aa39642668a711642481c25941978b66357a0b6c59b0e0e37a458f415b88aa2cca0aac261030a4d0c398872b0f764c447238687175500368c9800d13ed053e4a58181119d051e32c922c828b0d942d9818325e61f020a1d30918260cf2098c4570a0213ec20f8300825b140422b84830cee093c61141259ba2136c4eb4121805a1122088cf2508e1043e86290c1078a3b92084c283050207f407bc25f122503c644f8d97111903b67f7844501da23b447d88eb005a23c407b88f301e223bc084844711d1042665f8fbf18b903b622288eb088e23a447d840b005a141c47880f710ca23cc47c86490a6a31742cc871b0f4a23bc07687b10742) (q (ReplayFast.packedGroup 6 0x8ec092934316860984395815126220bd40ef8ef524820ef442181bf0bc203140b3843b0f3901168a48085001e12348f982e50376019402281ff0a62003c24681bb23e60b9402281990c1227c410c8529229248a49bd8637010a094403280471e5632c2022c0650376057c052800f091a14c43048447245247cc0809149010a011c31b921d229a1894022848507023bdc0d18003066e050c1d240039b16000c08180af1d26071c7ca40af83a20432022d229001e12340808085072a425c02280c280cb06ec052922923e6003c24681012292011c17282c900ae4984957926b00ca3634696801b003248740d9862703b6048c0578131030603b2057c11f03da02ba0edc031024506ee0dd923d24d634920ddc00f091a14c4304815f229218dc8a681bb0abe1a0a0ddc085001e1234298860902ae057c8a4914d1c42487431184dd014a111c91491f30202011c17285f7038606ec0ed80e48377003c8f982e51a5a178c0dd903b2086124c7ed41c3841a08ac00941bb8bf626920afc0a5003a01940af837307d5057e8f9801d00ca48a48a4802303660294298800f091a18242238101008e0b9431b8ac103461a0c609815f06e242ac06141738376348a0afc01d00ca02941f540c39a5a011c00791f305ca030c5a98fd0818703b40c180c2814b003c24685310c12111c8f99149077e011c17286370652070c0b983e11c3a008400e83550e3a4a140ee8ac114a2362c19b8683045e304c1068d2d0bc6000451285a1014a05240af86f32642119c75481bb1d4d0776007848d1c3a070c298860923e60b940ab92411a49070e8a48d9f001d06562fb823c82473f44818854f201206940ee4085a3e60b94076808506124872042c441088a47cc120821f010a070c914800f091a040402382e50592065407280311fa2018c8188bbf2012097c2dc8122832b01b41208195001e48a42468509020207cc31b87228483003c246870d0775048e13d87310f56018c0918e73276225c210fd229001e123428481010386110485b84450c6e2bcc3868047001e123477b83bb03460cfc1178312810b02140e1d1f305ca070c0cc41f38dba1a8424986d68387174c2848dd6818b44f42a79040813b03947038b8f27020df47c4400f801e011a046cb3f1cd1003e38691f305ca03b412091f3018a0b9404e819903861f44046821f03e60efc16492291132003c066882112d20e042434241848248a48f982c905ca087c062809d02fa241c0f983bf033238b439887b512f6003c50b87b68483087c4be409d818a0274046821f03e6070c8f982e5059248a412041dd8b360772120c3bf01da22644be895912f6003c2cd8aa510662352062c02d043e031204ec44103e502360f981c324524984120809d046206cc9bd822b00360232120d21d1fce188c69e80930baa388a04ec1c3013a4bf48f9821f245207cc1df82e50592110c007c97d12f6166c007409da3e607cc0e182e50482092404e80410e79092610f81c323e60b9491480e501da241c44c897d12f625a40d28183019a3ff2120c1c31aae498410f81f303864d148a6400f81da241c4be897b001e260210fc49f03e508460c1817f162d07ce72081f2841f4bf421589f0811b023425b808e83f31d743b68b5c83e747cc16482e501da48a448381f31cb61cc43da897d128e169c4c28b1f12fd07ce8f981c31132032c17280ed019a36344b441f180de442c24541c38e1a070c720897c83c7060c1b4827f0e621ccc3d58584838707e40e181e30c6e48743108f890891078e720922903e207e40f141c3838607e40f89229093e078e4c0890703e623520edd0ab229a425c5fc90930ac5054e119821e801f069412f86510a6a060c42087a50f5e1cdc3d8870b05420a942bb828503b6054c2f28249001d070e0fc81f12452127c10785d5038634cc5fd8d291a6214d44208de90e29070e0f18907038625ea0f1cbf71a4e34bc2cd818303c5083e2c3921c83ff2b047d0914c83f3111c720856b041e07e42b583ba83f347cc00e806b2452008c0d981f903fe251c172863704222cc45608bbd14a1084600e806b0a1e0cfc016838c841f15ac0fc894703fe0ee42858b31216e302419f838d05522cb20ffd2290cee19f40298407216e1b6436d41f99b9a4a9a0f8d1f305ca03b20f1cb1f1bd2392a0e1c183034a21520d6c05316c5069e34a868f146505b61708397038505565288046829f2944014414783220a320a2c4550e4104c64c9889d052a242a097c04b13e504960978125122e1a4c4954125808e24ac3488927088e04c449081451246166c031801501da04940c1891b1bda357c3d7891d0e6a39b43e082e311f9051609889211b124524076812500c6382c0c1891b0b66357c48e4125824a2484098c02d124e1a444954125824a04be494868f12550496076892b0d26245c26d8b990e1a23f449180470a6a1f040c1859b1cbd048e02d847711bd016e02d812511ba14dc03185cf11a20d94091854704f2011c0cc88c90b6615443d68785025e449c09888d50e3630ec1c6831121f904c64688063091a339c46984db0ce21c341aa83b8825f016c09288dd0a6e018c02385b304f223242a887ad0f0a151c0cc85cf11a2382c46a8ce711a6136c3868b6d11b50496031805b1c16235409288db077616641d080470a8e09e40c181992205) (ReplayFast.packedGroup 6 0x2a942ce85f70e9e36a46bc87e11391019626780df03b20a32022c22d182901061298340801b133c0038679168a19dc33e883124d2019c1938e410c42115431686291fba48ec139814504760f7466882dc800f1154003800d099e304402080650cbe48dc0fe804480cb07f403d804581f249ac05b4041800e18ec03280a5001a304432f845523f2133c508807b01f21faa007c0a9015a3c72006c63b08aa197c03280a5000e003403e800f14223042007c597048e1862006c50700ca003431d865f000e11548fc80a513a20674007884b0911003e006863b0cbe001c22a91f9014a27440ce80651c023ae41c8400d83fa001c0068065014a003c12386cb0046350472c400f88aa19f44e8862903fa18ec61384cd154e023a006c3b318221154003867d13a202941c88677241218a4032863b001a00f40c4806f20da0a2c0458860801b1154003867d13a202941c88b6308aa001c33e89d11cb2021411682331cf9001e0208007101a0dc422a8b9d001e035468980c300fa197c0fe863b004a0034118922f05de19ec7d686ca801b11540208007101a133c00683d91d0d003602080071a26030c03e80650cbe41440208007101a11545ce8371001e035401280af1a26030c052807d00ca197c0fe863b095a01140bc865f03fa0bbc051822d247a3454412859d0019011695780b6800f010400780c3099e2d1403284550a0e120c767837100fe001c022407f8cf6296a022c07d168a0294032865f08aa18ec40d805700fd003e2678b45014a019432f84550c764e5c0228c8b20a64ebc340867d0702003c263807e818701042678b45014a019432f84550c7602bc061881b018a4e5c02293af0d0201fa062c63b0186197c020806508aa02bc052881b19fe17c40ad817916e205d412983230329030e02084cf168a115433b867d090649a41918066815f01042678b4500ca197c0fe845500f603e406186290cee3f7420292af015d030e02084cf08aa01ec07c8b4500ca18ec7008a1d0186056c1958ecf0d02296a061cc8b07020092020c0411cb100362fb800c80830454061804117c5030e0618c1100ca197c22a847f096a0d2c1db800702ba39545b1400788aa18ec40d832b10f6001a061c0a500ca197c0fe84550c7603e4608804900d202dc3f78391004a05e45488fe1044902de33b91e7015f1b2c92e8066814b141c0ab84cd0cfa403c314819306fa19dc03281fd08aa18ec829848324d2019c0478aa7055a057494b83a5136207ac0c58bae811f01a43654085800e038203fc545137e006c5b9407d89a2197c90e4065982229c41378271004a0dc41ba862d05b6099432f84550c76133428387db0da2399499c8e6d1925015e2e88c92808b0dc4645400f89a603e432f8044800f03e432f8007001e01161ec8d02801f134c003c019003e07f400780450b8611fc3a6800701ca0a2c3a34045801e118407c82710032197c681874b1fbe0114123815d00ae00e2022c00f0e96197c00c80f91a063f7c032804527022e3c2af8fe12521019623080f904e2008432f8b631b5a015e05b8e8c808b0a2c1238038801f03e40108019003e197c035800f1746371439480d71a06011433d815d16c6309c11989d916d1011606b80f90cbe09c431d8d0308c214345118583058e0064035803902aa0cdc73082ee8073118413881fd157a1b2c2c1400f803203e401085190c72006403580f904e2197c00780e513f20e146818a05224e40747ba815d16d1003e170802d14c9001e31c83770aba2c52001c4ef141d000600385070a62000404284490006001c2838001010a003c24691f305ca00b43ed84570a51000e00385070002003c24686371642000c01c8bc90a51000e02b8637000247cc04280070a0e2c8402280d5247238e419e813701b607c4023800f091a0b94294812d196208dc0e6800280af001c042807c808b001c2838001010a2fac3ea8edb0c56055c7a8400780020214023800f091a47cc17292290c6e001c28590b702021124386802d04ae3bdc1dd82a30345001e3868001001e12341dd91f305ca0004042800f059248a4003854f01da018c4af890d12de097c1b184bd0b79001e0008085008e003c9148063008a0e842d38c63000e06cc3b74045800201b419f8062800f240c80f89048003011434080071b8e48a4007848d23e60004080926100ae0b94283850b01ca452402382c907c2048c5f18030800f49ac000c0450a56001c02285070a161a048a4804723e6111c0008337071500068f982e501ca0214023800f091a0ca419e822b045e01941de8d8b038600742f1808f144a01fc000868b029210fc409879c80cb0cf4117922923e608ac17280e5010a011c007848d038602bc6e383eb0bc601940b180fe80cb3f440678495091e3f5a003d1f305ca003c04280450a5648a4032833d09fe12343f685070a161a048a482c9045208bc0ff914926f605f490e86270c460c0c711856106be029400340af81ca44f42a78eb5227e4062052c0e501da04949a1872b0f2a029489e895f12de26746f58988814b123407f8df91c2a029422780f0814b12346b4848f15dd001e072848d018a001c07681251c2a4d0c39887770d12259c740899080cb47cc8a4922926f605f417280450a0e142c072867d0d02011c007848d05920ca418583371d2203b4295820f0642)))) (q (q (ReplayFast.packedGroup 6 0x266428593c312ca269c4ba836900ee01e409f810500fa263c629921f191d01f6285807700f204fc4cc93c312ca25d41b4806500ea42ac06589a70a6e03b408d89af024a098404f9071130501de03a93c300ca42ac84b899912ca25d41b480cb208a04a402280ed00ee2d346da8d4701ce3e3c74e8f99004e060c0b0407792ca263c0198a2b18a501d64d389990a6e142c9e189651a5a04f403c810500ea01f4042897506d2025c4c7803300ed025e0929045127e4f0c02289af012e33cc2698a570891025e9e1896512ea01940768983089a192c66a877308290216285813d020a34b403c93c312ca001c03d8983010a0fd49e04085934e25944c7803308a6104c6bd91da80fb142c09e81051a5a01e49e18965134e19e4958898f006601dc4ba882b278101de1b48dbd191d01d6285813d020a34b403c89a7133214dc9e1896500ca03b44708bc50b4a049495880f5006612ec41a8edb1a160a72022c06500fa011406580770bae37c460f80850c7601d4092408580ca03b4130807d00ee477c2eb8509008a032c4d38069133214dc0be88a5183e0a1c9948f1313d20d7c4d7898f0e8631cc0859325013101de0be806501da02143d7873500ee011403e80650cf2025c60f8e852781025e33c80850f4a1e544b28045019601f44d3850b1a5a04f4958821d020a263c6118c8f12e901160be806501da011404287af0e6a0422022c097024a19e403e89a700d226640be806501da16bc4ba8045114a12bc2dd844112a5011628480451be1025e0be806501da1c1439887ab010a111403280ed02fa269c03489990a6e1d9438287310f56021422082ce810b01a44cc89a702fa38444b2807f86ca28544a9407d80d201940cc407b86be0d9467c895280ef049416c934280eb19e403291fb2612141c60f407383062312038c59b235101a601693c080cb26bc34889ab0d261efc49f40458b5e03940458c00807b00f434b803d00e601a401e8b23008a01943478880808b00f40228b0102fa011401e868f19fe01c44248183007a1a3c4174073805a01ca038c073005a01c2039c03d0d1e1a544424071807a01a6347887880cb392c6e58d76808b00f43478856807b011401e87fc809b00b446140458d26205201ec03d0002137c26d8015009a142c04a8077008a19dc10a86db075248e2026c03d0002137c00a804d01da000426f8015097618dc04b83d50fea3644402404d807a000426d8800808b025c3cb403d807a21dc31c806500e601dc1ea8871009a1e6c02284ed09d621a422985130a0e026c4368acd0355013601e8877005a220c43f807700ea1f14026403d80ca21fc6bb87c70f8a1d24034883b007a0114429887510d101a66bb87c70e3e01a441640658d0219ec43f807700e201d4416888700ca21dc0ab802d1076220c6cd82431c4d0196443882d10fe35dc3e3871f00d220ec2e8806480d301c403a8206807b00f4039807100ea0bc42e482f905f6211c18582630c7a21341ea82df17aa34047b38339250e082c7bb4045807a2074039807700e21bac3cd8d811ae2211c57c8870807b21fc0348847008a00f443b8d770f8e1d242e4832110a500f6016803d110501a603b80710c7a1e9c57b888710d2218c43f80690ee61042034c07300ee01d43ca87b91ae2366c6bb8871110621dc2e683d4809b366c4434045867a08fc022883b10fe221c416804d10ee00b4032c691110501360388075030235dc6d08202808b0cec022884705be21343d38869110e20b403b807100ea35f457b888310c621fc6cd85dd0f8a202c3bc8f7908260da443b40458a1601d4443804510a619e40268d7d02ae220c41688770b5a060c4e1887e809b0114429833b05920cf411f807100ea20ec416817f018209744134045867a08fc03880750b921d1428b8045040a20ea022c5c90e8a1eec03a888700ee35f44418d9b10fd00f634888868023069c8c7400d804200f415c40079cb2004400680070c7603ca008c82b000f0044006800708aa133433b86210cf21c84026806725020c9c88586a10cde057411d814d0d921a7473240118a1e396409b80110e760112008ce5901ba04dc06a80db001a001c22a863b00ca004432d933f01d201a43658bfd00f609dc825816f02f2089c11285d51ed101ee06d865b17ae133422f40119822396409b8007066a003431d847f0e7647b400884b080cb001c00683c6808b16bc00681570e350036003845d0a0e4e5c0228c11070201f407080b90176001c032807b00fe2c041bf835f001a2d1431d85f106021c6404283071482077c3a780a30f7248046d440a3960226843d2859d2581021606580a302fa296c2e8808481471d043d78735159a17445dc870510dd02163a785f705d60b6418a407f80f601940228007172a2d14608837f00f60194022838106e20034267863b1cb2141c838853100fa03842f8871904a612ac03f8f63134101fe93485f7067a08dc6bc8f63139101f603d8065000e074a03dc065001a3a146494065808a133c003800109ad0116022818908aa3912022cc1107020dc45138c1106e23d946898b45074a019400388231d06344c608838106e20dfc2678b4508aa01ec6ea811d03de011203dd24705aa0d7c934807b07ba39040cf82ed154a16742fb874f041a0bf48e3407b833e0b5418286230cae05ec17689a103be) (q (ReplayFast.packedGroup 6 0x34ac4b0404180220b84532403b8c7a0084008802305c24c5c00a805680530054012800d002e0044170863d0042008c98b818d021e007c01d80290b46005460e832d0d262f1c8b54029802200a400a8025002e18f40108023262e063415681bf178e1a4c6bf403b80220b84001402f8c4a197c017403980220b8400a86f8806f16342c482b30c5e3a94017cd9d09c1009600882e1002a00e2011c01105c2005401c800d002e0cfa010c021048e442c1bd4021801a005c09c401da62e1f944874011801a07f400b802117b21b2c31e801d262e04540118449005a49540084023801a07f400b80210d960994222832f161a20fc011401d801a07f400b802117b21b2c31e9317022a0074224802d01a6004200ec00d03fa005c01086cb088a4b6c0698022802307f4008801d0b2d008e16780108043091c5ea4011a3023ca48c3400d8022005c03780370cba003401082b32545008629d865d04ca07f43658c572456099431e87ef08f62cac847400d806e1974037801704ca18f40fe81e500461b2c1468021052200347064023807600dc274801703ca197400882650566303c3148351004600bc0124023806e005c00882b3181e0d4401187290c5218bc32e82650c7a04bc1494023806e005c00882b30b1a303c1a88629007613a40f2865d00de099400a8603005e009452882351032008c0208f1a807700dc2748a64806f00dc92a8a64806f00dc92a802d0b2e01bc30c8011005a09942228e5313ea197c0104037805a4954037801104ca18f42cb861924560adc3f7803704fa0a4a01bc0111cb211146e280fc805f012c02a40218c7a1fbc01040258c7a1fbc00a8f790df200867b2857c803b06c42fa4011803a09940fe803b058205946d682bd0cb208c4109904d009605ac0178245004a00847508b270022138401b85070a5a0322008c1fd000616c4008403b846e01bc11681bd008d00de23f84e0805f01bc3658147022a031c71540259b06048200fc5b10076268200bc01f002e01bc1a5936b04ca18f401780370fd600940248292806f4bfc1a5806f005e18f44e58265076e14ec64b831c805f07f403f86ca80473d9437c401f802e0d2c00f8543076d007e00f806f06964dac132863d03fa008c97f84a9016e18d2011c34b26d609941db81af058600761708a470005005e0178023004209941aa801d0c7a0d4c00b806706560d5c58a83ba802f00bc1ab8355003a008401182650c7a07f40358017011e2c5419583ba802f00f41a983430042099431e82b1055a0abc61081130daa1a84362923925ba08cc33786c90d8e061c05a816905161a7c01b86b1260e005c0958ee68077167c2d3804d0b2d00e6123910b0df100be01c82e104ca18f41da83b700da01fc01d802f008606c47e084a9095a15ec5328f6b0a61010e132863d094612642bf8fc0805f00540c6803b00720edc03683b500fe0b84132863d0086096c114822f036245ec5de89df1f82438425684a309fa494c3c89309088a024c03e8f8303f20a2c017407d883201f41338b070c16312a021c03b00720edc03683b500fe09940218a55095206c47e0402f805e000a021c015031a0edc1da82650a8615fc7e080f9004a0954114818f08920224112403b845a0c9401c83b700da0ed403f82650c7a00ec0428099012e027c021801f0a8612fc093409f822a088a04cc03900760c941db83b50132027c1458b050466198a04fcab10ea10266042803900760abc1db806d076a01fc132863d012e0a2c4dc84990131025e01c82ad00da053a042c039055a01b40a78015007200ec1928085012e01b4145809b855a0b840148003132a392204cc2e1002a07e4501409781b204ea042c0190036049c08f85051edd010e279853b033500ee036807f055a18f401d804302a901fe1cc870f16c61c4c364823b03421a7203ec5b10efe16cc18740418726072201cc041076e0ed40fe806d0d9618f401c8265035e15fc2c1802517fa47645e04041a6d60edc1da81fd00da1b2c020863d007209945f384a900fa27fc146407d802a3292020c2650c7a36b402082be80f70da40c1808103c6184430985551f7e11ca03bd37b044101d62ea837d16a901ce0c1819680d31a4c4c8406584be4d32030c4df0001011626d8000808312a42c14033946228b42ef8a34800701949e180070082275403480652786001c001850700e60104068803312ca01144d38999178a14dc41a8f9b1ef601ea020d3c30006263c00388a5008a411449f804100c217449e04073880e008c010801d08b217a2030c5070c761e448fd9289024a042c3378c7b18d501060208069133101064ba800700ca4f0c4b288a5134e03b4039883880070194076885d135600b44cc807310ba26ac016899909fe01940768007114a4f0c4b29045127e269c41c897508ae1ad40998c83209e095c00184d900c60d0419e836505920c7c07b8c72800f01a49e18965133201fc03a80cb1332411449f93c312ca269c03280ed000e0184082811b024a1694470825300820cf41648c0480c3001c03b845727860c0427b852d24f1001e03b89a7133214dc28593c312ca01944c7803300c204fc03c883508262f143b980070f2a260c66791d080c34f0c4c7807712ca269c08280610f321ddc7404061a78600cc4c78965134e476c27584530a26018203bc0750196) (ReplayFast.packedGroup 6 0x760088045005600740368018803b01840158011008a032c236837b24d60072015c02b00830184001402b805a004402283310043005476f9009011e186200ec011251219bc03086b10256008400e86fa803300545df8edf010e1862008c0cb0a1634b4003813d005619ec99e92c32472019c00c8091088208b400a926d0022061a015c0cb005634b402b842d00060184224402b8196142c09e8105000e34b4016804104ae0d0419e82c9013a013403e84470a5a3b5c1908015000208dc528802a813b48e400c8b568083142c065813d000e34b45ab8019013a48e4020409d819634b400384451dae2c8419e82371dba011a022c045000500be01780931185026e34989a2813313842db922080c70e6c0314097878a018a02cc05900c502561e580628127169c031408f8b66018a045c3c300c502261e88062810f16e403140178cee005a042c081035101d6040882880d702041fe40698a8e15d2025cea7038e3ff2019c5d1000e09646688445046a4cda010c021006500ae010802a80070084001403f838245e201dc231036608dc7a14027810204949a180ec803f353c5a08c41190e07a45d3401b86c6018a003c50b000e17540ab8bbb0076007c42f926d0036142c56d8006803f001c5dd85930a16055c01685d500c2007c9668177020e01d200fc00703ce142c0ab81911802498400dc2170231001e129833d000e01841918b010005001e00f850b216e02040038027007e0b8c025821b003627c2025c50b002a00fc022806b003e0e3485b804b0d92186436a86c30396154a025c50b00d2012a01fc50b216e00540408007004e0bac5b280070a1642dc12c821b026a015a013c50b06821b2c10d803e800f009c0428b13008a001a042c25316c9009e77b801f004e154c2858015010a000403582531db9009e00f8015061a142c68d80850002135469690ab076a42dc031838d0a5a039c013806b010207d40948329010e3bdc0448153067902260878329045e0cdc2d1858d0292073c0ac8fc2810f42d45e88c9d22fd021600f80150102142c0358141000d007e57b801e80e7175c284803e80bf018c2d9818306ca017c880923d1df1017e039818300c616cc1b285570f5e1cd43d587e70102017c1e490b90816151c880838d09b6000a039c06300be0f240c185b32209017e03181830b660d9402f91031c3a440202fc18300c616cc1b2854700be018c2d9818306ca44040c180630b660d942ab87ab0fce1ebc39a840b0a8e48f4039405f8816440402f838c80e7018c0408073022e42e400140739c862d6a009c01300e600b44d6407389be018c26a899b008e01cc4c2401389be018c009836312cd004e04084df00c6135426d84bb008e259c4c285b919ce407c3c18bc70eee105403c8013019634b47a0401381d631bc4cd817d02fe2b8447140118026004203fc013013901f600980bc80d7004c151406980264bba02bc013261101560098ed2809f004c99c404d80260932025c01301e5010e0098b388083004c5de403f80261a0a01ec699135900ee00991fa807300fc1ad40298a06005a011cb7500c5007e009850b0bae37c47c4808b15c60f545bf933b033a2f8a00bc0170076102c01480010976008c00a801f0072018c28584d509b60254040890901da25ac023897904be194c673844d0f0e1cd433f88d7131643744c381570036046201dc95b002600a400f8023007200ec65d8aa9130d00ee00084db002a142c04a8e650076004c285833724620464597403b8026142c19e885f035a021c6098682807300a495d8016804700a426f80011322111c01140378caa0714529402f8b3e018a006c013197500160068004803f007c00b402586ce018a00fc0292576007c001802501da4edc00084d509b6018403184bb005e2fd450f8cfd1a42097c040802d0c360d9c68f402fa76e000403084bb005e226c484898d04be00b45068987030a016a017c00109b625aa012c029004a137c0008c81088e0092014c01f0005009600a8017802e2642011c06918f9007e34789908027007c31b863d05b2004c5918e508027007c31b863d00260baa010c0131625007e31b8002803b08bc1bc401b8d961fcc0dc40178d2624d2009c2e9168e2d9c732802d03fa0b7c2228a5c80234c2409e933b0105003e01e83aa801b003400a92551559003600a863d002e003400882e10042008c012801b051614b498b852f031a007400f8029008217e401686010ba2043c7a580130296428421f800f006e154c0178c111e7e0b5405f4037807a45a488091ab0ae644b2017c04f0aa60f1423c80dd1cc645ac88180a71f89003e0078297005d004e007829714a2004c017c2b3055a059c2d1803d029610fc345829b26ea1dc418d8523065a2bb2014c0150c7a0ffa00ec011002a0b84649865d004618f4010801100364c5c29682e1002e18040f2858d0b120acc2a08ea51eca138200dc023004218f498b8017001a006c00882e1004600bc00a852d006e1804649401b804600e401080170052006c2968daf0d99006e006802900220b84011802f007200940108265002a18f498b852f031a00ec00d816b02e200742528d2d01360b1a01dc039007629140118025001a005c00882e10a5e18f401093170052304400f802f02fa12ec132819b211a01041268601258e1a144df81e11736))) (q (ReplayFast.packedGroup 6 0x860008d16803f00046864017800230d2003c001003603b4007801f000e0334012806f001a004c25d8017030a016a006c00d0135007e63c800e803b016c076401b8156003e007844500dd003e007800d003600c2007c00d001e12ec0098030801f00fc022800f0a6e00d2007c00100a201d4030879f011e011a006c00d001e01bc016899a801f1a4c004803f001b007400680ed0082011c0658f19001e238c0198a39007a04942e88042801f00cc2cd8535041201e4696400d801e03b40238547007201240cc8021001a1a4c022801f00bd008602480ed008e060c01386930e6227340104049807201040658df101da011c0c1859b0092009c3498731008a1eac0fb4049807219e4027806e807303b402080cd0d2600e2020c0ed008e01c4076804703061ebc39a80408077166c29a806a805700043f4401d800e000602b8001088e01ba00cd12904564dec05040058d26179c01a40018002001200bc08118dd005601b8014801f00ac0024009805a01ba002c01700a60404034806700a6006404c808100d200640048005001e3d04076869300ed003e0348581001201a400c800501ca3fc40298067077640947e9801d1d5a02a40768bc70a5a3f8481390eb092a01844be890703f6018c00740058a1601a403390b700d200640298067008e00140218099007601ec0de4005808e020409480050016012c0348067013a3c82002c0690a5a012c040805300ce3874002800b1e4241948bb902122e642cc02c80b1092a03bc3e6400580d200640048fb300ce1c44024807f012206cc510400180ca0014000403d807a00ca001c1c50005016e02d80028003000423e407b8002063203bc0011c25002e000800a80e700040ea406f80021f72033c4df0005019632b800280c300044994051800224c2025c001064d0116000892e807f000449b40398002224201ac001127500ce00089408063000449c402f800223fa015c00105cd008600088cc803f317c001401ba292000a00cc4db0005005e6ef800280271c3400140118002007c4a080ed11c6049410089a8800f03ec000c00300c20044000803300a1000600880330022005c2d580031cca005c00080110baa297c00c803f008a001c0098bbf01ca011c17182c900ce12ec01a8077009605f4292801b17ca33c40178f46802f000c00c80131cca0b2403380010976005c010825f0c36006c0128cea8043000c01f8045000e004c7328bbf008e0b8c03d8066802f004400b80728033001c00988a28023001c0098011005a006402888a30006011c0098e6505c60b2403380010976186c292825f02fe2bc200cc013002200b4022897306be00fc0228007002600440168bbf01ca006c00c80970112258c81d85d31f26038a00cc003000200fc0228007002600440168bbf00320394705858100623adc92081b701160ee4758401986be004401680470026019c022817d02fe3b24594801b16350046023801300ce00840088183007205fc00d8b3d00de0842008c003004200fc0cc8045000e039402380010022006404485811d4d004601f8199008a001c072801120190086001803f1cca0664022800701ca0b8c00082c900ce00ac03283e7004240348189009011a4212010c031007e011400380e5008e006401081d704563ffa032c03f008a001c0728047200600648804031807e011400380e5008e3a9c00c8ef88057000c0038e6505c60b240338001097600fc05980391d96271a003c00300220194003806100023994705804700260b8c1648067097600ac48888df135a260412f8e5b02fe19342268735022218541af801b004a14cc4b19049132d00ae001850b00c242dc00380111c16011c00b803f008a00b4953838d033200c4015900322023bc48558095038e0ed477b90ce80cb000c0038e65002e018400882e300ce0114028802d254e00ac482896d12e201944694051802601144b94013802601145a5403980ce00fc02280388027000c000801700ce00fc348801300e6004434888e300063994023869100020b2403384bb02fe0a0c399878508de11347058984806b000c0228051000600d4000407b97ca01ec601406f8006173c00b900680cf00fc07640539cda000a025c5a1004305cc0254019810e023c5df802d2011005e001800109be000c33e867b0b7e01b430c8019000e005c36b808b0daa206439d4019808a0394010869f005a0062010c04500421a7a00bc0030c5219ec95d867d0b7e188491080170ac20e640298007216e066438783ed16c61fcc5b4401780060e6400b867d000201bc42d870f0dc20fb427287c300ce199499d87f3000e020c5b4409da2e202248bc4015802a017419340919cde000a004c0030cea002403ec03f006e01740054009801200fe86b80028013000c01b8009064e19d402e4009806e01f4004822b24d606d40234037a4aa000a004c07d008e000c040915d006e4dec01f800880fb1dec00140759c16000a02ec047000601d432b853d1726442c00180750cae14f4848805d037901d6001807500fa05b45c9407d80060a2c9104075800608e43814069a3e6000a02bcddd0005013639c8074803b0074811404181020a0a015c06913b90076756809720490046020802b006600ac0168011008a0074026838d002a06640188edf2012023c03491008057011400a801116a5) (q (ReplayFast.packedGroup 3 0x404d806f008e001c02e8037001600b4349899b0b9e001c00a805d00da00dc3368591024a229c48a8d3b05ee238c08580291ab50016002803a8003026c004802b005a011c003805d006e00e4349801f004e005c000804c8013026c037800700ba00dc005802d006a001c00a80470126002401291988013024c003801500da00dc00481a50031002600380371215001e004801b000e07d400e806e800f003c349800d002612ec00380f5004200940088046804300ac006800701da004c25d8023003e011c010808f010a015400b400d801a003a011c693001d0006000802280730004039403580020e32013c00117e5) (ReplayFast.packedGroup 1 0x6f088e0004037800700ba00dc01680030012011c01f8031024a00cc002802e801301f400340018002000e00180068003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37618 : (runProg 6 (evenMask 217) (s37618,get4 s37618 0) p37618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h87 h94 h104 h112 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u40 := (R u104 Z2030 104)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37618 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4011 u12 12) u76 76),Z7086,(R u1 Z4 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4987 u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5487 u127 127),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u104 Z2907 104),(R Z6348 u80 80),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z269,(R (R Z4719 u117 117) u127 127),(R Z7299 u80 80),Z269⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5123 u84 84) u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2180,(R Z5631 u127 127),Z2180,Z2180⟩,⟨(R u126 Z3207 126),(R Z6696 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R Z4801 u12 12) u76 76),(R Z7544 u116 116),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1490,Z5235,Z1490,Z1490⟩,⟨(R u126 Z2380 126),(R Z5760 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3503,Z6809,Z3503,Z3503⟩⟩,⟨⟨Z877,(R (R Z4873 u12 12) u76 76),(R Z7746 u116 116),Z877⟩,⟨Z1753,Z5368,Z1753,Z1753⟩,⟨Z2656,Z6008,Z2656,Z2656⟩,⟨Z3710,Z6926,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4127 u84 84),Z7128,(R u65 Z32 65)⟩,⟨(R Z1124 u94 94),(R Z5032 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1959,Z5521,Z1959,Z1959⟩,⟨(R u121 Z2954 121),Z6428,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z7401 u80 80),(R (R u7 Z317 7) u23 23)⟩,⟨Z1363,(R Z5146 u84 84),Z1363,Z1363⟩,⟨Z2223,(R Z5662 u127 127),Z2223,Z2223⟩,⟨Z3320,Z6731,Z3320,Z3320⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z4820 u12 12) u76 76),Z7594,(R (R Z647 u69 69) u79 79)⟩,⟨(R u87 Z1581 87),Z5268,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R Z2425 u48 48),Z5793,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3545,Z6839,Z3545,Z3545⟩⟩,⟨⟨(R Z916 u84 84),(R (R Z4896 u12 12) u76 76),(R Z7785 u116 116),(R Z916 u84 84)⟩,⟨Z1773,(R Z5396 u127 127),Z1773,Z1773⟩,⟨Z2673,Z6080,Z2673,Z2673⟩,⟨Z3756,Z6960,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4291,Z7167,(R u65 Z66 65)⟩,⟨Z1193,(R Z5065 u84 84),Z1193,Z1193⟩,⟨(R u112 (R u104 Z2067 104) 112),(R Z5576 u127 127),(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u57 Z3019 57),Z6504,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R (R Z7466 u80 80) u116 116),(R u65 Z427 65)⟩,⟨Z1390,(R (R Z5171 u84 84) u127 127),Z1390,Z1390⟩,⟨Z2250,Z5699,Z2250,Z2250⟩,⟨Z3378,Z6755,Z3378,Z3378⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4837 u12 12) u76 76) u127 127),(R Z7632 u116 116),(R Z703 u94 94)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5302 u127 127),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2547 121),(R (R Z5834 u117 117) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,Z6868,Z3591,Z3591⟩⟩,⟨⟨Z977,(R (R Z4917 u84 84) u117 117),(R Z7832 u116 116),Z977⟩,⟨Z1820,Z5426,Z1820,Z1820⟩,⟨Z2735,(R Z6176 u80 80),Z2735,Z2735⟩,⟨Z3805,Z7013,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4543,Z7232,(R Z165 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5090 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z5600,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3069 u127 127),(R Z6596 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4782 u12 12) u76 76),Z7512,(R Z487 u76 76)⟩,⟨Z1424,Z5193,Z1424,Z1424⟩,⟨(R Z2292 u76 76),(R Z5724 u127 127),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3443,(R Z6785 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R (R (R Z4855 u12 12) u76 76) u117 117),Z7693,(R (R Z784 u12 12) u48 48)⟩,⟨Z1717,Z5325,Z1717,Z1717⟩,⟨(R Z2607 u116 116),(R (R Z5870 u117 117) u127 127),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3645,Z6893,Z3645,Z3645⟩⟩,⟨⟨Z1032,Z4950,Z1032,Z1032⟩,⟨(R u104 Z1851 104),Z5454,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2828,Z6260,Z2828,Z2828⟩,⟨Z3858,Z7058,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4027 u12 12) u76 76),Z7091,(R u1 Z9 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4994,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5504 u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z2939 57),Z6372,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z292,(R (R (R Z4733 u12 12) u76 76) u84 84),Z7312,Z292⟩,⟨Z1322,(R Z5128 u84 84),Z1322,Z1322⟩,⟨Z2187,Z5644,Z2187,Z2187⟩,⟨(R u64 Z3221 64),(R Z6712 u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z606,(R (R Z4805 u12 12) u76 76),Z7568,Z606⟩,⟨Z1499,(R Z5246 u127 127),Z1499,Z1499⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z5775 u117 117),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3512,(R Z6816 u116 116),Z3512,Z3512⟩⟩,⟨⟨Z895,(R (R Z4878 u12 12) u76 76),Z7753,Z895⟩,⟨Z1757,Z5374,Z1757,Z1757⟩,⟨(R Z2660 u116 116),Z6028,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3716,(R Z6933 u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4171 u84 84),(R Z7135 u116 116),(R u1 Z36 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5047 u117 117),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u104 Z1963 104),(R Z5531 u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2958 121),Z6448,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4751 u12 12) u76 76) u84 84),(R Z7413 u80 80),(R u7 Z339 7)⟩,⟨Z1369,(R Z5151 u84 84),Z1369,Z1369⟩,⟨Z2230,(R Z5668 u117 117),Z2230,Z2230⟩,⟨Z3326,Z6735,Z3326,Z3326⟩⟩,⟨⟨Z652,(R (R Z4824 u12 12) u76 76),(R Z7603 u116 116),Z652⟩,⟨Z1606,Z5274,Z1606,Z1606⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R Z5806 u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3550,(R Z6846 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R Z940 u23 23),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),Z7799,(R Z940 u23 23)⟩,⟨Z1790,(R Z5408 u117 117),Z1790,Z1790⟩,⟨Z2677,Z6104,Z2677,Z2677⟩,⟨Z3778,Z6976,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4311 u127 127),Z7178,(R u65 Z70 65)⟩,⟨Z1201,(R Z5070 u84 84),Z1201,Z1201⟩,⟨(R u104 (R (R Z2079 u72 72) u103 103) 104),(R Z5581 u117 117),(R u104 (R (R Z2079 u72 72) u103 103) 104),(R u104 (R (R Z2079 u72 72) u103 103) 104)⟩,⟨(R u57 Z3029 57),Z6524,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z436,(R (R Z4768 u12 12) u76 76),(R (R Z7484 u80 80) u116 116),Z436⟩,⟨Z1394,(R Z5181 u84 84),Z1394,Z1394⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z5703 u117 117),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3386,(R Z6762 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4841 u12 12) u76 76),Z7646,(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R Z5306 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2563,Z5854,Z2563,Z2563⟩,⟨Z3596,(R Z6879 u116 116),Z3596,Z3596⟩⟩,⟨⟨Z982,Z4923,(R Z7849 u116 116),Z982⟩,⟨Z1827,Z5432,Z1827,Z1827⟩,⟨(R (R Z2743 u54 54) u61 61),Z6192,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3818,(R Z7025 u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z4583,(R Z7255 u116 116),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u121 Z1270 121),(R Z5102 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,Z5608,Z2136,Z2136⟩,⟨(R Z3095 u58 58),Z6616,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z491,(R (R Z4787 u12 12) u76 76),Z7518,Z491⟩,⟨(R Z1443 u76 76),Z5208,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5739 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3455,Z6794,Z3455,Z3455⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4859 u12 12) u76 76),(R Z7710 u116 116),(R u1 Z823 1)⟩,⟨Z1729,Z5344,Z1729,Z1729⟩,⟨(R Z2612 u116 116),Z5960,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3653,Z6898,Z3653,Z3653⟩⟩,⟨⟨(R Z1049 u23 23),Z4955,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u104 Z1862 104),(R Z5463 u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2837,Z6280,Z2837,Z2837⟩,⟨Z3864,Z7064,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4039 u12 12) u76 76),Z7097,(R u1 Z15 1)⟩,⟨Z1108,Z5010,Z1108,Z1108⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5509,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z6400,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4738 u12 12) u76 76),Z7346,(R (R Z296 u69 69) u72 72)⟩,⟨Z1338,(R Z5133 u84 84),Z1338,Z1338⟩,⟨Z2196,(R (R Z5649 u117 117) u127 127),Z2196,Z2196⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6716 u80 80),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z621,(R (R Z4810 u12 12) u76 76),Z7582,Z621⟩,⟨Z1560,Z5255,Z1560,Z1560⟩,⟨(R u126 Z2394 126),(R Z5782 u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3521,(R Z6827 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z908,(R (R (R Z4882 u12 12) u76 76) u127 127),Z7765,Z908⟩,⟨Z1761,Z5380,Z1761,Z1761⟩,⟨(R Z2664 u116 116),Z6040,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3729,(R Z6939 u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4191,Z7149,(R u1 Z40 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5054,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z1969,(R Z5541 u127 127),Z1969,Z1969⟩,⟨(R u121 Z2962 121),Z6464,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4755 u12 12) u76 76) u84 84),(R (R Z7442 u80 80) u116 116),(R u1 Z389 1)⟩,⟨Z1374,(R Z5162 u84 84),Z1374,Z1374⟩,⟨Z2237,Z5684,Z2237,Z2237⟩,⟨Z3353,Z6741,Z3353,Z3353⟩⟩,⟨⟨Z663,(R (R Z4828 u12 12) u76 76),Z7614,Z663⟩,⟨Z1623,Z5279,Z1623,Z1623⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R Z5813 u117 117) u127 127),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3568,Z6852,Z3568,Z3568⟩⟩,⟨⟨(R u87 Z961 87),(R Z4904 u84 84),(R Z7815 u116 116),(R u87 Z961 87)⟩,⟨Z1799,Z5415,Z1799,Z1799⟩,⟨Z2681,Z6120,Z2681,Z2681⟩,⟨Z3784,Z6988,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4411,(R Z7199 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1207 u23 23),(R Z5078 u84 84),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨(R u57 Z2093 57),(R Z5586 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3033 57),(R Z6562 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4773 u12 12) u76 76),Z7495,(R Z462 u12 12)⟩,⟨Z1399,(R Z5185 u84 84),Z1399,Z1399⟩,⟨Z2271,(R Z5707 u127 127),Z2271,Z2271⟩,⟨Z3413,Z6770,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4846 u12 12) u76 76),Z7663,(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z5310,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5860,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3613,Z6885,Z3613,Z3613⟩⟩,⟨⟨Z986,Z4932,Z986,Z986⟩,⟨Z1834,Z5437,Z1834,Z1834⟩,⟨(R u126 Z2813 126),Z6224,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3825,Z7039,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4643,Z7262,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z5111 u84 84) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2160 u58 58),(R Z5616 u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3120 u128 128),Z6640,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4793 u12 12) u76 76),Z7525,(R Z515 u12 12)⟩,⟨Z1447,Z5219,Z1447,Z1447⟩,⟨Z2336,Z5744,Z2336,Z2336⟩,⟨Z3470,Z6798,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4864 u12 12) u76 76) u117 117),Z7733,(R u65 Z847 65)⟩,⟨Z1740,Z5352,Z1740,Z1740⟩,⟨Z2623,Z5976,Z2623,Z2623⟩,⟨Z3663,(R Z6915 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u87 Z1060 87),Z4968,(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨Z1874,Z5471,Z1874,Z1874⟩,⟨(R Z2849 u23 23),(R Z6296 u80 80),(R Z2849 u23 23),(R Z2849 u23 23)⟩,⟨Z3881,(R Z7072 u80 80),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4105 u117 117),Z7104,(R u65 Z21 65)⟩,⟨Z1115,(R Z5017 u117 117),Z1115,Z1115⟩,⟨(R u104 Z1952 104),Z5513,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2950 121),Z6412,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4742 u12 12) u76 76),(R Z7381 u116 116),(R u7 Z304 7)⟩,⟨Z1349,(R (R Z5137 u84 84) u127 127),Z1349,Z1349⟩,⟨Z2217,Z5655,Z2217,Z2217⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6720,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z632,(R (R Z4814 u12 12) u76 76),Z7589,Z632⟩,⟨(R Z1577 u23 23),Z5263,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2417,Z5786,Z2417,Z2417⟩,⟨Z3530,Z6833,Z3530,Z3530⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z4892 u12 12) u76 76),(R Z7774 u116 116),(R Z912 u84 84)⟩,⟨Z1765,Z5387,Z1765,Z1765⟩,⟨Z2669,Z6056,Z2669,Z2669⟩,⟨Z3738,Z6951,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4243,Z7155,(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5060 u84 84),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u7 Z1993 7),Z5561,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6484,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4759 u12 12) u76 76) u84 84),(R Z7449 u80 80),(R u65 Z418 65)⟩,⟨Z1384,(R Z5167 u84 84),Z1384,Z1384⟩,⟨Z2241,Z5695,Z2241,Z2241⟩,⟨Z3372,Z6748,Z3372,Z3372⟩⟩,⟨⟨Z696,(R (R Z4833 u12 12) u76 76),Z7622,Z696⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5291 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2518 57),(R Z5828 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3574,(R Z6861 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z973,(R Z4911 u84 84),Z7827,Z973⟩,⟨(R Z1815 u67 67),Z5421,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2685,Z6138,Z2685,Z2685⟩,⟨Z3799,Z6994,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z160,Z4473,Z7205,Z160⟩,⟨Z1223,(R Z5086 u84 84),Z1223,Z1223⟩,⟨(R u121 Z2117 121),Z5595,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z6576,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z483,(R (R Z4778 u12 12) u76 76),Z7502,Z483⟩,⟨Z1407,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1407,Z1407⟩,⟨(R u112 Z2279 112),Z5715,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3424,(R Z6777 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4850 u12 12) u76 76),(R Z7683 u116 116),(R Z779 u12 12)⟩,⟨(R u65 Z1703 65),Z5315,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2592,(R Z5864 u117 117),Z2592,Z2592⟩,⟨Z3635,Z6889,Z3635,Z3635⟩⟩,⟨⟨Z990,Z4940,Z990,Z990⟩,⟨(R u104 Z1845 104),Z5443,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2821 u117 117),Z6244,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3837,Z7050,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z247,(R Z4691 u127 127),(R Z7293 u80 80),Z247⟩,⟨Z1288,(R Z5117 u84 84),Z1288,Z1288⟩,⟨Z2166,(R Z5624 u127 127),Z2166,Z2166⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6660,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z535,(R (R Z4797 u12 12) u76 76),Z7533,Z535⟩,⟨(R (R Z1471 u30 30) u61 61),Z5223,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2345,Z5750,Z2345,Z2345⟩,⟨Z3489,(R Z6804 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4868 u12 12) u76 76),(R Z7739 u116 116),(R u65 Z856 65)⟩,⟨Z1746,Z5360,Z1746,Z1746⟩,⟨Z2637,Z5992,Z2637,Z2637⟩,⟨Z3677,Z6922,Z3677,Z3677⟩⟩,⟨⟨Z1079,(R Z4978 u127 127),Z1079,Z1079⟩,⟨Z1893,Z5479,Z1893,Z1893⟩,⟨Z2878,(R Z6316 u80 80),Z2878,Z2878⟩,⟨(R (R Z3987 u12 12) u76 76),(R Z7078 u80 80),(R (R Z3987 u12 12) u76 76),(R (R Z3987 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4015 u12 12) u76 76),Z7087,(R u1 Z5 1)⟩,⟨(R Z1099 u54 54),Z4989,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5496,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u104 Z2914 104),Z6352,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z270,Z4723,(R Z7300 u80 80),Z270⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5125 u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2183,(R Z5639 u117 117),Z2183,Z2183⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6700,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z4802 u12 12) u76 76),(R Z7550 u116 116),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1495 u94 94),Z5239,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2382 126),(R Z5764 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3505,Z6811,Z3505,Z3505⟩⟩,⟨⟨Z879,(R (R Z4874 u12 12) u76 76),Z7747,Z879⟩,⟨Z1754,Z5371,Z1754,Z1754⟩,⟨Z2657,Z6016,Z2657,Z2657⟩,⟨Z3712,Z6928,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4131 u84 84),Z7129,(R u65 Z33 65)⟩,⟨(R Z1126 u94 94),(R Z5035 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1960,Z5524,Z1960,Z1960⟩,⟨(R u121 Z2955 121),Z6436,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4748 u12 12) u76 76),(R Z7405 u80 80),(R u7 Z335 7)⟩,⟨Z1364,(R (R Z5147 u84 84) u127 127),Z1364,Z1364⟩,⟨Z2224,Z5663,Z2224,Z2224⟩,⟨Z3322,Z6732,Z3322,Z3322⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z4821 u12 12) u76 76),(R Z7595 u116 116),(R (R Z649 u69 69) u79 79)⟩,⟨(R u87 Z1584 87),Z5269,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R Z2426 u48 48),Z5794,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3546,Z6840,Z3546,Z3546⟩⟩,⟨⟨Z917,(R (R (R Z4897 u12 12) u76 76) u127 127),Z7791,Z917⟩,⟨Z1787,Z5403,Z1787,Z1787⟩,⟨Z2674,Z6090,Z2674,Z2674⟩,⟨Z3763,Z6961,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4299 u117 117),(R Z7168 u116 116),(R u65 Z67 65)⟩,⟨Z1195,(R Z5067 u84 84),Z1195,Z1195⟩,⟨(R u104 Z2068 104),(R Z5577 u117 117),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z3020 57),Z6508,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4765 u12 12) u76 76) u84 84),(R Z7471 u80 80),(R u65 Z428 65)⟩,⟨Z1391,(R Z5178 u84 84),Z1391,Z1391⟩,⟨Z2256,Z5700,Z2256,Z2256⟩,⟨Z3382,Z6757,Z3382,Z3382⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4838 u12 12) u76 76),Z7637,(R (R Z704 u80 80) u94 94)⟩,⟨Z1659,(R Z5303 u117 117),Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z5835,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,Z6870,Z3593,Z3593⟩⟩,⟨⟨Z978,(R Z4919 u84 84),(R Z7838 u116 116),Z978⟩,⟨Z1821,(R Z5427 u117 117),Z1821,Z1821⟩,⟨Z2738,Z6180,Z2738,Z2738⟩,⟨Z3806,(R Z7014 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4547,(R Z7246 u116 116),(R Z166 u12 12)⟩,⟨(R u57 Z1248 57),(R Z5096 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z5602,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z6600,Z3071,Z3071⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4783 u12 12) u76 76) u127 127),Z7513,(R Z488 u76 76)⟩,⟨Z1427,Z5198,Z1427,Z1427⟩,⟨Z2295,Z5730,Z2295,Z2295⟩,⟨Z3445,(R Z6786 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z811,(R (R Z4856 u12 12) u76 76),(R Z7695 u116 116),Z811⟩,⟨Z1723,(R Z5326 u127 127),Z1723,Z1723⟩,⟨(R Z2608 u116 116),(R (R Z5871 u117 117) u127 127),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3647,Z6894,Z3647,Z3647⟩⟩,⟨⟨(R Z1044 u23 23),(R Z4951 u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u104 Z1855 104),Z5458,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2830,Z6264,Z2830,Z2830⟩,⟨Z3859,Z7059,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4031 u12 12) u76 76),Z7092,(R u1 Z12 1)⟩,⟨Z1103,Z5000,Z1103,Z1103⟩,⟨Z1924,(R (R Z5505 u117 117) u127 127),Z1924,Z1924⟩,⟨(R u57 Z2940 57),Z6376,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z293,(R (R Z4734 u12 12) u76 76),Z7322,Z293⟩,⟨Z1328,(R Z5129 u84 84),Z1328,Z1328⟩,⟨Z2188,(R Z5646 u127 127),Z2188,Z2188⟩,⟨Z3231,Z6713,Z3231,Z3231⟩⟩,⟨⟨Z609,(R (R Z4807 u12 12) u76 76),Z7572,Z609⟩,⟨Z1553,Z5247,Z1553,Z1553⟩,⟨(R u126 (R u112 Z2390 112) 126),Z5777,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3515,Z6817,Z3515,Z3515⟩⟩,⟨⟨Z897,(R (R (R Z4879 u12 12) u76 76) u117 117),Z7755,Z897⟩,⟨Z1758,Z5376,Z1758,Z1758⟩,⟨(R Z2661 u116 116),Z6030,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3719,(R Z6936 u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4179 u84 84),Z7138,(R u1 Z37 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5050 u127 127),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u104 Z1965 104),Z5537,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2959 121),Z6452,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4752 u12 12) u76 76) u84 84),(R Z7417 u80 80),(R u7 Z340 7)⟩,⟨Z1370,(R (R Z5156 u84 84) u127 127),Z1370,Z1370⟩,⟨Z2232,Z5670,Z2232,Z2232⟩,⟨Z3339,Z6737,Z3339,Z3339⟩⟩,⟨⟨Z653,(R (R (R Z4825 u12 12) u76 76) u127 127),Z7608,Z653⟩,⟨Z1611,Z5275,Z1611,Z1611⟩,⟨(R u112 (R u104 Z2482 104) 112),Z5808,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,⟨Z3563,Z6847,Z3563,Z3563⟩⟩,⟨⟨(R Z942 u23 23),(R (R Z4901 u12 12) u76 76),(R Z7801 u116 116),(R Z942 u23 23)⟩,⟨Z1791,Z5410,Z1791,Z1791⟩,⟨Z2678,Z6108,Z2678,Z2678⟩,⟨Z3780,Z6978,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4313,Z7179,(R u65 Z71 65)⟩,⟨(R Z1203 u23 23),(R Z5071 u84 84),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2083,(R (R Z5583 u117 117) u127 127),Z2083,Z2083⟩,⟨(R u57 Z3030 57),(R Z6528 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z440,(R (R Z4770 u12 12) u76 76),Z7490,Z440⟩,⟨Z1395,(R (R Z5182 u84 84) u127 127),Z1395,Z1395⟩,⟨(R (R Z2268 u12 12) u48 48),(R (R Z5704 u117 117) u127 127),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3388,(R Z6764 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4843 u12 12) u76 76),(R Z7650 u116 116),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),(R Z5307 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2564,Z5855,Z2564,Z2564⟩,⟨Z3609,(R Z6881 u116 116),Z3609,Z3609⟩⟩,⟨⟨Z983,Z4925,(R Z7851 u116 116),Z983⟩,⟨Z1828,Z5433,Z1828,Z1828⟩,⟨(R (R Z2744 u54 54) u61 61),Z6200,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3821,(R Z7032 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4603,Z7256,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u121 Z1271 121),(R Z5103 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z5609,Z2151,Z2151⟩,⟨Z3107,Z6620,Z3107,Z3107⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4788 u12 12) u76 76),(R Z7520 u116 116),(R Z492 u76 76)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5209,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5740,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3456,Z6795,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4860 u12 12) u76 76),(R Z7716 u116 116),(R u65 Z840 65)⟩,⟨Z1734,(R Z5348 u117 117),Z1734,Z1734⟩,⟨Z2613,Z5964,Z2613,Z2613⟩,⟨Z3656,(R Z6899 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u87 Z1050 87),(R Z4965 u127 127),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨(R Z1868 u116 116),Z5464,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2839,Z6284,Z2839,Z2839⟩,⟨Z3866,(R Z7066 u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4045 u12 12) u76 76) u127 127),Z7098,(R u1 Z16 1)⟩,⟨Z1109,(R Z5011 u127 127),Z1109,Z1109⟩,⟨(R (R Z1949 u46 46) u54 54),Z5510,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),Z6404,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4739 u12 12) u76 76),Z7373,(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1339 u94 94),(R (R Z5134 u84 84) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2198,Z5650,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6717,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z623,(R (R Z4811 u12 12) u76 76),Z7584,Z623⟩,⟨Z1563,Z5256,Z1563,Z1563⟩,⟨Z2401,(R Z5783 u117 117),Z2401,Z2401⟩,⟨Z3522,Z6829,Z3522,Z3522⟩⟩,⟨⟨Z909,(R (R Z4889 u12 12) u76 76),(R Z7768 u116 116),Z909⟩,⟨Z1762,(R Z5381 u127 127),Z1762,Z1762⟩,⟨Z2665,(R Z6044 u80 80),Z2665,Z2665⟩,⟨Z3732,(R Z6942 u80 80),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4211,(R Z7150 u116 116),(R u1 Z41 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5055 u127 127),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z1975,Z5548,Z1975,Z1975⟩,⟨(R u121 Z2963 121),Z6468,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4756 u12 12) u76 76) u84 84),(R Z7444 u80 80),(R u1 Z392 1)⟩,⟨Z1375,(R Z5163 u84 84),Z1375,Z1375⟩,⟨Z2238,(R Z5686 u127 127),Z2238,Z2238⟩,⟨Z3355,Z6742,Z3355,Z3355⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4829 u12 12) u76 76),Z7615,(R (R Z675 u30 30) u46 46)⟩,⟨(R u64 Z1625 64),Z5283,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2507,(R Z5815 u127 127),Z2507,Z2507⟩,⟨Z3569,(R Z6854 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z4905 u84 84),(R Z7817 u116 116),(R (R Z967 u67 67) u84 84)⟩,⟨Z1805,(R Z5416 u127 127),Z1805,Z1805⟩,⟨Z2682,Z6124,Z2682,Z2682⟩,⟨Z3786,Z6989,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4415,(R (R Z7200 u80 80) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u87 Z1210 87),(R Z5080 u84 84),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u57 Z2095 57),Z5587,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),(R Z6564 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z472,(R (R Z4774 u12 12) u76 76),Z7497,Z472⟩,⟨Z1401,(R (R Z5186 u84 84) u127 127),Z1401,Z1401⟩,⟨(R u112 Z2273 112),Z5708,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3415,Z6771,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4847 u12 12) u76 76),(R Z7665 u116 116),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R Z5311 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2584 u58 58),(R Z5861 u127 127),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3620,(R Z6886 u80 80),Z3620,Z3620⟩⟩,⟨⟨Z987,(R Z4933 u117 117),Z987,Z987⟩,⟨Z1838,Z5438,Z1838,Z1838⟩,⟨(R u126 Z2815 126),Z6232,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3830,Z7043,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4679 u117 117),Z7275,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5113 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5617,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3121 u116 116),Z6644,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4794 u12 12) u76 76),Z7527,(R Z517 u12 12)⟩,⟨Z1461,Z5220,Z1461,Z1461⟩,⟨Z2339,Z5745,Z2339,Z2339⟩,⟨Z3471,Z6799,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4865 u12 12) u76 76),Z7734,(R u65 Z851 65)⟩,⟨Z1741,Z5353,Z1741,Z1741⟩,⟨Z2632,Z5980,Z2632,Z2632⟩,⟨Z3671,Z6918,Z3671,Z3671⟩⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z4971,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1879,(R Z5472 u127 127),Z1879,Z1879⟩,⟨(R Z2850 u23 23),(R Z6300 u80 80),(R Z2850 u23 23),(R Z2850 u23 23)⟩,⟨Z3886,(R Z7073 u80 80),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4111,(R Z7105 u116 116),(R u65 Z22 65)⟩,⟨Z1118,Z5019,Z1118,Z1118⟩,⟨(R u104 Z1953 104),Z5515,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2951 121),Z6416,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4743 u12 12) u76 76),Z7387,(R u7 Z306 7)⟩,⟨Z1352,(R Z5138 u84 84),Z1352,Z1352⟩,⟨Z2219,Z5658,Z2219,Z2219⟩,⟨Z3317,Z6721,Z3317,Z3317⟩⟩,⟨⟨Z635,(R (R Z4816 u12 12) u76 76),Z7590,Z635⟩,⟨(R Z1578 u23 23),Z5265,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2418,(R Z5787 u127 127),Z2418,Z2418⟩,⟨Z3531,Z6835,Z3531,Z3531⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z4893 u12 12) u76 76) u127 127),Z7778,(R Z913 u84 84)⟩,⟨Z1768,(R Z5393 u117 117),Z1768,Z1768⟩,⟨Z2670,Z6060,Z2670,Z2670⟩,⟨Z3739,Z6953,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4247,(R Z7156 u116 116),(R u65 Z63 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5062 u84 84),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u7 Z1995 7),(R Z5562 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6488 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4760 u12 12) u76 76) u84 84),(R (R Z7451 u80 80) u116 116),(R u65 Z421 65)⟩,⟨Z1387,(R (R Z5168 u84 84) u117 117),Z1387,Z1387⟩,⟨Z2242,Z5696,Z2242,Z2242⟩,⟨Z3373,Z6750,Z3373,Z3373⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z4834 u12 12) u76 76) u117 117),(R Z7628 u116 116),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5298,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2535 121),Z5829,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,Z6865,Z3575,Z3575⟩⟩,⟨⟨Z974,(R Z4912 u84 84),(R Z7828 u116 116),Z974⟩,⟨(R (R Z1816 u67 67) u103 103),Z5422,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2686,Z6148,Z2686,Z2686⟩,⟨Z3800,Z6995,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4503,Z7216,(R Z162 u12 12)⟩,⟨(R (R Z1234 u72 72) u84 84),(R (R Z5087 u84 84) u127 127),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u121 Z2119 121),Z5596,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),Z6580,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z484,(R (R Z4779 u12 12) u76 76),Z7506,Z484⟩,⟨Z1409,(R Z5190 u84 84),Z1409,Z1409⟩,⟨(R u112 Z2280 112),(R Z5716 u127 127),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3425,(R Z6779 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z4851 u12 12) u76 76),(R Z7685 u116 116),(R (R Z780 u12 12) u48 48)⟩,⟨(R u65 Z1704 65),Z5319,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2593,Z5866,Z2593,Z2593⟩,⟨Z3637,Z6890,Z3637,Z3637⟩⟩,⟨⟨Z992,Z4942,Z992,Z992⟩,⟨Z1846,Z5444,Z1846,Z1846⟩,⟨Z2825,Z6248,Z2825,Z2825⟩,⟨Z3840,(R Z7051 u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z259,(R Z4707 u127 127),(R Z7294 u80 80),Z259⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5119 u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2171,(R Z5628 u117 117),Z2171,Z2171⟩,⟨(R u126 Z3197 126),Z6664,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z4798 u12 12) u76 76) u127 127),(R Z7537 u116 116),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5227,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2346,(R Z5752 u127 127),Z2346,Z2346⟩,⟨Z3498,Z6805,Z3498,Z3498⟩⟩,⟨⟨Z859,(R (R Z4870 u12 12) u76 76),Z7741,Z859⟩,⟨Z1749,(R Z5362 u127 127),Z1749,Z1749⟩,⟨Z2651,Z5996,Z2651,Z2651⟩,⟨Z3679,Z6923,Z3679,Z3679⟩⟩,⟨⟨Z1082,Z4979,Z1082,Z1082⟩,⟨Z1894,(R Z5480 u127 127),Z1894,Z1894⟩,⟨(R u64 Z2883 64),(R Z6324 u80 80),(R u64 Z2883 64),(R u64 Z2883 64)⟩,⟨(R (R Z3991 u12 12) u76 76),(R (R Z7080 u80 80) u116 116),(R (R Z3991 u12 12) u76 76),(R (R Z3991 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4019 u12 12) u76 76),Z7088,(R u1 Z6 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4990 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5498 u127 127),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u104 Z2920 104),Z6356,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z271,(R Z4727 u127 127),(R Z7303 u80 80),Z271⟩,⟨Z1316,(R (R Z5126 u84 84) u127 127),Z1316,Z1316⟩,⟨Z2185,Z5641,Z2185,Z2185⟩,⟨(R u64 Z3219 64),(R Z6704 u116 116),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z599,(R (R Z4803 u12 12) u76 76),(R Z7562 u116 116),Z599⟩,⟨(R Z1496 u94 94),Z5244,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2384 126),Z5766,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3506,Z6812,Z3506,Z3506⟩⟩,⟨⟨Z882,(R (R (R Z4875 u12 12) u76 76) u127 127),Z7750,Z882⟩,⟨Z1755,(R Z5372 u127 127),Z1755,Z1755⟩,⟨Z2658,Z6020,Z2658,Z2658⟩,⟨Z3713,Z6931,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4147 u84 84),Z7130,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1127 u94 94),Z5045,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z1961 104),Z5527,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2956 121),Z6440,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4749 u12 12) u76 76),(R (R Z7409 u80 80) u116 116),(R u7 Z336 7)⟩,⟨Z1365,(R Z5148 u84 84),Z1365,Z1365⟩,⟨Z2225,Z5664,Z2225,Z2225⟩,⟨Z3323,(R Z6733 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z650 u69 69),(R (R (R Z4822 u12 12) u76 76) u117 117),Z7596,(R Z650 u69 69)⟩,⟨(R u87 Z1590 87),Z5271,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2427,(R Z5795 u127 127),Z2427,Z2427⟩,⟨Z3547,Z6841,Z3547,Z3547⟩⟩,⟨⟨Z926,(R (R (R Z4898 u12 12) u76 76) u117 117),(R Z7792 u116 116),Z926⟩,⟨Z1788,Z5406,Z1788,Z1788⟩,⟨Z2675,Z6092,Z2675,Z2675⟩,⟨Z3775,Z6965,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4303,(R Z7170 u116 116),(R u65 Z68 65)⟩,⟨Z1197,(R Z5068 u84 84),Z1197,Z1197⟩,⟨(R u112 (R u104 Z2070 104) 112),Z5578,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u57 Z3021 57),Z6512,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4766 u12 12) u76 76) u84 84),(R (R Z7472 u80 80) u116 116),(R u65 Z430 65)⟩,⟨Z1392,(R (R Z5179 u84 84) u117 117),Z1392,Z1392⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z5701 u127 127),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3384,Z6758,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4839 u12 12) u76 76),Z7639,(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z5304,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2556 u117 117),(R Z5836 u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3594,(R Z6872 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z979,(R (R Z4920 u84 84) u127 127),(R Z7840 u116 116),Z979⟩,⟨Z1822,(R Z5430 u127 127),Z1822,Z1822⟩,⟨(R (R Z2740 u54 54) u61 61),Z6184,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3808,(R Z7020 u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z4551 u127 127),Z7248,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u121 Z1265 121),(R Z5100 u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),Z5606,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3088 64),Z6604,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4784 u12 12) u76 76),Z7515,(R Z489 u76 76)⟩,⟨Z1433,Z5206,Z1433,Z1433⟩,⟨Z2310,(R Z5731 u127 127),Z2310,Z2310⟩,⟨Z3446,(R (R Z6791 u80 80) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4857 u12 12) u76 76),(R Z7703 u116 116),(R u1 Z814 1)⟩,⟨Z1724,Z5340,Z1724,Z1724⟩,⟨(R Z2610 u116 116),(R Z5872 u127 127),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3649,Z6895,Z3649,Z3649⟩⟩,⟨⟨(R Z1046 u23 23),Z4952,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u104 Z1857 104),Z5461,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2831,Z6268,Z2831,Z2831⟩,⟨Z3861,Z7060,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4035 u12 12) u76 76) u117 117),(R Z7093 u116 116),(R u1 Z13 1)⟩,⟨Z1105,Z5003,Z1105,Z1105⟩,⟨Z1931,(R Z5507 u127 127),Z1931,Z1931⟩,⟨(R u57 Z2941 57),Z6380,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4736 u12 12) u76 76),Z7324,(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1336 u94 94),(R Z5130 u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2189,(R Z5647 u117 117),Z2189,Z2189⟩,⟨(R Z3237 u61 61),Z6714,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z615,(R (R Z4808 u12 12) u76 76),Z7578,Z615⟩,⟨Z1554,Z5252,Z1554,Z1554⟩,⟨(R u126 Z2391 126),(R Z5778 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,Z6818,Z3517,Z3517⟩⟩,⟨⟨Z899,(R (R Z4880 u12 12) u76 76),(R Z7757 u116 116),Z899⟩,⟨Z1759,(R Z5378 u117 117),Z1759,Z1759⟩,⟨(R Z2662 u116 116),Z6032,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3725,(R Z6937 u80 80),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4183 u84 84),Z7146,(R u1 Z38 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5052 u117 117),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u104 Z1966 104),(R Z5538 u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2960 121),Z6456,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R Z7421 u80 80) u116 116),(R u7 Z342 7)⟩,⟨Z1372,(R Z5157 u84 84),Z1372,Z1372⟩,⟨Z2233,(R Z5671 u127 127),Z2233,Z2233⟩,⟨Z3351,Z6738,Z3351,Z3351⟩⟩,⟨⟨Z654,(R (R Z4826 u12 12) u76 76),(R Z7610 u116 116),Z654⟩,⟨Z1614,(R Z5276 u127 127),Z1614,Z1614⟩,⟨(R u112 (R u104 Z2485 104) 112),(R Z5810 u127 127),(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3564,Z6848,Z3564,Z3564⟩⟩,⟨⟨(R Z943 u23 23),(R (R (R Z4902 u12 12) u76 76) u127 127),(R Z7806 u116 116),(R Z943 u23 23)⟩,⟨Z1793,(R Z5413 u117 117),Z1793,Z1793⟩,⟨Z2679,(R Z6112 u80 80),Z2679,Z2679⟩,⟨Z3782,(R Z6980 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z87,Z4363,Z7184,Z87⟩,⟨(R Z1205 u23 23),(R (R Z5072 u84 84) u127 127),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u57 Z2086 57),Z5584,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3031 57),Z6532,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z459,(R (R Z4771 u12 12) u76 76),Z7491,Z459⟩,⟨Z1396,(R (R Z5183 u84 84) u117 117),Z1396,Z1396⟩,⟨(R u112 Z2269 112),Z5705,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3390,Z6765,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4844 u12 12) u76 76),Z7654,(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R Z5308 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R Z5858 u117 117),Z2576,Z2576⟩,⟨Z3610,(R Z6883 u116 116),Z3610,Z3610⟩⟩,⟨⟨Z984,Z4926,(R Z7852 u116 116),Z984⟩,⟨Z1832,Z5434,Z1832,Z1832⟩,⟨(R u126 Z2809 126),Z6208,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3823,Z7037,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z4615,Z7258,(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u121 Z1274 121),(R Z5107 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5614,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6628,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z493,(R (R Z4789 u12 12) u76 76),Z7521,Z493⟩,⟨(R (R Z1445 u76 76) u84 84),Z5212,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5741,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3458,Z6796,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4862 u12 12) u76 76),(R Z7728 u116 116),(R u65 Z843 65)⟩,⟨Z1735,Z5350,Z1735,Z1735⟩,⟨Z2619,Z5968,Z2619,Z2619⟩,⟨Z3658,Z6900,Z3658,Z3658⟩⟩,⟨⟨(R u87 Z1051 87),Z4966,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1871,Z5465,Z1871,Z1871⟩,⟨Z2842,(R Z6288 u116 116),Z2842,Z2842⟩,⟨Z3868,(R Z7068 u80 80),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4047 u12 12) u76 76) u127 127),Z7100,(R u1 Z17 1)⟩,⟨Z1112,Z5012,Z1112,Z1112⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5511,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6408,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4740 u12 12) u76 76),(R Z7375 u116 116),(R Z298 u69 69)⟩,⟨(R Z1340 u94 94),(R Z5135 u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2207,(R Z5651 u127 127),Z2207,Z2207⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6718,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z625,(R (R (R Z4812 u12 12) u76 76) u127 127),(R Z7586 u116 116),Z625⟩,⟨Z1566,(R Z5257 u127 127),Z1566,Z1566⟩,⟨Z2413,(R Z5784 u117 117),Z2413,Z2413⟩,⟨Z3524,Z6830,Z3524,Z3524⟩⟩,⟨⟨Z910,(R (R (R Z4890 u12 12) u76 76) u117 117),Z7769,Z910⟩,⟨Z1763,Z5382,Z1763,Z1763⟩,⟨Z2667,Z6048,Z2667,Z2667⟩,⟨Z3733,Z6946,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4231,Z7152,(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5056 u127 127),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u7 Z1990 7),(R Z5550 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),Z6472,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4757 u12 12) u76 76) u84 84),(R Z7445 u80 80),(R u1 Z398 1)⟩,⟨Z1376,(R (R Z5164 u84 84) u127 127),Z1376,Z1376⟩,⟨Z2239,Z5693,Z2239,Z2239⟩,⟨Z3357,Z6745,Z3357,Z3357⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4830 u12 12) u76 76),(R Z7616 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨(R u64 Z1626 64),Z5287,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u57 Z2509 57),Z5825,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,Z6856,Z3570,Z3570⟩⟩,⟨⟨Z971,(R Z4909 u84 84),(R Z7821 u116 116),Z971⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5417 u127 127),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2683,Z6128,Z2683,Z2683⟩,⟨Z3789,(R Z6990 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4455 u117 117),Z7202,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u87 Z1212 87),(R Z5082 u84 84),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u121 Z2112 121),Z5590,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3046 121),Z6568,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z473,(R (R Z4775 u12 12) u76 76),(R Z7499 u116 116),Z473⟩,⟨Z1403,(R (R Z5187 u84 84) u117 117),Z1403,Z1403⟩,⟨(R u112 Z2274 112),Z5709,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3417,Z6772,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4848 u12 12) u76 76) u127 127),(R Z7671 u116 116),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),(R Z5312 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5862 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3632,Z6887,Z3632,Z3632⟩⟩,⟨⟨Z988,Z4935,Z988,Z988⟩,⟨(R Z1839 u40 40),(R Z5439 u117 117),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u126 Z2816 126),(R Z6236 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3833,Z7046,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4683,(R Z7276 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1280 121),(R (R Z5114 u84 84) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5621 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6648 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4795 u12 12) u76 76) u117 117),(R Z7529 u116 116),(R Z518 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5221 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2342,(R Z5748 u117 117),Z2342,Z2342⟩,⟨Z3472,Z6800,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4866 u12 12) u76 76),Z7735,(R u65 Z853 65)⟩,⟨Z1743,Z5355,Z1743,Z1743⟩,⟨Z2634,Z5984,Z2634,Z2634⟩,⟨Z3674,Z6919,Z3674,Z3674⟩⟩,⟨⟨Z1076,(R Z4975 u117 117),Z1076,Z1076⟩,⟨Z1885,Z5473,Z1885,Z1885⟩,⟨(R u87 Z2858 87),(R Z6304 u80 80),(R u87 Z2858 87),(R u87 Z2858 87)⟩,⟨(R (R Z3975 u12 12) u76 76),(R Z7074 u80 80),(R (R Z3975 u12 12) u76 76),(R (R Z3975 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4115,Z7121,(R u65 Z23 65)⟩,⟨Z1121,(R Z5020 u127 127),Z1121,Z1121⟩,⟨(R u104 Z1954 104),Z5516,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2952 121),Z6420,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4745 u12 12) u76 76),(R Z7393 u116 116),(R u7 Z308 7)⟩,⟨Z1358,(R Z5139 u84 84),Z1358,Z1358⟩,⟨Z2220,(R Z5659 u117 117),Z2220,Z2220⟩,⟨Z3318,Z6723,Z3318,Z3318⟩⟩,⟨⟨Z644,(R (R Z4817 u12 12) u76 76),Z7591,Z644⟩,⟨(R Z1579 u23 23),Z5266,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2420,(R Z5788 u127 127),Z2420,Z2420⟩,⟨Z3533,(R Z6837 u116 116),Z3533,Z3533⟩⟩,⟨⟨(R Z914 u84 84),(R (R (R Z4894 u12 12) u76 76) u117 117),Z7779,(R Z914 u84 84)⟩,⟨Z1770,Z5394,Z1770,Z1770⟩,⟨Z2671,Z6068,Z2671,Z2671⟩,⟨Z3750,Z6955,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4251 u127 127),Z7159,(R u65 Z64 65)⟩,⟨(R u87 Z1177 87),(R Z5063 u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u7 Z1996 7),(R Z5565 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6492,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z7461 u80 80),(R u65 Z422 65)⟩,⟨Z1388,(R Z5169 u84 84),Z1388,Z1388⟩,⟨Z2244,(R Z5697 u127 127),Z2244,Z2244⟩,⟨Z3375,Z6751,Z3375,Z3375⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4835 u12 12) u76 76),(R Z7630 u116 116),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5300,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2541 121),(R Z5831 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,Z6866,Z3579,Z3579⟩⟩,⟨⟨Z975,(R Z4913 u84 84),(R Z7830 u116 116),Z975⟩,⟨(R (R Z1817 u67 67) u103 103),Z5423,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2687,Z6168,Z2687,Z2687⟩,⟨Z3801,(R Z6999 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4531,Z7217,(R Z163 u12 12)⟩,⟨Z1235,(R Z5088 u84 84),Z1235,Z1235⟩,⟨(R u121 Z2121 121),(R Z5597 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3059 121),Z6588,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z485,(R (R (R Z4780 u12 12) u76 76) u117 117),Z7508,Z485⟩,⟨Z1412,(R (R Z5191 u84 84) u127 127),Z1412,Z1412⟩,⟨Z2282,Z5717,Z2282,Z2282⟩,⟨Z3427,(R Z6780 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z4853 u12 12) u76 76),Z7688,(R Z782 u48 48)⟩,⟨Z1706,Z5321,Z1706,Z1706⟩,⟨Z2596,(R Z5868 u127 127),Z2596,Z2596⟩,⟨Z3642,Z6891,Z3642,Z3642⟩⟩,⟨⟨Z994,Z4946,Z994,Z994⟩,⟨Z1848,Z5448,Z1848,Z1848⟩,⟨Z2826,Z6252,Z2826,Z2826⟩,⟨Z3841,Z7054,Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z267,(R Z4711 u117 117),(R Z7297 u80 80),Z267⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5121 u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2173,Z5629,Z2173,Z2173⟩,⟨(R u126 Z3198 126),(R Z6668 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R (R Z4799 u12 12) u76 76),Z7540,(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1485,(R Z5231 u117 117),Z1485,Z1485⟩,⟨Z2347,Z5753,Z2347,Z2347⟩,⟨Z3500,Z6807,Z3500,Z3500⟩⟩,⟨⟨Z864,(R (R Z4871 u12 12) u76 76),Z7744,Z864⟩,⟨Z1750,Z5363,Z1750,Z1750⟩,⟨Z2652,Z6000,Z2652,Z2652⟩,⟨Z3707,Z6924,Z3707,Z3707⟩⟩,⟨⟨Z1088,Z4980,Z1088,Z1088⟩,⟨Z1895,(R Z5484 u117 117),Z1895,Z1895⟩,⟨Z2885,(R Z6328 u80 80),Z2885,Z2885⟩,⟨(R (R Z3999 u12 12) u76 76),Z7082,(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4025 u12 12) u76 76),Z7089,(R u1 Z7 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4991,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5502 u127 127),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6368,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z291,(R Z4731 u127 127),(R (R Z7305 u80 80) u116 116),Z291⟩,⟨Z1317,(R Z5127 u84 84),Z1317,Z1317⟩,⟨Z2186,(R Z5642 u127 127),Z2186,Z2186⟩,⟨(R u64 Z3220 64),Z6708,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z605,(R (R Z4804 u12 12) u76 76),(R Z7566 u116 116),Z605⟩,⟨(R Z1498 u94 94),Z5245,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z5767 u127 127),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3509,Z6814,Z3509,Z3509⟩⟩,⟨⟨Z885,(R (R Z4877 u12 12) u76 76),(R Z7752 u116 116),Z885⟩,⟨Z1756,Z5373,Z1756,Z1756⟩,⟨Z2659,(R Z6024 u116 116),Z2659,Z2659⟩,⟨Z3715,(R Z6932 u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z35,(R Z4167 u84 84),Z7134,Z35⟩,⟨(R Z1128 u94 94),(R Z5046 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z1962 104),Z5529,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2957 121),(R Z6444 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4750 u12 12) u76 76) u127 127),(R Z7412 u80 80),(R u7 Z337 7)⟩,⟨Z1368,(R Z5149 u84 84),Z1368,Z1368⟩,⟨Z2226,Z5666,Z2226,Z2226⟩,⟨Z3324,Z6734,Z3324,Z3324⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z4823 u12 12) u76 76),Z7599,(R (R Z651 u69 69) u79 79)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5273 u117 117),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u112 Z2428 112),Z5804,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3548,Z6844,Z3548,Z3548⟩⟩,⟨⟨(R Z938 u23 23),(R (R (R Z4899 u12 12) u76 76) u117 117),(R Z7796 u116 116),(R Z938 u23 23)⟩,⟨Z1789,(R Z5407 u127 127),Z1789,Z1789⟩,⟨Z2676,Z6100,Z2676,Z2676⟩,⟨Z3776,(R Z6969 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4307,Z7177,(R u65 Z69 65)⟩,⟨Z1200,(R (R Z5069 u84 84) u117 117),Z1200,Z1200⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z5580 u127 127),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u57 Z3022 57),Z6520,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R (R Z7477 u80 80) u116 116),(R u65 Z431 65)⟩,⟨Z1393,(R Z5180 u84 84),Z1393,Z1393⟩,⟨(R (R Z2265 u12 12) u48 48),(R Z5702 u117 117),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨Z3385,Z6760,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4840 u12 12) u76 76),(R Z7641 u116 116),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z5305,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R Z5837 u127 127),Z2560,Z2560⟩,⟨Z3595,Z6878,Z3595,Z3595⟩⟩,⟨⟨Z980,Z4921,(R Z7842 u116 116),Z980⟩,⟨Z1826,Z5431,Z1826,Z1826⟩,⟨(R (R Z2741 u54 54) u61 61),Z6188,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3809,Z7024,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z4579,Z7253,(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u121 Z1268 121),(R (R Z5101 u84 84) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2131,(R Z5607 u127 127),Z2131,Z2131⟩,⟨Z3091,Z6608,Z3091,Z3091⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4786 u12 12) u76 76),Z7516,(R Z490 u76 76)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5207 u127 127),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5738,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3447,Z6793,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4858 u12 12) u76 76) u127 127),Z7708,(R u1 Z817 1)⟩,⟨Z1726,Z5341,Z1726,Z1726⟩,⟨Z2611,Z5956,Z2611,Z2611⟩,⟨Z3651,Z6897,Z3651,Z3651⟩⟩,⟨⟨(R Z1047 u23 23),Z4953,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1859,Z5462,Z1859,Z1859⟩,⟨Z2836,Z6272,Z2836,Z2836⟩,⟨Z3862,Z7061,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4037 u12 12) u76 76),Z7096,(R u1 Z14 1)⟩,⟨Z1106,Z5006,Z1106,Z1106⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5508 u127 127),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z6390,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4737 u12 12) u76 76),Z7325,(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1337 u94 94),(R Z5132 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2194,(R Z5648 u117 117),Z2194,Z2194⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6715,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z620,(R (R (R Z4809 u12 12) u76 76) u117 117),Z7581,Z620⟩,⟨Z1557,Z5253,Z1557,Z1557⟩,⟨(R u126 Z2393 126),Z5780,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3519,Z6823,Z3519,Z3519⟩⟩,⟨⟨Z907,(R (R Z4881 u12 12) u76 76),(R Z7764 u116 116),Z907⟩,⟨Z1760,Z5379,Z1760,Z1760⟩,⟨(R Z2663 u116 116),Z6036,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3727,(R Z6938 u80 80),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4187 u84 84) u127 127),Z7148,(R u1 Z39 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5053 u117 117) u127 127),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z1968,Z5540,Z1968,Z1968⟩,⟨(R u121 Z2961 121),Z6460,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,(R (R (R Z4754 u12 12) u76 76) u84 84),(R Z7428 u80 80),Z387⟩,⟨Z1373,(R Z5159 u84 84),Z1373,Z1373⟩,⟨Z2236,(R Z5683 u117 117),Z2236,Z2236⟩,⟨Z3352,Z6739,Z3352,Z3352⟩⟩,⟨⟨Z657,(R (R Z4827 u12 12) u76 76),Z7612,Z657⟩,⟨(R u64 Z1615 64),Z5277,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z5811 u117 117),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3566,Z6849,Z3566,Z3566⟩⟩,⟨⟨Z958,(R (R (R Z4903 u12 12) u76 76) u127 127),(R Z7813 u116 116),Z958⟩,⟨Z1794,(R (R Z5414 u117 117) u127 127),Z1794,Z1794⟩,⟨Z2680,Z6116,Z2680,Z2680⟩,⟨Z3783,Z6986,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4369,(R Z7186 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1206 u23 23),(R Z5073 u84 84),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u57 Z2089 57),(R Z5585 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),Z6544,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4772 u12 12) u76 76),Z7494,(R Z461 u12 12)⟩,⟨Z1398,(R Z5184 u84 84),Z1398,Z1398⟩,⟨Z2270,(R Z5706 u127 127),Z2270,Z2270⟩,⟨Z3412,Z6767,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4845 u12 12) u76 76) u117 117),(R Z7658 u116 116),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),(R (R Z5309 u117 117) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z5859 u117 117) u127 127),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3611,Z6884,Z3611,Z3611⟩⟩,⟨⟨Z985,Z4931,Z985,Z985⟩,⟨Z1833,Z5435,Z1833,Z1833⟩,⟨(R u126 Z2812 126),Z6212,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3824,(R Z7038 u80 80),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4639,Z7261,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u121 Z1276 121),(R Z5110 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5615,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6632,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4790 u12 12) u76 76),Z7522,(R Z514 u12 12)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5216,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2334,(R Z5742 u127 127),Z2334,Z2334⟩,⟨Z3469,Z6797,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4863 u12 12) u76 76),(R Z7732 u116 116),(R u65 Z845 65)⟩,⟨Z1736,(R Z5351 u127 127),Z1736,Z1736⟩,⟨Z2620,(R Z5972 u80 80),Z2620,Z2620⟩,⟨Z3661,Z6904,Z3661,Z3661⟩⟩,⟨⟨Z1054,Z4967,Z1054,Z1054⟩,⟨Z1873,Z5470,Z1873,Z1873⟩,⟨(R Z2848 u23 23),Z6292,(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨Z3875,(R Z7069 u80 80),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4069,Z7101,(R u1 Z18 1)⟩,⟨Z1114,Z5013,Z1114,Z1114⟩,⟨(R u104 Z1951 104),Z5512,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2949 121),Z6410,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4741 u12 12) u76 76),Z7379,(R u7 Z302 7)⟩,⟨Z1341,(R Z5136 u84 84),Z1341,Z1341⟩,⟨Z2210,(R Z5652 u127 127),Z2210,Z2210⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6719,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z631,(R (R Z4813 u12 12) u76 76),Z7588,Z631⟩,⟨(R Z1574 u23 23),Z5262,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2415,(R (R Z5785 u117 117) u127 127),Z2415,Z2415⟩,⟨Z3527,Z6832,Z3527,Z3527⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z4891 u12 12) u76 76),Z7772,(R Z911 u84 84)⟩,⟨Z1764,(R Z5386 u117 117),Z1764,Z1764⟩,⟨Z2668,Z6052,Z2668,Z2668⟩,⟨Z3737,Z6947,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4239 u117 117),Z7154,(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5058 u84 84),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u7 Z1992 7),(R Z5558 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6480,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4758 u12 12) u76 76) u84 84),(R Z7447 u80 80),(R u65 Z415 65)⟩,⟨Z1377,(R Z5166 u84 84),Z1377,Z1377⟩,⟨Z2240,(R Z5694 u117 117),Z2240,Z2240⟩,⟨Z3359,(R Z6746 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z683,(R (R Z4832 u12 12) u76 76),(R Z7621 u116 116),Z683⟩,⟨Z1637,Z5290,Z1637,Z1637⟩,⟨(R u57 Z2512 57),Z5826,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,Z6859,Z3572,Z3572⟩⟩,⟨⟨Z972,(R Z4910 u84 84),Z7822,Z972⟩,⟨(R (R Z1814 u67 67) u103 103),Z5419,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2684,Z6136,Z2684,Z2684⟩,⟨Z3792,Z6993,Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z141,(R Z4467 u127 127),Z7204,Z141⟩,⟨(R u87 Z1217 87),(R Z5083 u84 84),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R u121 Z2115 121),Z5592,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3047 121),Z6572,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z476,(R (R Z4776 u12 12) u76 76),Z7500,Z476⟩,⟨Z1405,(R (R Z5188 u84 84) u117 117),Z1405,Z1405⟩,⟨Z2276,(R Z5713 u117 117),Z2276,Z2276⟩,⟨Z3422,Z6775,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4849 u12 12) u76 76),(R Z7676 u116 116),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z5314,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5863 u117 117),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3633,Z6888,Z3633,Z3633⟩⟩,⟨⟨Z989,(R Z4936 u127 127),Z989,Z989⟩,⟨(R Z1844 u40 40),Z5441,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u126 Z2818 126),Z6240,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3835,Z7049,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4687,(R Z7281 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1282,(R Z5115 u84 84),Z1282,Z1282⟩,⟨Z2164,Z5623,Z2164,Z2164⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6652,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z519,(R (R Z4796 u12 12) u76 76),Z7530,Z519⟩,⟨(R (R Z1470 u30 30) u61 61),Z5222,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2344,(R (R Z5749 u117 117) u127 127),Z2344,Z2344⟩,⟨Z3473,Z6802,Z3473,Z3473⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4867 u12 12) u76 76) u127 127),Z7738,(R u65 Z854 65)⟩,⟨Z1744,Z5357,Z1744,Z1744⟩,⟨Z2635,Z5988,Z2635,Z2635⟩,⟨Z3675,Z6920,Z3675,Z3675⟩⟩,⟨⟨Z1077,Z4976,Z1077,Z1077⟩,⟨Z1888,Z5478,Z1888,Z1888⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6308 u80 80),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z7075 u80 80),(R (R (R Z3979 u12 12) u76 76) u84 84),(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4123 u84 84),(R Z7126 u116 116),(R u65 Z31 65)⟩,⟨(R Z1123 u94 94),Z5021,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1956,(R Z5517 u117 117),Z1956,Z1956⟩,⟨(R u121 Z2953 121),Z6424,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4746 u12 12) u76 76),(R Z7398 u80 80),(R u7 Z315 7)⟩,⟨Z1359,(R Z5142 u84 84),Z1359,Z1359⟩,⟨Z2222,Z5661,Z2222,Z2222⟩,⟨Z3319,(R Z6729 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z4818 u12 12) u76 76),Z7593,(R (R Z646 u69 69) u79 79)⟩,⟨Z1580,(R Z5267 u127 127),Z1580,Z1580⟩,⟨(R Z2423 u48 48),Z5790,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3534,Z6838,Z3534,Z3534⟩⟩,⟨⟨Z915,(R (R Z4895 u12 12) u76 76),(R Z7780 u116 116),Z915⟩,⟨Z1771,Z5395,Z1771,Z1771⟩,⟨Z2672,Z6076,Z2672,Z2672⟩,⟨Z3754,(R Z6957 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4271,(R Z7161 u116 116),(R u65 Z65 65)⟩,⟨Z1182,(R Z5064 u84 84),Z1182,Z1182⟩,⟨(R u7 Z1997 7),Z5575,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,Z6500,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z7464 u80 80),(R u65 Z424 65)⟩,⟨Z1389,(R Z5170 u84 84),Z1389,Z1389⟩,⟨Z2245,(R Z5698 u117 117),Z2245,Z2245⟩,⟨Z3376,Z6753,Z3376,Z3376⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4836 u12 12) u76 76),Z7631,(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5301,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2542 121),(R Z5832 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,(R Z6867 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z976,(R Z4915 u84 84),Z7831,Z976⟩,⟨Z1818,Z5425,Z1818,Z1818⟩,⟨Z2689,Z6172,Z2689,Z2689⟩,⟨Z3803,Z7003,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z164,(R Z4539 u117 117),Z7220,Z164⟩,⟨(R u57 Z1239 57),(R Z5089 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z5599,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),Z6592,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z486,(R (R Z4781 u12 12) u76 76),(R Z7510 u116 116),Z486⟩,⟨Z1421,(R (R Z5192 u84 84) u127 127),Z1421,Z1421⟩,⟨(R u112 Z2285 112),Z5719,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3428,(R Z6782 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z4854 u12 12) u76 76),Z7691,(R (R Z783 u12 12) u48 48)⟩,⟨Z1712,Z5324,Z1712,Z1712⟩,⟨Z2605,(R Z5869 u117 117),Z2605,Z2605⟩,⟨Z3644,Z6892,Z3644,Z3644⟩⟩,⟨⟨Z1023,Z4947,Z1023,Z1023⟩,⟨(R u104 Z1849 104),(R Z5453 u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2827,Z6256,Z2827,Z2827⟩,⟨Z3854,Z7055,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z268,(R Z4715 u117 117),(R Z7298 u80 80),Z268⟩,⟨(R Z1312 u58 58),(R Z5122 u84 84),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2177,Z5630,Z2177,Z2177⟩,⟨(R u126 Z3204 126),Z6672,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4800 u12 12) u76 76),Z7542,(R (R Z543 u67 67) u76 76)⟩,⟨Z1487,(R Z5234 u127 127),Z1487,Z1487⟩,⟨(R u126 (R u112 Z2377 112) 126),Z5759,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3501,Z6808,Z3501,Z3501⟩⟩,⟨⟨Z875,(R (R (R Z4872 u12 12) u76 76) u117 117),Z7745,Z875⟩,⟨Z1752,Z5367,Z1752,Z1752⟩,⟨Z2655,Z6004,Z2655,Z2655⟩,⟨Z3708,Z6925,Z3708,Z3708⟩⟩,⟨⟨(R Z1097 u30 30),Z4983,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1897,Z5486,Z1897,Z1897⟩,⟨(R u64 Z2887 64),(R Z6340 u80 80),(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨(R (R Z4003 u12 12) u76 76),Z7084,(R (R Z4003 u12 12) u76 76),(R (R Z4003 u12 12) u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37618 ok37618)
