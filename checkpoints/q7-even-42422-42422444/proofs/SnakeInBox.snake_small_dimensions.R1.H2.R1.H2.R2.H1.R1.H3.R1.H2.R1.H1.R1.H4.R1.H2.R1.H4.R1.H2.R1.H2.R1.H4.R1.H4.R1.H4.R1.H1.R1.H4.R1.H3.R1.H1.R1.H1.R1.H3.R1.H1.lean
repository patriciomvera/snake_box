import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s32116 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109960223064088) (lf 104458302767152) (lf 155653)) (node (lf 15637880969) (lf 837768494790950964) (lf 15637880969) (lf 15637880969)) (node (lf 129207314768067) (lf 1103473178908606496) (lf 129207314768067) (lf 129207314768067)) (node (lf 9224444022773874507946) (lf 765688905688498188) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1207006484530044932) (lf 1035937874786959432) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 12550856883) (lf 900822188109135930) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 134705744511024) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 6789149498030877360148) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 98964502642712) (lf 1237015) (lf 1237015)) (node (lf 105565532897460) (lf 963886876543598676) (lf 105565532897460) (lf 105565532897460)) (node (lf 14832853197) (lf 7010438362724686807048) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 6789167513528898502678) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 837755300114546716) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 1130493675550572552) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132933) (lf 8191237149027105013768) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260753) (lf 8781532972581023940640) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597579) (lf 774704907143184412) (lf 1071957873766481976) (lf 1597579)) (node (lf 837764100167843978) (lf 981883682330198068) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323595) (lf 1130514568150859812) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040935654) (lf 7674728317161321299980) (lf 16040935654) (lf 16040935654))) (node (node (lf 1695889) (lf 1035945571099918422) (lf 1695889) (lf 1695889)) (node (lf 103916265447573) (lf 981890280339488832) (lf 103916265447573) (lf 103916265447573)) (node (lf 186922681532436) (lf 134703328313412) (lf 186922681532436) (lf 186922681532436)) (node (lf 2007261) (lf 1044916484390125588) (lf 2007261) (lf 2007261))) (node (node (lf 31338296188951) (lf 109958679560216) (lf 31338296188951) (lf 31338296188951)) (node (lf 9224227823600260169882) (lf 981902374564741206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025195735) (lf 6125039683181291503624) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326241) (lf 8191237156723686408214) (lf 3326241) (lf 3326241))) (node (node (lf 2617548835) (lf 981870488727535644) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 1103503963624030216) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798918) (lf 6272559594774731063308) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473755) (lf 882795691616272420) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9463472261) (lf 981879286095626284) (lf 7674755369545411149892) (lf 9463472261)) (node (lf 103915460010125) (lf 98964503134260) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 1130517866820010022) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 8191029990041315360788) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 126452897874022) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 981894677983346760) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967038163) (lf 5903588682303826657288) (lf 14967038163) (lf 14967038163)) (node (lf 991297) (lf 909808493555925012) (lf 991297) (lf 991297))) (node (node (lf 120409073885339) (lf 117655797940248) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823216705591) (lf 1035947768579670106) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321377) (lf 7231871349203642138632) (lf 15101321377) (lf 15101321377)) (node (lf 3506487) (lf 8560027925209495666714) (lf 3506487) (lf 3506487))) (node (node (lf 11611185315) (lf 819749697698054188) (lf 11611185315) (lf 11611185315)) (node (lf 57729259987013) (lf 1103472078591655956) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498697) (lf 6789077436038792790028) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309929) (lf 8191183122324250886182) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1188989885655097348) (lf 918834388870463542) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 909351) (lf 963870384271835190) (lf 909351) (lf 909351)) (node (lf 1513271053890756684) (lf 1103509463463952426) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 2056371) (lf 6272613642368306118676) (lf 2056371) (lf 2056371))) (node (node (lf 83418980732527781374738436) (lf 1008892084880637976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 963882477960216652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 666607514862911496) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 7010483406417541988374) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397517) (lf 8456634392) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115624304800) (lf 125352782200932) (lf 106115624304800) (lf 106115624304800)) (node (lf 15504007363) (lf 936823494652854280) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 747685503771656224) (lf 3293511) (lf 3293511))) (node (node (lf 6912663591) (lf 963864886311043116) (lf 6912663591) (lf 6912663591)) (node (lf 14027399305) (lf 1103512760522489876) (lf 14027399305) (lf 14027399305)) (node (lf 61030076604459) (lf 6272613637970259607564) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473785) (lf 7453313361573549899818) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548899) (lf 117656804573208) (lf 114354578571312) (lf 548899)) (node (lf 1044936279761125512) (lf 900818889574252596) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8634058123378647646346) (lf 1103509462792863776) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906676941) (lf 828739301008605196) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479126669) (lf 109960491941960) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550824083) (lf 963872582892437562) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 1103489673193881656) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 8560036929110215540756) (lf 16577650871) (lf 16577650871))) (node (node (lf 1252047977019793426) (lf 1053942375476805656) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 1414164371814629402) (lf 8486529211176512684116) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101304989) (lf 7674521149379438624776) (lf 15101304989) (lf 15101304989)) (node (lf 3162395) (lf 82468070096918) (lf 3162395) (lf 3162395))) (node (node (lf 1297089473536073756) (lf 8043681221830785957916) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 97926681115943860034904068) (lf 134699301601288) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003074085041039229124) (lf 1044909887320539144) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391829) (lf 8560226086891635212320) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7158066364012550996100) (lf 837755301926486044) (lf 8191291218610912624696) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 1008905281033994292) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 112713566560397) (lf 1130496976098770982) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877774) (lf 8560226075896518934540) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 9731940489) (lf 117656804900950) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424759956) (lf 1053947873438023744) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832804037) (lf 134705073340486) (lf 14832804037) (lf 14832804037)) (node (lf 1810621) (lf 828743699994705940) (lf 1810621) (lf 1810621))) (node (node (lf 31337759285257) (lf 1053954470104891416) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685107357) (lf 1026938370301657174) (lf 12685107357) (lf 12685107357)) (node (lf 1008928926708973774) (lf 7231844327605877866504) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3457325) (lf 999881586957139990) (lf 3457325) (lf 3457325))) (node (node (lf 11476967587) (lf 1053928082765594652) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 1103512759717183496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777063) (lf 7231790286609372577804) (lf 131407277777063) (lf 131407277777063)) (node (lf 3318163) (lf 999889283538534436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 94567329038380) (lf 8560289157077627813956) (lf 10000375941)) (node (lf 1062944631225090188) (lf 837769593765707830) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040730831) (lf 1103512761730449446) (lf 16040730831) (lf 16040730831)) (node (lf 1666396739890462770) (lf 6125012668180596998164) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013723795) (lf 9060679792) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 1026930674257133640) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577650839) (lf 630578717843881992) (lf 16577650839) (lf 16577650839)) (node (lf 3162371) (lf 8560199058696801173524) (lf 3162371) (lf 3162371))) (node (node (lf 981886983818403978) (lf 119855223881752) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12886466746) (lf 119854821408858) (lf 12886466746) (lf 12886466746)) (node (lf 123709890896033) (lf 8191102041038283653128) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440955) (lf 6789167515727921758234) (lf 3440955) (lf 3440955))) (node (node (lf 125906229436579) (lf 837764096207568940) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259986953) (lf 1130496974890811412) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642341) (lf 8191029985643268849676) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457387) (lf 882796791127900198) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9731907717) (lf 1026920779927552054) (lf 9731907717) (lf 9731907717)) (node (lf 7583834161) (lf 1026920779055136822) (lf 7583834161) (lf 7583834161)) (node (lf 123709085573321) (lf 138001057775664) (lf 123709085573321) (lf 123709085573321)) (node (lf 9224480056518695862450) (lf 7231844334202947633172) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108525670547) (lf 85769960259608) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279136309) (lf 8486529206778466173004) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558297154224209946) (lf 666607516339306504) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326217) (lf 8560009908611962896406) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186389) (lf 8412490002516081475612) (lf 103914386186389) (lf 103914386186389)) (node (lf 4765294659) (lf 126451891175526) (lf 4765294659) (lf 4765294659)) (node (lf 8634112179769926238370) (lf 7231952413996934955016) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490121) (lf 7010591498306157215776) (lf 3490121) (lf 3490121))) (node (node (lf 15503646887) (lf 1026915281094344748) (lf 15503646887) (lf 15503646887)) (node (lf 58829979623499) (lf 1130496975025029142) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630361895557480490) (lf 7674566187574735667212) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3416479) (lf 8781478934883053535274) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 125353386082328) (lf 882806686732550200) (lf 1204357)) (node (lf 3020251171) (lf 918833288486420532) (lf 3020251171) (lf 3020251171)) (node (lf 44535388921869) (lf 1130496975964553252) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 7231952416195958210572) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 1053954472319729740) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387139475112869924) (lf 102263038017594) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430134419) (lf 1103496270263746616) (lf 14430134419) (lf 14430134419)) (node (lf 1693419988264484920) (lf 7010528441314304147476) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 100065692762246) (lf 864793387331960856) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015911276715) (lf 1035944470044786772) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 6051225685288554807304) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 7231952421693516349462) (lf 3440925) (lf 3440925))) (node (node (lf 123705863938193) (lf 918820093407363100) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311491) (lf 1103486371437723656) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041038983332) (lf 8560226073697495678984) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3539285) (lf 7010528450110397169700) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483101701) (lf 85771236081692) (lf 8781650079365475319864) (lf 2483101701)) (node (lf 24741897609229) (lf 1026919679543509044) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 1130504672680280102) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856716849) (lf 6124994653782087483412) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940553) (lf 123154362925152) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 105561572900928) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 1103503968053215306) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438225983) (lf 8781478922788425629716) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10330428900450345582600) (lf 1026937269984591896) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12685058221) (lf 1053959968602800214) (lf 12685058221) (lf 12685058221)) (node (lf 122610177982670) (lf 8191075019440519381000) (lf 122610177982670) (lf 122610177982670)) (node (lf 3375413) (lf 6272613645666841002010) (lf 3375413) (lf 3375413))) (node (node (lf 12013887651) (lf 85770363666460) (lf 12013887651) (lf 12013887651)) (node (lf 47833655337027) (lf 1103472078054785036) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870068535266394278) (lf 8191020978444014092300) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424613) (lf 7453250308979743342630) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221666949) (lf 954862086109429812) (lf 1044957166320730182) (lf 13221666949)) (node (lf 401451) (lf 864791192066850870) (lf 401451) (lf 401451)) (node (lf 1071978771065200842) (lf 1103483075184492586) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2007251) (lf 7010456383720266088468) (lf 2007251) (lf 2007251))) (node (node (lf 7748434236364146507923) (lf 9060728952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 1035937873511891016) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430150857) (lf 8190984947447971807240) (lf 14430150857) (lf 14430150857)) (node (lf 3227907) (lf 6051225692985136201750) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236565) (lf 125351842578456) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 1026943868799320160) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 7231889363602151653384) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 828746997589999642) (lf 3547567) (lf 3547567))) (node (node (lf 12148056197) (lf 900814490990870572) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874249) (lf 1130504671472320532) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040712) (lf 6125012663782550487052) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359091) (lf 1044926379994955814) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1155211) (lf 954865384912748602) (lf 1155211) (lf 1155211)) (node (lf 3691421747) (lf 1053942376819408950) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322191048) (lf 16442245168) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523817079) (lf 8560009907512451268628) (lf 8523817079) (lf 8523817079))) (node (node (lf 117110136348821) (lf 954857684640038936) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524816023605) (lf 1035940072535146572) (lf 66524816023605) (lf 66524816023605)) (node (lf 122610245001371) (lf 8559955857719852957704) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 6272640665065582018582) (lf 3260685) (lf 3260685))) (node (node (lf 121506840682637) (lf 774704906270769180) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161584323) (lf 128651317084266) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727339076) (lf 8191183105831576469512) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3375437) (lf 8191183119025716002848) (lf 3375437) (lf 3375437))) (node (node (lf 11208532105) (lf 1053936879261270060) (lf 11208532105) (lf 11208532105)) (node (lf 120410416455883) (lf 1103509462121775126) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962059) (lf 8560027917512914272268) (lf 131407411962059) (lf 131407411962059)) (node (lf 85771235328024) (lf 1071950177185087530) (lf 85771235328024) (lf 85771235328024))))) (node (node (node (node (lf 1335431) (lf 9060614168) (lf 8560172056890246201400) (lf 1335431)) (node (lf 10994736881380184383522) (lf 954862085505450036) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1495239061920104460) (lf 1130504672546062372) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7584211047) (lf 8560117989505461846028) (lf 7584211047) (lf 7584211047))) (node (node (lf 7527046286980976582794) (lf 116557561593940) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1387139475112755220) (lf 918839885153534016) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 46734814781461) (lf 1130534360702631992) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056429) (lf 855765297221992468) (lf 2056429) (lf 2056429))) (node (node (lf 18143619768341) (lf 105560632983576) (lf 18143619768341) (lf 18143619768341)) (node (lf 9224227824150620029098) (lf 116556689178708) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451415) (lf 6789095448238279049224) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178785) (lf 8781478923887937257494) (lf 3178785) (lf 3178785))) (node (node (lf 123156108116112) (lf 954848890963263516) (lf 123156108116112) (lf 123156108116112)) (node (lf 117111478853765) (lf 137997836664840) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273252903) (lf 5682263784414951669772) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490135) (lf 909817289648767012) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 954857688062918700) (lf 909834881834991684) (lf 4630618117)) (node (lf 103915460059301) (lf 1053941276368257076) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132676) (lf 134701315047462) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7583965233) (lf 7010438369321756573716) (lf 7583965233) (lf 7583965233))) (node (node (lf 1543675923) (lf 1035953267681312868) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 918844283602698312) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248672326) (lf 1103509466953613406) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1040481) (lf 8191210134026410508308) (lf 1040481) (lf 1040481))) (node (node (lf 1270064574820999186) (lf 981902372551442456) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 35738356244535) (lf 8412724223781565628506) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510223393) (lf 738665108900970504) (lf 6510223393) (lf 6510223393)) (node (lf 3506485) (lf 720660607472500762) (lf 3506485) (lf 3506485))) (node (node (lf 29140078338083) (lf 810742498443296812) (lf 29140078338083) (lf 29140078338083)) (node (lf 1468229559387750471) (lf 1103483073171226636) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1108016365720846502) (lf 6051207673089068548108) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359079) (lf 7231952430489609371686) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1237127) (lf 98965375549492) (lf 1237127) (lf 1237127)) (node (lf 352295) (lf 918834387998048310) (lf 352295) (lf 352295)) (node (lf 62128917192781) (lf 1130514568553513002) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023635) (lf 8191048004439824875540) (lf 2023635) (lf 2023635))) (node (node (lf 46731190542357) (lf 819740897712504856) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 109959216758856) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15034138836) (lf 5903624711100845686792) (lf 15034138836) (lf 15034138836)) (node (lf 3449251) (lf 6789095455934860443670) (lf 3449251) (lf 3449251))) (node (node (lf 1279039888305635348) (lf 126451891093528) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691389089) (lf 1035953266137808996) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772459235) (lf 828737101985349640) (lf 15772459235) (lf 15772459235)) (node (lf 3162439) (lf 7674674281662374150170) (lf 3162439) (lf 3162439))) (node (node (lf 125906229436549) (lf 918828889500385324) (lf 125906229436549) (lf 125906229436549)) (node (lf 15638012101) (lf 1103496267847827476) (lf 15638012101) (lf 15638012101)) (node (lf 15638257865) (lf 7010456379322219577356) (lf 15638257865) (lf 15638257865)) (node (lf 3252619) (lf 93463186374698) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155085) (lf 102263910432826) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 8633941019886220738618) (lf 12282405043) (lf 12282405043)) (node (lf 1008921229322158224) (lf 134704133701680) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800679) (lf 6789140490831622602772) (lf 8523800679) (lf 8523800679))) (node (node (lf 954862087519248530) (lf 1026919677798285336) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106115288719541) (lf 1053954471447314508) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224362949183415074970) (lf 6124994647185017716744) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227925) (lf 747680006213517334) (lf 3227925) (lf 3227925))) (node (node (lf 8117414157133615939732) (lf 810733702887145500) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1017928978064244931) (lf 1130485978969063432) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 128108474425541) (lf 7674701293364533772296) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490125) (lf 7453367399271520305184) (lf 3490125) (lf 3490125))) (node (node (lf 15637733513) (lf 8412535051706494795828) (lf 15637733513) (lf 15637733513)) (node (lf 129207314784459) (lf 134700509560858) (lf 129207314784459) (lf 129207314784459)) (node (lf 9224444023324234498250) (lf 747674508655378444) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 98965375057944) (lf 101159767834672) (lf 98965375057944) (lf 98965375057944)))))) (node (node (node (node (node (lf 286725) (lf 112159246352408) (lf 107756837699632) (lf 286725)) (node (lf 101166211170440) (lf 864790092018352180) (lf 101166211170440) (lf 101166211170440)) (node (lf 8043708269824413548682) (lf 1130496975696117792) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726117) (lf 6789167508031340363788) (lf 15906726117) (lf 15906726117))) (node (node (lf 1207006484530167821) (lf 109960491827272) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12282388643) (lf 918836586618650682) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 138004279394352) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 7010510426915794632724) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830433718291) (lf 837769590141796376) (lf 47830433718291) (lf 47830433718291)) (node (lf 1531963) (lf 981901275053113428) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 7231799291609604079624) (lf 14832853149) (lf 14832853149)) (node (lf 3326231) (lf 7453250300183650320406) (lf 3326231) (lf 3326231))) (node (node (lf 53328528777241) (lf 7379562406379015110684) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042086981) (lf 1103473177297993736) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132901) (lf 8560172030501967134728) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293521) (lf 936836688792567840) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1335443) (lf 810733703893778460) (lf 7674755362948341383224) (lf 1335443)) (node (lf 1053936882281627786) (lf 981883682867068980) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912724082829) (lf 1103496268921569316) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407344877774) (lf 8191237151226128269324) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1695883) (lf 117656804786262) (lf 1695883) (lf 1695883)) (node (lf 101716973625493) (lf 1008911877164236864) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916741) (lf 1103503967650562116) (lf 14295916741) (lf 14295916741)) (node (lf 2007229) (lf 1071938082557001748) (lf 2007229) (lf 2007229))) (node (node (lf 31337759301641) (lf 109959216431128) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559227) (lf 981902374967394390) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195727) (lf 720650710391455752) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227941) (lf 8560172038198548529174) (lf 3227941) (lf 3227941))) (node (node (lf 2885984291) (lf 1026906484464451612) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 1130525561388253192) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118798886) (lf 666609713886167052) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490139) (lf 7674728330355460833316) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000343173) (lf 1008900883859898412) (lf 8560199085085080240196) (lf 10000343173)) (node (lf 130303739076749) (lf 98964503199796) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 1103503965637296166) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 8559964871516177481748) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 126453166309478) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 1008916275747618888) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134423) (lf 6051162634893771505672) (lf 14430134423) (lf 14430134423)) (node (lf 925793) (lf 999880487445512212) (lf 925793) (lf 925793))) (node (node (lf 120409073868947) (lf 117656200593432) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341883) (lf 1035947769519194202) (lf 8523341883) (lf 8523341883)) (node (lf 123710025113761) (lf 747672309632122888) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178809) (lf 6272640667264605274138) (lf 3178809) (lf 3178809))) (node (node (lf 12148056227) (lf 819749698234925100) (lf 12148056227) (lf 12148056227)) (node (lf 40136939708425) (lf 1130493676355878932) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642343) (lf 7231799293808627335180) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342697) (lf 8560118003799113007142) (lf 3342697) (lf 3342697)))) (node (node (node (lf 145140366778372) (lf 981884783653765174) (lf 145140366778372) (lf 145140366778372)) (node (lf 909375) (lf 981884782378696758) (lf 909375) (lf 909375)) (node (lf 1513271053890756680) (lf 1103512761998884906) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1859795) (lf 720657307461222420) (lf 1859795) (lf 1859795))) (node (node (lf 83418980840614172431630340) (lf 1026906483658555416) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 963882478497087564) (lf 1515577) (lf 1515577)) (node (lf 52232909840411) (lf 6789068426640514777096) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 7231844335302459260950) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638235) (lf 8456699928) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115624272032) (lf 125352782266468) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007331) (lf 999873890375565320) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 7674593220167616217120) (lf 3342663) (lf 3342663))) (node (node (lf 1324114369164140578) (lf 963864886713696300) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 15638012041) (lf 1103472078725873686) (lf 15638012041) (lf 15638012041)) (node (lf 1630363545429098570) (lf 6789122472035066576908) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539321) (lf 7674674290458467172394) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1161964990027153412) (lf 119855827861528) (lf 127550328717360) (lf 1161964990027153412)) (node (lf 127555698213000) (lf 900818889976905780) (lf 127555698213000) (lf 127555698213000)) (node (lf 8634058124478159274122) (lf 1103473179177041956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906676909) (lf 855760899175481356) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049477) (lf 963882479503720524) (lf 95118293049477) (lf 95118293049477)) (node (lf 6863008549520194945170) (lf 1053944575440011322) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916691) (lf 134702523007032) (lf 14295916691) (lf 14295916691)) (node (lf 135805122822326) (lf 8781397857995132813332) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1252047979033067543) (lf 100063074762776) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1414162721943142426) (lf 1026937270790029396) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832804045) (lf 8191029983444245594120) (lf 14832804045) (lf 14832804045)) (node (lf 3195163) (lf 936831191234248726) (lf 3195163) (lf 3195163))) (node (node (lf 1297089473536073752) (lf 900805694897848348) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 112713432342723) (lf 137997836484616) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003074085041039229092) (lf 7674755336560062316552) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424597) (lf 6789149506826970382372) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1089541) (lf 954848891969896476) (lf 8560226100085774745656) (lf 1089541)) (node (lf 1417261) (lf 8486529193584326639668) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 134701314867238) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856913489) (lf 8781695091172493295628) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805715085) (lf 1008926172627337306) (lf 10805715085) (lf 10805715085)) (node (lf 9002839869819446395028) (lf 1053947873974894656) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832803989) (lf 134705744511046) (lf 14832803989) (lf 14832803989)) (node (lf 1126034063100707004) (lf 7453313349478921994260) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 31338296188937) (lf 112157702848536) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953559221) (lf 1026938371241181270) (lf 12953559221) (lf 12953559221)) (node (lf 123160269373654) (lf 720650711867850760) (lf 123160269373654) (lf 123160269373654)) (node (lf 3522861) (lf 1044917583901933590) (lf 3522861) (lf 3522861))) (node (node (lf 12013838499) (lf 1053928083168247836) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 1130534357481406472) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 666609715362562060) (lf 131407143526567) (lf 131407143526567)) (node (lf 3514795) (lf 8191264186018032074788) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 94567329103916) (lf 999913472794427462) (lf 11074117765)) (node (lf 1062952877763674252) (lf 837769594302578742) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14966972619) (lf 1130534359494672422) (lf 14966972619) (lf 14966972619)) (node (lf 2023669) (lf 6272586620770541846548) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 9329115248) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841255) (lf 1026930674659786824) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631447) (lf 6789032397843495747592) (lf 122609976631447) (lf 122609976631447)) (node (lf 3187075) (lf 8191291198819703324692) (lf 3187075) (lf 3187075))) (node (node (lf 8043618171440365453450) (lf 123152819290136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12886466742) (lf 119855224062042) (lf 12886466742) (lf 12886466742)) (node (lf 15101206689) (lf 8560036922513145774088) (lf 15101206689) (lf 15101206689)) (node (lf 3473723) (lf 7010528444612839030810) (lf 3473723) (lf 3473723))) (node (node (lf 12148121765) (lf 837764096744439852) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874309) (lf 134700106907668) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454227529) (lf 8781325796003048243212) (lf 62129454227529) (lf 62129454227529)) (node (lf 3285391) (lf 7674728331454972461094) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13490004101) (lf 1053942377691824182) (lf 13490004101) (lf 13490004101)) (node (lf 62126769446957) (lf 1035927978309894198) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556937) (lf 134702925594672) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007269) (lf 720657308937617428) (lf 2007269) (lf 2007269))) (node (node (lf 117110136283283) (lf 85770362912792) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524816023607) (lf 1026932872743518284) (lf 66524816023607) (lf 66524816023607)) (node (lf 1558295504352788506) (lf 7453151213295266594824) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178765) (lf 8781370837496880168982) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186381) (lf 8633850931400998748188) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033730115) (lf 126452293828710) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 828737102924939272) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 7231952427191074488352) (lf 3162443) (lf 3162443))) (node (node (lf 127005875298467) (lf 1035922480349102124) (lf 127005875298467) (lf 127005875298467)) (node (lf 1486237360156401730) (lf 134700241125398) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 131407546245323) (lf 6789140486433576091660) (lf 131407546245323) (lf 131407546245323)) (node (lf 3359103) (lf 7453340383171314171946) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335429) (lf 125353654517784) (lf 7453367412465659838520) (lf 1335429)) (node (lf 3959791659) (lf 8412670159695316156468) (lf 3959791659) (lf 3959791659)) (node (lf 42336231399437) (lf 134701180649508) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929895) (lf 828739301948194828) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6346382602072256233604) (lf 112159515082828) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1387139475112869908) (lf 102263038083130) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14698569923) (lf 1103509464403476536) (lf 14698569923) (lf 14698569923)) (node (lf 2056427) (lf 7453250299084138692628) (lf 2056427) (lf 2056427))) (node (node (lf 117657878806662) (lf 102262098051096) (lf 117657878806662) (lf 117657878806662)) (node (lf 105015911276699) (lf 1035944470581657684) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034775) (lf 6125012661583527231496) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473693) (lf 828744799506333718) (lf 3473693) (lf 3473693))) (node (node (lf 123708011454621) (lf 918820093944234012) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182403) (lf 1103489669972656136) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 8560289124092278980616) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 7453250307880231714852) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 85771236130844) (lf 8781695115361749106744) (lf 4630585349)) (node (lf 26941055082509) (lf 1035926877858742324) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 1103486373450989606) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584161873) (lf 6272568606372032331796) (lf 7584161873) (lf 7584161873))) (node (node (lf 14027071633) (lf 123154631360608) (lf 14027071633) (lf 14027071633)) (node (lf 34638441930775) (lf 105561572966464) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 1103509465611436106) (lf 1761367) (lf 1761367)) (node (lf 14093884494345342271550) (lf 855765297758978068) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1269787) (lf 116555749425176) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 117655798153302) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 8560009900915381501960) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 720660605996105754) (lf 3391797) (lf 3391797))) (node (node (lf 15235113123) (lf 7822230229749414133804) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 1103473177566429196) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071984270166999206) (lf 8559955859918876213260) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3457381) (lf 828753594659766310) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221798021) (lf 954862086377865268) (lf 8560289160376162697290) (lf 13221798021)) (node (lf 401447) (lf 900819989085880374) (lf 401447) (lf 401447)) (node (lf 1712209) (lf 1130504672948715562) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 693635711173345300) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 9329164408) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 1035937873914544200) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101255881) (lf 8559919828922833928200) (lf 15101255881) (lf 15101255881)) (node (lf 3285391) (lf 6125012669280108625942) (lf 3285391) (lf 3285391))) (node (node (lf 18143888236557) (lf 125352379449368) (lf 18143888236557) (lf 18143888236557)) (node (lf 35737953509409) (lf 123153356292192) (lf 35737953509409) (lf 35737953509409)) (node (lf 7181475939) (lf 7453250292487068925960) (lf 7181475939) (lf 7181475939)) (node (lf 3195205) (lf 882790193923751962) (lf 3195205) (lf 3195205))) (node (node (lf 15369412773) (lf 900814491527741484) (lf 15369412773) (lf 15369412773)) (node (lf 12101532530700077006856) (lf 1103486372243030036) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13282196222757368004680) (lf 6272586616372495335436) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424627) (lf 8191291208715307974694) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1269899) (lf 963872584167505978) (lf 1269899) (lf 1269899)) (node (lf 3959857203) (lf 100063612108854) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 16844898352) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147495) (lf 6125057704176870785044) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136283269) (lf 94565516541976) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279119897) (lf 1035940072937799756) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029675210) (lf 8781316786604770230280) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 747680004737122326) (lf 3293453) (lf 3293453))) (node (node (lf 103914386137229) (lf 6862999529118679597084) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235326147) (lf 128651317149802) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727339044) (lf 8560117987306438590472) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3391821) (lf 8560118000500578123808) (lf 3391821) (lf 3391821))) (node (node (lf 15637733541) (lf 94566053969964) (lf 15637733541) (lf 15637733541)) (node (lf 129206509478091) (lf 1130493676758532122) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411962027) (lf 6272640659568023879692) (lf 131407411962027) (lf 131407411962027)) (node (lf 94567060045848) (lf 8560226092389193351210) (lf 94567060045848) (lf 94567060045848))))) (node (node (node (node (lf 1597575) (lf 9060679704) (lf 936849882932101176) (lf 1597575)) (node (lf 102815948431523) (lf 963869283820683316) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495237412451287052) (lf 1103486373316771876) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438324327) (lf 8781478918390379118604) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7527046286980775231620) (lf 116557293224020) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103916265447603) (lf 954868682172563520) (lf 103916265447603) (lf 103916265447603)) (node (lf 186922681647172) (lf 1103496270666399806) (lf 186922681647172) (lf 186922681647172)) (node (lf 2056413) (lf 81368558469140) (lf 2056413) (lf 2056413))) (node (node (lf 13745439023113) (lf 105561572507672) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150620029082) (lf 116556689244244) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1576312652513886294) (lf 7010456377123196321800) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3211553) (lf 882787995034877974) (lf 3211553) (lf 3211553))) (node (node (lf 1008911880453062800) (lf 954848891365916700) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125907571875973) (lf 1103492968507588616) (lf 125907571875973) (lf 125907571875973)) (node (lf 56631493189671) (lf 5903624713299868942348) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359067) (lf 1044925280483147812) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483200005) (lf 954857688331354156) (lf 936856480001867844) (lf 2483200005)) (node (lf 95119232770189) (lf 1053941276905127988) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 137999849930790) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488242360368) (lf 675621312663830548) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1812111379) (lf 125353654616164) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 954873080219074632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856248672278) (lf 1103512766159634536) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1040449) (lf 8560145015501272629268) (lf 1040449) (lf 1040449))) (node (node (lf 1270064576834265106) (lf 1008923970718318616) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 69823350956091) (lf 1008926171352268890) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321437) (lf 6272640657369000624136) (lf 15101321437) (lf 15101321437)) (node (lf 3522869) (lf 7674566195271317061658) (lf 3522869) (lf 3522869))) (node (node (lf 55528894275619) (lf 810742498980167724) (lf 55528894275619) (lf 55528894275619)) (node (lf 1468229559387742274) (lf 1103496267310956556) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1908841) (lf 6124994649384040972300) (lf 1908841) (lf 1908841)) (node (lf 3457383) (lf 828753595599355942) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1368199) (lf 98965107179572) (lf 1368199) (lf 1368199)) (node (lf 516139) (lf 954863184614424630) (lf 516139) (lf 516139)) (node (lf 62128917192777) (lf 1103496269324222506) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023603) (lf 8559982885914686996500) (lf 2023603) (lf 2023603))) (node (node (lf 46732801155093) (lf 900805692213133336) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 109959619412040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14363033800) (lf 6051198663690790535176) (lf 14363033800) (lf 14363033800)) (node (lf 3482023) (lf 6125039690877872898070) (lf 3482023) (lf 3482023))) (node (node (lf 1279038238836817932) (lf 128650377510936) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557171361) (lf 1035953266674679908) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789635) (lf 882780298319101960) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 7674584212968361459744) (lf 3211591) (lf 3211591))) (node (node (lf 8412526040113556504708) (lf 918828890037256236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495625) (lf 1103503964429336596) (lf 13490495625) (lf 13490495625)) (node (lf 15638241481) (lf 693631313126834188) (lf 15638241481) (lf 15638241481)) (node (lf 3375481) (lf 999892582073237546) (lf 3375481) (lf 3375481)))) (node (node (node (lf 42334217805837) (lf 102263910498362) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550840499) (lf 864793391090106426) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229187940496) (lf 138002668585008) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523800663) (lf 8191093040436098662420) (lf 8523800663) (lf 8523800663))) (node (node (lf 954862087049461892) (lf 1053941275965161496) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416639157) (lf 112158240014412) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956382669815962) (lf 6272568599774962565128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162391) (lf 7674593214670058078230) (lf 3162391) (lf 3162391))) (node (node (lf 8117414157133615939724) (lf 810733703289798684) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 1130488177992351752) (lf 1613893) (lf 1613893)) (node (lf 128108474425509) (lf 882780298453483528) (lf 128108474425509) (lf 128108474425509)) (node (lf 3178833) (lf 7674728328156437577760) (lf 3178833) (lf 3178833))) (node (node (lf 12416491657) (lf 819754095744565300) (lf 12416491657) (lf 12416491657)) (node (lf 120410416439491) (lf 137999044444186) (lf 120410416439491) (lf 120410416439491)) (node (lf 9224444023324234498218) (lf 7674593209172499939340) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 100064886702104) (lf 936849882931986480) (lf 100064886702104) (lf 100064886702104)))))) (node (node (node (node (node (lf 548869) (lf 116557292929048) (lf 936856480001851440) (lf 548869)) (node (lf 127555698213028) (lf 864790092957876276) (lf 127555698213028) (lf 127555698213028)) (node (lf 8634004080183119200394) (lf 134700912214048) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726093) (lf 7010528436916257636364) (lf 15906726093) (lf 15906726093))) (node (node (lf 112709673787525) (lf 109960223457352) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282388627) (lf 954865383637680186) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 134706147213360) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 747678906701889556) (lf 16577781975) (lf 16577781975))) (node (node (lf 47832447000599) (lf 864791188308672536) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638576050203) (lf 1008922872280514644) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305045) (lf 675614715594063880) (lf 15101305045) (lf 15101305045)) (node (lf 3408153) (lf 828744798566744086) (lf 3408153) (lf 3408153))) (node (node (lf 1297071879269613592) (lf 7896071240443822080028) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 97926090784102505085681668) (lf 1130494775062216712) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474179749) (lf 8781532959386884407304) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342673) (lf 999887084515278880) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597587) (lf 810733704162213916) (lf 8191264197013148352568) (lf 1597587)) (node (lf 1053944578930204810) (lf 981883683269722164) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 121509793849541) (lf 1103509463061299236) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040935630) (lf 936825693676290060) (lf 16040935630) (lf 16040935630))) (node (node (lf 1695879) (lf 117656804851798) (lf 1695879) (lf 1695879)) (node (lf 103915996881045) (lf 1008911878103760960) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916693) (lf 1103509465208782916) (lf 14295916693) (lf 14295916693)) (node (lf 1941725) (lf 7010591491709087449108) (lf 1941725) (lf 1941725))) (node (node (lf 18143619751945) (lf 109959619084312) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685107381) (lf 8412724221582542372950) (lf 12685107381) (lf 12685107381)) (node (lf 123710025162959) (lf 6789122469836043321352) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260711) (lf 8781532967083465801750) (lf 3260711) (lf 3260711))) (node (node (lf 2886000675) (lf 1026906485403975708) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167502018) (lf 1103509461182251016) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407277777123) (lf 6789068428839538032652) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162463) (lf 8191237164420267802660) (lf 3162463) (lf 3162463)))) (node (node (node (lf 11074084997) (lf 1026915282100977708) (lf 8191291225207982391364) (lf 11074084997)) (node (lf 846771849111306380) (lf 8264979114614571089974) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448523) (lf 1130525563401519142) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 8781325800401094754324) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 128652189499498) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 8486529204579442917448) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577716439) (lf 6124949611188743929864) (lf 16577716439) (lf 16577716439)) (node (lf 925761) (lf 1044916484390305812) (lf 925761) (lf 925761))) (node (node (lf 837755303000948874) (lf 1008926169741606936) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691405495) (lf 1053962167089184858) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305041) (lf 7453232278088559411208) (lf 15101305041) (lf 15101305041)) (node (lf 3359035) (lf 6789149501329412243482) (lf 3359035) (lf 3359035))) (node (node (lf 15369281699) (lf 819749698637578284) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874311) (lf 1103473178103300116) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454243913) (lf 7453160222693544607756) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359083) (lf 8781478932684030279718) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1188989885655097348) (lf 1008906381149601846) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 4362477613) (lf 1008906379606097974) (lf 4362477613) (lf 4362477613)) (node (lf 12396716473473078755400) (lf 1130534359763107882) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1859763) (lf 6789122476433113088020) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840616371454885892) (lf 1035913683047514136) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953558581) (lf 963882478899740748) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558297154224275530) (lf 7010429355525432049672) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260681) (lf 7453205264187376533526) (lf 3260681) (lf 3260681))) (node (node (lf 121506840682651) (lf 6641602571436743295004) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115490054304) (lf 1053968764695822438) (lf 106115490054304) (lf 106115490054304)) (node (lf 15772442819) (lf 1044909887320358920) (lf 15772442819) (lf 15772442819)) (node (lf 3408201) (lf 882793492458635296) (lf 3408201) (lf 3408201))) (node (node (lf 12282290339) (lf 981879284820557868) (lf 12282290339) (lf 12282290339)) (node (lf 1044949476249731208) (lf 1130493676490096662) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1630363545429098538) (lf 7010483400919983849484) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3187075) (lf 8191183124523274141738) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 119856096296984) (lf 1044949469739221040) (lf 1106053)) (node (lf 127555698196616) (lf 918833287546896436) (lf 127555698196616) (lf 127555698196616)) (node (lf 1679437) (lf 1130494776941264932) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 1044912086343614476) (lf 15906480301) (lf 15906480301))) (node (node (lf 112710479093893) (lf 1008918476045942860) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 1053944575842664506) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 1103492971728814136) (lf 14698602707) (lf 14698602707)) (node (lf 8121147497) (lf 765693303735009300) (lf 8121147497) (lf 8121147497))) (node (node (lf 1252047979033059346) (lf 100063611633688) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 105016045559979) (lf 1026937271326900308) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832803997) (lf 8559964864919107715080) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 1071939182068629526) (lf 3277083) (lf 3277083))) (node (node (lf 10625756967207516209176) (lf 900805695434719260) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 125907571876035) (lf 1103483072902791176) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003056068993060733092) (lf 8560199052099731406856) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473749) (lf 747687702794911780) (lf 3473749) (lf 3473749)))) (node (node (node (lf 872488965) (lf 954848892238331932) (lf 8781587028970692018232) (lf 872488965)) (node (lf 26941055131685) (lf 1026919678603984948) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 137999849750566) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856913457) (lf 5682272796012252938260) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14026940557) (lf 119856096542810) (lf 14026940557) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 1053947874377547840) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295802005) (lf 134706147213382) (lf 14295802005) (lf 14295802005)) (node (lf 8523735135) (lf 7674674278363839266836) (lf 8523735135) (lf 8523735135))) (node (node (lf 10330428900450345598996) (lf 112158239719448) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953559213) (lf 1035945570093285462) (lf 12953559213) (lf 12953559213)) (node (lf 123160269373646) (lf 7453205256490795139080) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309873) (lf 7674755344256643710998) (lf 3309873) (lf 3309873))) (node (node (lf 15235063971) (lf 85769960947740) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 1103463281961631756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941351) (lf 7453151215494289850380) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375461) (lf 8191291207615796346916) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221601413) (lf 819754097556504628) (lf 1044949469739221062) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 8633941017687197483062) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714443) (lf 134701583302698) (lf 16040714443) (lf 16040714443)) (node (lf 2056437) (lf 693635709696950292) (lf 2056437) (lf 2056437))) (node (node (lf 12013756563) (lf 9060728944) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 8634112164368642523208) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108007568553951382) (lf 630578719320277000) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195139) (lf 8560226080294565445652) (lf 3195139) (lf 3195139))) (node (node (lf 981886983751221386) (lf 123153758814232) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819316918) (lf 119855224127578) (lf 12819316918) (lf 12819316918)) (node (lf 1013431976714698912) (lf 765686706665242632) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3506491) (lf 8560054946807259938842) (lf 3506491) (lf 3506491))) (node (node (lf 11611185285) (lf 8633941012189639344172) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 137998641790996) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 5903651734897633214476) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457393) (lf 8191237165519779430438) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13490069641) (lf 100064618807350) (lf 13490069641) (lf 13490069641)) (node (lf 1369155863667154988) (lf 1053942375879884854) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 123709085556881) (lf 138001460478000) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007253) (lf 7674566191972782178324) (lf 2007253) (lf 2007253))) (node (node (lf 99516339626117) (lf 810742494416699416) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279136281) (lf 1026932873280389196) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610245066955) (lf 7674512142180183867400) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 6272631657866327261206) (lf 3195149) (lf 3195149))) (node (node (lf 88521223348365) (lf 774704905331245084) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 126452293894246) (lf 5033746499) (lf 5033746499)) (node (lf 57731139264581) (lf 7453313342881852227592) (lf 57731139264581) (lf 57731139264581)) (node (lf 3195211) (lf 828750297064472608) (lf 3195211) (lf 3195211))) (node (node (lf 1035927981061849222) (lf 1035922480751755308) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1486246156249423938) (lf 137998776008726) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 131407546245291) (lf 7010501415318493364236) (lf 131407546245291) (lf 131407546245291)) (node (lf 3383707) (lf 8781505956480817807402) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 126452897726488) (lf 7674728341350577111096) (lf 1597573)) (node (lf 58827831877675) (lf 954862084565925940) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 137999715532836) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574827) (lf 7453313345080875483148) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7526974222789667537028) (lf 112159515148364) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11363446580124630417428) (lf 900825486107148352) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14698569875) (lf 1130531062167699512) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 7674611227969055965204) (lf 2056411) (lf 2056411))) (node (node (lf 963870385950048390) (lf 102262634922008) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015911211163) (lf 1053958869091172436) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701915) (lf 6272586614173472079880) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490077) (lf 7674674279463350894614) (lf 3490077) (lf 3490077))) (node (node (lf 123708011454609) (lf 8412670146501176623132) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840344261) (lf 1130511267736879112) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029942616135) (lf 8781695088973470040072) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408215) (lf 8560054952304818077732) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409392645) (lf 810742500255236140) (lf 8560172060188781084734) (lf 1409392645)) (node (lf 1351106279510458404) (lf 1035926878395613236) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121509793800333) (lf 1130507971215212582) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584161841) (lf 675621311187435540) (lf 7584161841) (lf 7584161841))) (node (node (lf 936836693155217544) (lf 123154362990688) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 31339772698647) (lf 918844282663174216) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 1103509466014089296) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040505) (lf 7453340371076686266388) (lf 1040505) (lf 1040505))) (node (node (lf 50031738724379) (lf 116556286296088) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 117656200806486) (lf 12684992669) (lf 12684992669)) (node (lf 53332689952801) (lf 6125057697579801018376) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424565) (lf 6789122479731647971354) (lf 3424565) (lf 3424565))) (node (node (lf 8338730055520019054755) (lf 8486313016404165951532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1468220762355195970) (lf 1103475376589717516) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1108013067185963174) (lf 8781316788803793485836) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3506533) (lf 91264163119142) (lf 3506533) (lf 3506533)))) (node (node (node (lf 7231862348606289805445) (lf 981883684142137396) (lf 8560289163674697580624) (lf 7231862348606289805445)) (node (lf 516145) (lf 918834387058524214) (lf 516145) (lf 516145)) (node (lf 53331750395977) (lf 1130507971483648042) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056439) (lf 7453178241490100633620) (lf 2056439) (lf 2056439))) (node (node (lf 29138736029715) (lf 774704900767711256) (lf 29138736029715) (lf 29138736029715)) (node (lf 135801968320663) (lf 1053952271484534856) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101239497) (lf 5534689829625983565832) (lf 15101239497) (lf 15101239497)) (node (lf 3318163) (lf 6272586621870053474326) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 125352782102552) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421881) (lf 123153758945376) (lf 106115691421881) (lf 106115691421881)) (node (lf 7181492323) (lf 8191120055436793167880) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 84667093352474) (lf 3227973) (lf 3227973))) (node (node (lf 15369281669) (lf 900814491930394668) (lf 15369281669) (lf 15369281669)) (node (lf 14027399365) (lf 1103489670777962516) (lf 14027399365) (lf 14027399365)) (node (lf 13282196226605860044872) (lf 693631311650439180) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3506547) (lf 828755793683021866) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1400971) (lf 981886982677020730) (lf 1400971) (lf 1400971)) (node (lf 3557187619) (lf 100064014762038) (lf 3557187619) (lf 3557187619)) (node (lf 941365585509941392) (lf 134703730999344) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147479) (lf 6272631656766815633428) (lf 8121147479) (lf 8121147479))) (node (node (lf 810733704834072708) (lf 94566053412888) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023577) (lf 1053954470507790412) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675162) (lf 5682272789415183171592) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 6789149499130388987926) (lf 3326221) (lf 3326221))) (node (node (lf 6936696433977169445004) (lf 8412526031313100505116) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161633475) (lf 8456700016) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 8781478916191355863048) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440973) (lf 8781478929385495396384) (lf 3440973) (lf 3440973))) (node (node (lf 12416508041) (lf 94566456623148) (lf 12416508041) (lf 12416508041)) (node (lf 120410282221763) (lf 1130494776270176282) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411765419) (lf 747674507178983436) (lf 131407411765419) (lf 131407411765419)) (node (lf 94567328481304) (lf 8560289142783976652842) (lf 94567328481304) (lf 94567328481304))))) (node (node (node (node (lf 1204363) (lf 9329115160) (lf 999900278654812216) (lf 1204363)) (node (lf 129205167038635) (lf 963869284357554228) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495239061920055308) (lf 1103489671851704356) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7449960551) (lf 7231979437793722482700) (lf 7449960551) (lf 7449960551))) (node (node (lf 1187979) (lf 116557561659476) (lf 1187979) (lf 1187979)) (node (lf 99517816152213) (lf 8486466149786613104704) (lf 99517816152213) (lf 99517816152213)) (node (lf 186922681647124) (lf 1103509464806129726) (lf 186922681647124) (lf 186922681647124)) (node (lf 2056381) (lf 909808493555744788) (lf 2056381) (lf 2056381))) (node (node (lf 31337759301653) (lf 918844280247222296) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227824150619963546) (lf 8412697199984778100822) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1576329145255452762) (lf 693629114103578632) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3244321) (lf 7453367393773962166294) (lf 3244321) (lf 3244321))) (node (node (lf 123158188531856) (lf 963856089681149980) (lf 123158188531856) (lf 123158188531856)) (node (lf 125908377247941) (lf 1130514566271811592) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 6051198665889813790732) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 7674674287159932289060) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 963864887317676076) (lf 999906875724578884) (lf 4630683653)) (node (lf 103915460059277) (lf 1053941277307781172) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707800064226900869260) (lf 1130514568285077542) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 7453160227091591118868) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 125353654681700) (lf 1812127763) (lf 1812127763)) (node (lf 93696104703966975552176150) (lf 963880278936961096) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104419007622332438) (lf 5460866824533992112136) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 991345) (lf 882786895523250196) (lf 991345) (lf 991345))) (node (node (lf 102814874558611) (lf 1026938369496236056) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823350956087) (lf 1026940570264436826) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025212065) (lf 747672308155727880) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359031) (lf 6272631660065350516762) (lf 3359031) (lf 3359031))) (node (node (lf 55528894341157) (lf 810742499382820908) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 1103509461450686476) (lf 1646665) (lf 1646665)) (node (lf 62129454243941) (lf 6272568601973985820684) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178857) (lf 7453313359374526644262) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1122313) (lf 98965375615028) (lf 1122313) (lf 1122313)) (node (lf 909355) (lf 8412679167994082541622) (lf 909355) (lf 909355)) (node (lf 1513262256791060552) (lf 1130517867088445482) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2056419) (lf 8781343814799604269076) (lf 2056419) (lf 2056419))) (node (node (lf 46732801187861) (lf 963856087935844376) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 109959619477576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15034138824) (lf 6124985639985762959368) (lf 15034138824) (lf 15034138824)) (node (lf 3514795) (lf 720658406972850198) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305586188) (lf 128650914381848) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115624304824) (lf 1035953267077333092) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369789603) (lf 74771488702472) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 6789149504627947126816) (lf 3227975) (lf 3227975))) (node (node (lf 1368103) (lf 918828890439909420) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 1103509461987557396) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 7674539165976971395084) (lf 128108541542600) (lf 128108541542600)) (node (lf 3408249) (lf 1044928579018031146) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1206988891270258692) (lf 900825487650652224) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 12148170915) (lf 864793391492759610) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 134705073340464) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 6272640663966070390804) (lf 8523800631) (lf 8523800631))) (node (node (lf 7822230220957683957892) (lf 98963563118616) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526455) (lf 112158642667596) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 675614714117668872) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 8781397859094644441110) (lf 3211543) (lf 3211543))) (node (node (lf 8117414155484147122316) (lf 7084369465202851627036) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 46734412161093) (lf 1130491476527284232) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307497681093) (lf 7453367386077380771848) (lf 130307497681093) (lf 130307497681093)) (node (lf 3211601) (lf 8191237162221244547104) (lf 3211601) (lf 3211601))) (node (node (lf 15637880997) (lf 819754096281436212) (lf 15637880997) (lf 15637880997)) (node (lf 129206509461699) (lf 1130507970409906202) (lf 129206509461699) (lf 129206509461699)) (node (lf 9224444023324234301610) (lf 8560036924712169029644) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 102263909990424) (lf 1044936275599491120) (lf 102263909990424) (lf 102263909990424)))))) (node (node (node (node (node (lf 548883) (lf 116557561364504) (lf 999906875724562480) (lf 548883)) (node (lf 127554490237064) (lf 900818889037381684) (lf 127554490237064) (lf 127554490237064)) (node (lf 8634058124478226456714) (lf 1103483074513403936) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906726061) (lf 8560054939110678544396) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293082253) (lf 109960491892808) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550824099) (lf 8043744288718243676218) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 138004682096688) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 7674593213570546450452) (lf 16577781943) (lf 16577781943))) (node (node (lf 1252030384833749010) (lf 1026920777309929496) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 1414164371814629418) (lf 1008922873220038740) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305037) (lf 7453160220494521352200) (lf 15101305037) (lf 15101305037)) (node (lf 3490073) (lf 882787994900496406) (lf 3490073) (lf 3490073))) (node (node (lf 1297089471455658008) (lf 7896107269240841109532) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 97926681079912863791333380) (lf 1130496974085505032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497435301) (lf 936823494653034504) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375445) (lf 1044923081460072480) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597603) (lf 819740903148535836) (lf 8560199078488010473528) (lf 1597603)) (node (lf 8633913990596238000266) (lf 1008905280094470196) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886871749) (lf 1103512761596231716) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040902862) (lf 1071933684510670860) (lf 16040902862) (lf 16040902862))) (node (node (lf 113259362467974) (lf 117657073287254) (lf 113259362467974) (lf 113259362467974)) (node (lf 9002857885867424759972) (lf 1026926276210622528) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 134704133701702) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941693) (lf 7231952420594004721684) (lf 1941693) (lf 1941693))) (node (node (lf 31338296188949) (lf 1008918473160097816) (lf 31338296188949) (lf 31338296188949)) (node (lf 12685107373) (lf 1008923972329013334) (lf 12685107373) (lf 12685107373)) (node (lf 122610245099727) (lf 7010483398720960593928) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309867) (lf 936831191234428950) (lf 3309867) (lf 3309867))) (node (node (lf 11208532131) (lf 1053928082228723740) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 1130531058946473992) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726957799) (lf 7010429357724455305228) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244383) (lf 936838887815823396) (lf 3244383) (lf 3244383)))) (node (node (node (lf 13221568645) (lf 1053936880133685292) (lf 8560226106682844512324) (lf 13221568645)) (node (lf 1062952877763674276) (lf 8633913996089433210934) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14966989007) (lf 1103509463195516966) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 6051225691885624573972) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 128652189565034) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 1026930673720262728) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038103) (lf 6272523563778688778248) (lf 14967038103) (lf 14967038103)) (node (lf 794689) (lf 8191264177221939052564) (lf 794689) (lf 794689))) (node (node (lf 981870491076804746) (lf 119854821228568) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105565935583414) (lf 1053962167626055770) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101304993) (lf 7674593206973476683784) (lf 15101304993) (lf 15101304993)) (node (lf 3391803) (lf 765696602269892634) (lf 3391803) (lf 3391803))) (node (node (lf 125905692565667) (lf 8633913990591875072044) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 1103475377126588436) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755017) (lf 7674521151578461880332) (lf 66527500755017) (lf 66527500755017)) (node (lf 3441003) (lf 855775193363628070) (lf 3441003) (lf 3441003)))) (node (node (node (lf 145140366901257) (lf 1008906381418037302) (lf 145140366901257) (lf 145140366901257)) (node (lf 7583703085) (lf 1026920778115612726) (lf 7583703085) (lf 7583703085)) (node (lf 123709085573325) (lf 134702522892336) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 7010483405318030360596) (lf 1728691) (lf 1728691))) (node (node (lf 99516339626131) (lf 85769423388696) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813337) (lf 981896877006602316) (lf 31339772813337) (lf 31339772813337)) (node (lf 1558297154224275482) (lf 7231790284410349322248) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293449) (lf 7674566193072293806102) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 7822194192156302082076) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 1053968765098475622) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 7010591485112017682440) (lf 15772442787) (lf 15772442787)) (node (lf 3457353) (lf 87965628235808) (lf 3457353) (lf 3457353))) (node (node (lf 15503515811) (lf 1008900882584829996) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 1103473178237517846) (lf 1663051) (lf 1663051)) (node (lf 1630363545428901930) (lf 720652910891106316) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3219847) (lf 8560118005998136262698) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 123154362794008) (lf 8560145035292481929272) (lf 1138821)) (node (lf 1400875) (lf 918833288083767348) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 1103475378200330276) (lf 44535388921925) (lf 44535388921925)) (node (lf 1067481769849749676) (lf 1071933684510490636) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112711552835717) (lf 1035940073541779532) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638464533) (lf 102262635364410) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 1130514569493037112) (lf 14430134467) (lf 14430134467)) (node (lf 8121032761) (lf 6789167512429386874900) (lf 8121032761) (lf 8121032761))) (node (node (lf 118209782145171) (lf 100064014286872) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916399583387) (lf 1026937271729553492) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832738461) (lf 5903651732698609958920) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 7010591492808599076886) (lf 3375389) (lf 3375389))) (node (node (lf 106113677893777) (lf 900805695837372444) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747289283) (lf 1130504670667014152) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074083391570215076) (lf 8191291192222633558024) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490133) (lf 6789167521225479897124) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409359877) (lf 1035913685262712860) (lf 8560289150480558047288) (lf 1409359877)) (node (lf 26941055131661) (lf 1026919679140855860) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 1103483074916057126) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584210993) (lf 5903633724897170210836) (lf 7584210993) (lf 7584210993))) (node (node (lf 10805715081) (lf 1053965467436007520) (lf 10805715081) (lf 10805715081)) (node (lf 9002857885867424645268) (lf 105561170247744) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 1103496271471706186) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523735103) (lf 8560117993903508357140) (lf 8523735103) (lf 8523735103))) (node (node (lf 10330428896601853558792) (lf 112158642372632) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953559197) (lf 1035945570495938646) (lf 12953559197) (lf 12953559197)) (node (lf 123160269340878) (lf 7674566185375712411656) (lf 123160269340878) (lf 123160269340878)) (node (lf 3326257) (lf 8560226081394077073430) (lf 3326257) (lf 3326257))) (node (node (lf 11476983971) (lf 85770363600924) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167501956) (lf 1130484879725854732) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108016365787996386) (lf 7674512144379207122956) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3391845) (lf 6789167522324991524902) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074183301) (lf 837768496066019380) (lf 1071971067906097222) (lf 11074183301)) (node (lf 1062952877763625100) (lf 864791191529979958) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040845519) (lf 138000118186026) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 6789095454835348815892) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 9329164400) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 1035937872975020104) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101255893) (lf 7453115184498247565320) (lf 15101255893) (lf 15101255893)) (node (lf 3219847) (lf 8560289130689348747284) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 1035953265466703896) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1026943867859796064) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 6789167505832317108232) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 8781415875692177211418) (lf 3350935) (lf 3350935))) (node (node (lf 15369347237) (lf 7822320301741961707564) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 1103483073708097556) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 6051225687487578062860) (lf 66528037642313) (lf 66528037642313)) (node (lf 3482023) (lf 936839987327451174) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900799099506311300) (lf 100064887242806) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466419) (lf 1053942376416755766) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 134703328297008) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007221) (lf 8191075026037589147668) (lf 2007221) (lf 2007221))) (node (node (lf 117108525670533) (lf 900814488306286616) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953542169) (lf 1035940071998275660) (lf 35737953542169) (lf 35737953542169)) (node (lf 122610245066907) (lf 8191020976244990836744) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 738672805482364950) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638221) (lf 774704905868115996) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624713411) (lf 128650914431082) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 7674674271766769500168) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244363) (lf 7674674284960909033504) (lf 3244363) (lf 3244363))) (node (node (lf 12416508069) (lf 1053936878858616876) (lf 12416508069) (lf 12416508069)) (node (lf 113813212455107) (lf 1103483073842315286) (lf 113813212455107) (lf 113813212455107)) (node (lf 130307900137643) (lf 7453223273088327909388) (lf 130307900137643) (lf 130307900137643)) (node (lf 85770966892568) (lf 7674728333653995716650) (lf 85770966892568) (lf 85770966892568))))) (node (node (node (node (lf 1204359) (lf 128652189450264) (lf 8191237175415384080440) (lf 1204359)) (node (lf 7181131819) (lf 954862085102796852) (lf 7181131819) (lf 7181131819)) (node (lf 1495239061920104516) (lf 1103483074781839396) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826572574823) (lf 7674674273965792755724) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7527046280383705464964) (lf 1035944471588290644) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387137825643986964) (lf 900825486644019264) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1744981) (lf 1103512762938409016) (lf 1744981) (lf 1744981)) (node (lf 2056379) (lf 828743699055116308) (lf 2056379) (lf 2056379))) (node (node (lf 117659959222406) (lf 102263037575192) (lf 117659959222406) (lf 117659959222406)) (node (lf 102816351084699) (lf 116556286525524) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701911) (lf 693629112627183624) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522845) (lf 8560117995003019984918) (lf 3522845) (lf 3522845))) (node (node (lf 105563922071696) (lf 954848890426392604) (lf 105563922071696) (lf 105563922071696)) (node (lf 125908377215173) (lf 134699301781512) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616103) (lf 5534689831825006821388) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424599) (lf 855774093315014692) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483134469) (lf 819749699509993516) (lf 8560226103384309628990) (lf 2483134469)) (node (lf 1351104630041640972) (lf 1035926878798266420) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886822541) (lf 1103489671985922086) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454063665) (lf 6789077440436839301140) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 123154631426144) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 918844283200045128) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426780905495) (lf 1103512764549021776) (lf 65426780905495) (lf 65426780905495)) (node (lf 1040497) (lf 7674701299961603538964) (lf 1040497) (lf 1040497))) (node (node (lf 1270046982634954770) (lf 116556688949272) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1564735) (lf 117656200872022) (lf 1564735) (lf 1564735)) (node (lf 6510338081) (lf 6272631650169745866760) (lf 6510338081) (lf 6510338081)) (node (lf 3473717) (lf 7010483408616565243930) (lf 3473717) (lf 3473717))) (node (node (lf 1351717) (lf 8633886968994110799916) (lf 1351717) (lf 1351717)) (node (lf 1468229558448218178) (lf 134699570036748) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1108016365787996326) (lf 5682272791614206427148) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3539301) (lf 7010591501604692099110) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122439) (lf 1035926879402246196) (lf 8781695136252470034526) (lf 1122439)) (node (lf 909361) (lf 918834387595395126) (lf 909361) (lf 909361)) (node (lf 62127843418185) (lf 138000118366250) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023651) (lf 7674539170375017906196) (lf 2023651) (lf 2023651))) (node (node (lf 29139004497941) (lf 810733698323546136) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 1053952272424058952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159665344712) (lf 5682263782215928414216) (lf 123159665344712) (lf 123159665344712)) (node (lf 3416479) (lf 693636809208578070) (lf 3416479) (lf 3416479))) (node (node (lf 18143888187405) (lf 126451354222616) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691421857) (lf 123153759010912) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504023779) (lf 8560054936911655288840) (lf 15504023779) (lf 15504023779)) (node (lf 3342661) (lf 828746998529589274) (lf 3342661) (lf 3342661))) (node (node (lf 125905692565637) (lf 7822338316140471222316) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455598217) (lf 134700107087892) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257893) (lf 6789095450437302304780) (lf 15638257893) (lf 15638257893)) (node (lf 3539315) (lf 855777391849898026) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1663115) (lf 1008908580441292858) (lf 1663115) (lf 1663115)) (node (lf 3959873587) (lf 100064014827574) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322190992) (lf 138002265882672) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147447) (lf 738671705970737172) (lf 8121147447) (lf 8121147447))) (node (node (lf 954848892909928580) (lf 94566456066072) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11511056563710617616408) (lf 1053954471044661324) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 9224371956933029609626) (lf 5903633718300100444168) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195157) (lf 7231871356900223533078) (lf 3195157) (lf 3195157))) (node (node (lf 8117288054694580748428) (lf 810733702350274588) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235375299) (lf 1130484879457419272) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727093284) (lf 7453340364479616499720) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3457357) (lf 882793492593016864) (lf 3457357) (lf 3457357))) (node (node (lf 15637880999) (lf 94566456688684) (lf 15637880999) (lf 15637880999)) (node (lf 129206375243971) (lf 1130496975293464602) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207851638955) (lf 6789149493632830849036) (lf 129207851638955) (lf 129207851638955)) (node (lf 98965106622488) (lf 882806686598234160) (lf 98965106622488) (lf 98965106622488))))) (node (node (node (node (lf 1335435) (lf 9060728856) (lf 1044936275599605816) (lf 1335435)) (node (lf 129205167022243) (lf 963869284760207412) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724082885) (lf 134701180829732) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411994831) (lf 8560145011103226118156) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187975) (lf 981902375571374166) (lf 1187975) (lf 1187975)) (node (lf 103916265447589) (lf 981890279936835648) (lf 103916265447589) (lf 103916265447589)) (node (lf 1531270608053633044) (lf 1130534361105285182) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007277) (lf 936830091722620948) (lf 2007277) (lf 2007277))) (node (node (lf 18143619768329) (lf 1008916274136809496) (lf 18143619768329) (lf 18143619768329)) (node (lf 9224218816401005428890) (lf 8634058128869695373398) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1576329145255452758) (lf 7453178234893030866952) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3277089) (lf 7674728322658879438870) (lf 3277089) (lf 3277089))) (node (node (lf 1335331) (lf 963856090218020892) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 1103496267042521096) (lf 117111747289221) (lf 117111747289221)) (node (lf 65427854647335) (lf 6124985642184786214924) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440987) (lf 8560118002699601379364) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630814725) (lf 963864887586111532) (lf 1044942872669372484) (lf 4630814725)) (node (lf 130303739125901) (lf 98964100481076) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 1103496269055787046) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974931) (lf 7674521155976508391444) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 126452897808486) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 981894677446475848) (lf 105015777091763) (lf 105015777091763)) (node (lf 12618104422856248573974) (lf 5682227753418909384712) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 991329) (lf 8191237155624174780436) (lf 991329) (lf 991329))) (node (node (lf 120407060603027) (lf 117655261069336) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341815) (lf 8634112174264247173210) (lf 4228341815) (lf 4228341815)) (node (lf 15101321425) (lf 6789149491433807593480) (lf 15101321425) (lf 15101321425)) (node (lf 3408183) (lf 738675004505620506) (lf 3408183) (lf 3408183))) (node (node (lf 10773348923200854310916) (lf 8633895976193365557292) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453701) (lf 1103469879568367636) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755045) (lf 675616913140924428) (lf 66527500755045) (lf 66527500755045)) (node (lf 3228009) (lf 7674674288259443916838) (lf 3228009) (lf 3228009)))) (node (node (node (lf 145137145552900) (lf 837769595577647158) (lf 145137145552900) (lf 145137145552900)) (node (lf 516135) (lf 963870383869182006) (lf 516135) (lf 516135)) (node (lf 1513271052884082760) (lf 1130525563669954602) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 2056403) (lf 6125039689778361270292) (lf 2056403) (lf 2056403))) (node (node (lf 83417800140907063963435012) (lf 981870486713761816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651826838) (lf 954875279242330188) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15034122440) (lf 6272559592575707807752) (lf 15034122440) (lf 15034122440)) (node (lf 3178761) (lf 6789122477532624715798) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397525) (lf 8053981208) (lf 88521223397525) (lf 88521223397525)) (node (lf 869299194305118368) (lf 125352379547748) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15772475619) (lf 909801896485978120) (lf 15772475619) (lf 15772475619)) (node (lf 3260743) (lf 7231871362397781671968) (lf 3260743) (lf 3260743))) (node (node (lf 3691307043) (lf 954857687056285740) (lf 3691307043) (lf 3691307043)) (node (lf 15638077641) (lf 1130531059751780372) (lf 15638077641) (lf 15638077641)) (node (lf 1925227) (lf 8781343810401557757964) (lf 1925227) (lf 1925227)) (node (lf 3449251) (lf 828755794622611498) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1207006483456303108) (lf 1026930675532202056) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 12148170899) (lf 900822187572265018) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 138003608223792) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 747678905225494548) (lf 7986798679) (lf 7986798679))) (node (node (lf 954862087519248516) (lf 98964099989528) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953526453) (lf 112158642733132) (lf 12953526453) (lf 12953526453)) (node (lf 14832853205) (lf 6789077433839769534472) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 765694403246637078) (lf 3227927) (lf 3227927))) (node (node (lf 8117414157133615890572) (lf 819740901605031964) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 55530505183301) (lf 1103472077786349576) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909316706469) (lf 7674728314962298044424) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244369) (lf 8560172043696106668064) (lf 3244369) (lf 3244369))) (node (node (lf 15637717129) (lf 837768494254080052) (lf 15637717129) (lf 15637717129)) (node (lf 129207314800843) (lf 1103472079396962336) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224435015574619766954) (lf 8781397853597086302220) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 105562176487448) (lf 1071957873766367280) (lf 105562176487448) (lf 105562176487448)))))))
set_option maxRecDepth 524288 in
private def p32116 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aac545d0dd17f6437c1298bf494e307bc12349bf93e20d044df4a4d8d26293419c8341155929363498a7106762932523c33d148d089611286930d2e2a2c5464aab84aa2ff2112c6610caa1a4c1128aab21ce1c043e682dd03d22f22873c22b21ce084c5fb4bc98c4226d2555cc19044924261398290844b08945fe822b1212084c62a490980e61a4c34b8908844b08941a091289213089c01190cc844b084c19b822b0d2a198432a86930d2e448c19d8aab225601cc38082db029a08940608be918a624245e4512384260cdc891870122552aae349912505fa2aaa892c693224a29c2895c22b0d261a5c8728bf6a2531a4c893cb710d7a2dca892c6b514dd448e33086550d2629c416d82fd155a1b045b951218e860d9286ec7010cc219543498697136a30641a690dd05b9447e13b834106111d0e0558742a23b1a4c88dc4490c4944664f2851913c1445e3499115889e1892889d0e721be440a888c6930c49443e22480a6a2070944614c253185143a62c98620a1c7113c29650df936a1a4c34b834d21bb07a431046fb98be315c37d910a937b02a44de50d98182433260cc6971831323e02c82c3022130861398c2099071c74371c7d90dc531a608f8184936b43cc12b89b498430a4485f83088e8b1fb43a24c1986920bf41a64aab95561ad45564909823a2422608c04321292fce017805e97cb1a5c330865521ee0b741a646ed8fce1bb2545c6b515152f362b9864921d21eb25e1c19306c92d0e30a8b42937b01c40208092936f0104021817c91f7111447d475d8fb21d724dac2f721e624a61308c2c91f701c434a869321c51cb61b684b507751c0603990de8dff1784208892885ef43cc12e82f72202439c8798257189d1bee05b80bd219a2fda36ac5e1191d1b4e03b864d888a029a17bc2f703de1932367c7d90dfd193617b90f30d3a1a5c1a4834d06ca0b3c882864c8d971b54396464d8562095c5fd8bed017a31a463981f103e62e2c64181230b2a0f2408386fb0e021b2c36986df0ebe019400283b685ef01c487a805b21e61a7434c86970cc21934123910306920d3415882c1059e0a9c86c8365014e44143a182f70d9e23ec4da828f04ba314a4dac257179923ee34989bd136e07a430d89b485ef1a7434c824706ca1d0c330864d054e0d3c17b88fb0d9d0bde5fd8c1517da31a45e680bd05ed1d0e038816d21b90bde147811d05ee041c886874291f701c41168bf717d2314c05e88fb012600ac02480411792443c5c348fb8d2605b45e4828f023a23ec47e861512011b3e34e8699048e01c4330865f17ca2fcc6088c19017a444404b8093081a05b40688bc3211a04741b383ef020e308437e85e10d9e1db41f65111805601240208bc31702443e08e90f0a21b1f9437d510b896a0432386c7cb0e19440e34b81e50699436634e86970156436287ac6970d26442a879c69d0d321a5c34990f5220601c48799107048e442e0d78228a21300c402f5107990e094c62550f3a20643d4643823b21e544160b090f88e171f9c3855103a1ea440634e86990d2e1a4c125824f21ff01d40d48228a1fb1f943ac50fb8e32061a87cc6970d2a05260398148a1eb43d464350f78d2e0d641a450f5a1ce43ce1288c64a1e3041c02f90ef8df61f9436f50ed8e361bde3f386f6a1d7010484350e98fda1f42873c6970d26439603a8224a1c7108c20350df8d2e1a5486f50e180e6437e063814ca1bb012404947cd8d2e0d3236dc6db0f99436e86b90d4a1b30d941a450d78d6a432286ac9f721a71adc4f950d191ee1adc47950cf83a62bc2866c6970d2a432e039814ca1931af44fa50bfa17e1d12855c32f0a1e42aa044c0890885431e09a8158a18b1f74399c7e90e65430e33782790551430684580288e7b1fb439e50bf8fda1cc285ec4810939413e30b83b3209d1f4e08282ba8f171f4c32447118e221c1e3ef878a8daf0414273879d0dae1e5425d46dd8dba1c1a85dc7a30f561d323cdc7870f2f1fb43cd46d98f2e139436c879ea1731e1c3c9c7ed0f2542de14987390dba1e3c24e50b5852642ce38887358fbe1cd2858c48309cd42be2878089032205ea856c1b3044542ae0c7808902f542a608284baa0d71974327906aa14f0cbc355447b8a1618241ce843888e311c4050847aa14b11fc24d50a3802200941d350a1a132427e03a81a9044508e60d48239044142762828198a1370a7406180f495e319bc17f832b054d2bae05f80f495d32ba457585bd0b922bc2575cafb0b7e2bba574caed15d6170c574431f8d2e0c9c18f50998d2e0c7a84bc32d0d55425602b80af00dd424e3af90918f961c02847c32504f60a9a846c0a3014a00a2845c1ab035a19a2844c2a301e9421e02b80b307c201ba842c44f014d420e283843ea103111c294507f815e066283ec0af20f7015c1ed806e8f4b1f943d25079817e03da83bc5070885066e04f819aa0eb150c839c44708f12a36349869715191dee22e87590fca1dea2a4c5490d552e765ce84e3174541be03b836f20dd41c602b80b107ae01ba837c41f088a100a0e4c1d9039200a2836c50f066a1aaa835c32f20d3143c3555067835e08822f3c3e90bcd41963ee87af8fd21eba831c5070d5541861f484ea88df11a423780a68fd71fb43f5505f819e051a82ec489091600a282dc1af03d94166289848309c9) (ReplayFast.packedGroup 6 0x1ee23a7c74f0f851e163a787848eaf1d3c3ab47a98f521f0238fc7cb0e3d1b363f386cc8ea71f9c3a946498fae19223e8c7d50c911b463e8864880171b4400546cd8d9a002a364c6c9001531b603a90ac98bf013c84d423980ea08e262ec0b320e9100e03b8402813701c404d409780e2025a2c5c66b0b150aae33782aa855b19bc156440580ee1012204c077081117ee34985fa83db016c0f6422980ea08a2110c0750441088e03a822298b301d4833422780ea089a18dc697063513d634a84f48bff1a4c2ff44f78d2a13da27cc69509f113ce34a84f2822f016408b406f80ae01ba04ac0710129024e0388092813301c404c411580b20452089c0590225162633585888b2319ac2c8458d8cd616322c7c66b0b1d12c633684b08bfb1a4c2fe46018d2618022fcc6930bf10aa633782a8855f19bc15742a78cde0a9a190c69706410c7634b831c86331a5c18c4c5780e6417a0a3c073028d05160398144829701cc0a544fb8d2a13ea4dfc075137d3156337908e989f011c83e4c4b80b6416a5d5c14d17552e8e0a68ba2973305345cc4b95829a2e525c7c14d171d2e2e0a68b8a970f05345c34b85829a2e125c0c14d17012df60a68b7c96f305345bc4b77829a2dda5bdc14d16f52e9e0a68ba6988b09043554c418ab60de25fecbfd00bd30f605d8151026d30ee2b28028986b02fc0884c2d886211d2614c6050d551ca63e78728982b1aac30482ff03b505de30486aa82eb05dc3548174981b0cc43068246822301640884c038c1a10e25fdc54321012fde2a0819896831aa41ae47098fca1c22543ca8718da094c5a04a87950e45025fac233006e01f25f6c0b90232041a5f4c02507592d1601383ac9687011c8384b3f8bb201ba12ec65d0caa1a4c12e4a4780ae291a53cc54b0331291e269806e8e031af45a5425d8b6a18820a6ca79029a437c86e825d17ee09445fd414d94f21a54349869706920d341a782b1167e01cc38090f9029a2f940a78023016e08a46068a46967f09745fa825317f529e653c8b3f16832a1c61a4b3f94f24522543d0df150d2c7e318845e94f329e4891914094f3444434a86930d2e028c53c814d004608a4543d129225529e612e8a78948f2fa45238c02925301843acc3b50df743f436f42f78e161d6a12ec6fb136a0bdc12882f704ba447462e807521ea094c62046fb85ee452c86f912c85ef1bec17b89b48df731b417b8263190d0bde12e911d18f5097612e8c7305ee437c1288c5685ef31cc1298c3a84bb097434a865d0caa1a4c37d892905ee441c2dc8759168230b42ce8b43167d24a637d892921be327a494c6fb18951d663188b408df744443ac90df0df60bdc64f46fb889a113c3ac90df078e097434a86550d261a5c32f8929069a0ac416784cd0df609445a28b1f042e2a1a5a2cc7f096a2fb237dcc5f18b22fa41b686fb096a1c0c3b183b4925344a43ac90df22551d663ac892896831a543498b4b168a186c5a04759889e31143ac820f181b440c12c8c2c8eb31a5c22680a3078e1a4c6148229004606a460a8253187a303401880630dbe1f943ac8c54982b029463b8c1506da00c403186df0fca1d641da84b3096a044c5f64c299852313a8a5d141186a45261298c6ca25744ac62749f193e2062a8a3c4b5021144de1de84788edb1f9c3b64c6580ea029a203c077080d3156874913a84bb44dc632914721be444487982f704ba31528a3d137222224a28a2c2cf069944fe34a8693081701dc2055137a26e113c879825d226e113c6329145226e113c4945117879a1172632c25b18c9260e1a8898298cb098c89b911718ca01d487a913ea283095412f8c2ca26f450489b825d21e5450e158834ca28344dc8a09143228b437c17b8c54a28744dc494d0f304ae24a28a0d1372282448e86f9122a28344dc89fc337189544f60168080a26f1a4c89b8624a2770db489cc3c7076d44de89b80a32272317c89b825118fd44e687a8c44a26f1a4c312913709c611341288c76a26f138c34986250146113489b8c58988b31141298c7ea26f43d461e825318ed44d62a58478993f448c62a825d193d44ce25684dea263047c084512384b6448a897c6e30efd291e08f8a46a25b44a4895c25518a9312e625826104c630d2625cc4b04be327a844c04f211144a612d825118d944963638186a247098c63250ff8a6a118a60ac6930d2e305487f8c4ea20b016426381128eab1f643aa50e7817e323a3b1c74f0ec543168628908a1bf01d487a4bfd99060612555caab0e3d2f2635a8b60955701843e586e4951b1b8c3774a8b817a041a538c51316a1293686680c102fd1d1e3f48746948f061408389f18d9e1c72393c7850e9e1bd2379c7270f521bca3cec7e90f391e263f48788939b09cc149484784e60c22112c2251516211c55549bf8d261a5c1144847908e26fc63686950d261a5c0a6802304a208a462a49bf8e02211c34e86950d321a4c34b8a47139a26fc4f88361029a4414011822904952736423869d0cc2195434c82e105b643d40f782fd048e2732523c8470d3a198432a8699069e273452382e105b643d45384a47869e1a4c34b8a4d148e2a3253cc25517f527c6349869714f127363498697138e27c419d89cc955b0bf41ae4a79949a29e24dfc6930d2e26fc4e348478d3a1a64349807500e2092c4234aab97f6)) (q (ReplayFast.packedGroup 6 0x178a429c553042a1792416c3e909c90aee13b82ba904b01dc03984ff24b9201e4538feb06b238e23f8c7f1104a1fe406e8806904b036406b88528fe31fc441280db10590aee3418105114e0aea7f5ce2d1b2e054c71748a79c660c1471647d38d061f4a40ec87b24be3fac4188135115a207427e88b6903b21ec92f8feb106204d4456886f00ee01cc92884f709f2229c288847d090e227440e90b98d06041406c84bb217212727f5c07100e60cbc7f5926902f53fae28488b69f6308541f48feb1e060adc7d85269832622da933c3e90bd1499606d90b6a4c70a4c930c73b0f2145a6038801d001e01cc8b4525f85fe217492f925b24c2212a8b4d16902e9498603b807100ea01cc79f81bd117a441c46382151ba608cc7a34f3f80e201d40398dcf1e7a08bc79f525f85fe217443782e3036e30841a088d2a4bb121c27c525b80e201d412252598a22139a8afc5a50cd11d2e3e1874a916f457c45b52578f6615c2798c07100ea01cc6e98f3102ae392a921c077108245fc42152418d7e22ba79bc6bf1085399e79b8de5a482399c0aa8de490671ad44194f37a4863cda8eac66f23a949560c587e98fd21c72929c479087d494603b8073091a13e2927c6bf10cd493633b827705d20a4c925c7cb057537760ab81511bb949263548364a48f1af443c52458d7e21da921ce5102ae3762920c15102a6369a91fc04d012d48f631e8643097148ee0d881b30cd148e633481b3213148de8f58335012948d62a0852ea46706843645231862a0512917c507084e1aaa916d06f09ea12a42a284dea45706a41105229808a01ba912c6b52449489e2e685c9159d489635e8b6aa447170c2e385bf158d488635e921f8d6a2b6a90ed21b243a1adc35d8aaea43b2dd43628ab2a4371af435a86c11561472624691c8a433154c2ba52179d3a3a8c2f08e8ca42b02cc0558daea427094c12b8e8aa42300b4208807ea41f138c1f54df384a2094c6f9520d809e03ea905c70d0de201fa904c0bd026d481e3f486eea40b2a3403e52038d9a1b82900c053005147fe2b091fd8d0e19a28fdc0a10c4947e62ca83b6a3ef09e419982a8a3eb0c54110471380f61074389815aa3e7133c26983a69fdb085430a8feca3e30d141408318a3df15442b947b988fe12722d1c5a30f721eb25e6c551179947b624684f481ff03040a240f981fe004407c47c78a4610121d7c5710f561f1a1d2c3a5002a0eba8f5c0ad012d47a6026842906de0e9a8f3c73b052147961fc917ea3c709ec84c51e18f121ebc2b886430935477e24384b0a3bb09ec15651db873a12c28ecc6890999475e19581d3055d475619586aa855709e415551d3873a163a8e8d0bf1399473e2ac85f8a39b064c1af51cb8a0647260a084f4a38f157401451c58f3e1c1c24e51c38ea61df28e0c0ef096146fe2ae855b005146f624384f2a3770c9c35541918322029a8dcc0f105591c3e3a2870ea36f15642c551b58eee1e828d9c273061546c62a985e8a35f120427551ad862a0d32389c7770e2546ae03880ab014d46a635386a90871469e28084f8a34b013404a51a3880e102c1b79076a3431bb43ad519f86da0f248cec3b70df6018a8cdc4b50e5a424c086519997da4434375519782ae01f28cac55f0bf1464e284817ea32300cc1e183b7231f1bec030518d808202528c5c0c702214626293848d09e5461e0638144a30b0284313855f0c49460e066827b0289460615b8106a2ff123427e852109e545f601c84150101441e3019106a2f705140a480cf09e545e636f8062a2ef00c40314c3b8ace30ea8bac50d0d5545ce07b917186660a9a8b7c54b08e145b63eb83a6a2d705bc355516981f614340bd51678f161e7c27251658ef21ce28b1c279054d458600e8110a2bf1b0c465515d805a0f3420a915b80c24566546807ea2af18142ff50fba21a43ea8aac5590b11454e2688112a29b0d241a583292299454602c80a697fb0d3c5fe514f805a017a8a6c2812131452e31386252293157c2ff514186d20ed2896c0bf022944ae02c910ea253061c03f86ed0e3544963eb83aaa247113c313511d85a60b3433451078ab217fa87ac6f90ddd43762af85b49907320c0c350ad84e60c1a84ec41500fd426e3638184a11f44940c25081804e0ea283ec02303b541d629f8478a0e3131c08b506b8bfe15642b381daa0cf0c0c09b505f8a161aaa82dd08b03b5327e3718062990f16141054c7f8cde0c0263dc6d10e6131de1b483b684930bc447e424584921a9c1224c73872a18248358588988b16141d54b9d8f321f4259fd10d15151fb637180668fd31b8c02f47e7815a10c404b47e5809203fc07a80930136008c056847b03b51f7e303824a8fb3053c4de47d786e60dc433442438096090c21b80968fab090c62247cf80be43bc54547cb8e7a1cc216fc2df02251f2605f908885bf1a2416c42d785ae196c16f47c580b22cfa3dfc50d21391ec60a68b9c8f171f7c3c547ab8fbe1ec23b9c7e90ee5002e3ec800a8ed71f643df47238fb21c8a37cc7d90df11b263f286c88ea31f943b5473b8ea21cea395c7510e551c5e3a887168f471eac3d147998f561e623c7c7ab0f1d1de63d587788ed31eac3b447158f561c523e1c7cf0f911eee3e787ba8eef1f3c3bb47678f9e1d9a3d9c7cf0f651b463f686d08f831fb43e247b98fda) (ReplayFast.packedGroup 6 0x10127a0c12902363c5279fc09f033a0cbc0cc4f378236047c7374d3180b2015c6858d31023233ba799c00d0032182430681da9e63140c0a081789dab047c0928e3e9d230ccc834479986460d823a0c7990e8120ae411882a9cfb140c3554e6181b6373c70ed2611399381602c80571e2635ac08f8f6c9003205440083b31011378602d805904f20b726ecc05b1ba7155c2da4dd1814a027c23c4dcf81b61ee26e6c6e50ebe0f1c1da800500c117de2fa85f70b5d370e877810a982b08a41118281064e0c6a5f4c45d193e1dfa509c041015201ba4cac61f0abe16ba4bac0a10c5124c61b7840291c702ec0aa813889df13bc86548c38126025c45ec32920d104ee271813a91770ddc33448b780a212b41d648b382ce03fa456c3a3009e163a455c16901fd22760ca846d0a99226606090ca912b11342f883770809224e0c8886691231f0c2f1488d8f861e82443c7c10e6121de19191f08adb1cc439d86d10fc615b4348485190a221dc47180db132921de06b80dd1261214647c897501b2284a415c7ef100a03743fb482390a2208c06d882a90a3036406b885090eb0164089801d014d215603d885490e71a5c19186aa90e31214437c6890cd121ae1c088698aa615c231fc63f0c8242da433c5090a99218e24684cc90c30dfc2e6857090bf1a4c31090f290bb08e488343af8c2a154c1d785e290b3154c3d687c10bc50e6e1c6839b005121560ae8711093d213e0088be8909b013404d484380ee01d48a448419a7e3ee41e18fba906b154c2b98831a3ce1eda414c07100ea20860e5824485670acc923887a8c5f3f9c70c822f1ff90ad63c3879309750ace42087fb106a20cc15d88af22c2028c03a884b10620acc28388cb056a22b44128829069a234c3128821118d0ad642588cb0ff620c403a801f00e604d442188c7042a3d2476a82b51e8607b44268f4d0b523d3c3178f46909b01d403982150c6a3d1a421c507109601dc038800f00ea007c03991070c0a20a445e90830bfe19b4235855f0d56221c46185dd0656170442e81db037a3d02159d16100ee01c403a8073112a01ec4218215118e441c42688ad026a375c6db82b3069a3762426c8bd112a01c4010800f104a22741d6834d11a60e0c1a08e1c9087458403880751c0636f4159834d1c09210641988b6907f0cac153483b81a6127241bc8371b8e103c6e148378822104c78f483590de20ce35a86bd119d20a603b8075220e01c4010800f0c0a213a410c3411fd920763e8880d8f1e126a3fcc78f0fa11fd6287843e8fe3399472781531b490aee8b082e3103a1fc44068829106e0bfc41082bb0a1a1fe215dc8350fea09dc00e800f00ea01cc41d80fb01b60a4c39887390e7a1e3c15d884d0939208617f88350fea09dc171882110762154932482190661fe6412884105fe20d43fa807310421fe406b81351c5a041441f86bf099e210a42ac07700e611f424084f91081213e220843f08d60eaa426c481107e1afc92148338ff63cda414c32d05c601c403a824b048a1834303860b036e1af445d88c51126154c17f885912121cdc3d985730aea1afc2e683831166220c26a8898902f15cc409c7b30e6d2036923881c900f09c406b82928ffb09c414947f9803a003c17f80f48fe320748b087f10ff2217a3fdc32f00e201cc45547f98cee0b8c03b801d001e01d417f87fd109e09c43fc80f51052035c14987310e721e4c3c786bf10ee1fec438882510ea133c4398105090612ec7198e3d09c649023fdc077093a1ee4240887322fe21d23fcc32f22d2064c92247f1903a22bc8b082ff0fe20cbc8b48193249e0bfc197916906b2064c3fc87fb067e01c403a8fd7046638123fdc2ff065e45a41ac81930ff201d43fd833f1f211fee35f807700ea08ac007801f03b6441c33581ef065e45a40c9835900e2007403987fb182a05f444680fb104a219a3fdc50f0a06219c44647f9845601dc038800f00ea007c10a87fb060a382c3fc8dec8ff708541158077001e01d400f8e611e7e1fe679881da8fe30bfc115881d115e458404e807700e200740078075003e01cc07a87f906b20d6c0cc8833100e08543fd880d248239843f88f3f0cda14140f781db182a3744883807b1121203600e800f01ea01c409a8305101a369c1178e988ff70854115807700e2003c03a801f109a1fec43580d7220e49040ed8869060a06f46f64807813a06641ad8359003a003c07a822b00e201d400f8073100e21343fd80d7178e392c6d08e8d026a01ec119886310c239d427e8c14900f007400780f500e201d40398813026a3ec44068da10466201a406c7f1104a203406b8854900f201c7488e75056e07bc73e48139ba63b547a38f4b056e08cc7a181ef1e791fe640e8833003a003c17f80f50456458403b807100ea007c0398de1042a49449208f331b6e373408c88170ff2441c0ed8813037a373a928c2ff003a003c07a8de100e20c141a68de49e6708bc0ab8f32a48301c40398d99045e39326e8cdb71ba20adc6ec4feb89fa06627d8c07100ea38040aa8e8c9c1708c41168e0a9f2f0cdc1b04f31a20e4902730c07100e608c41168dd49bdb37b41178f969c73154c2b94de180ea3cc46f0815302aa39826f0cf3100e201d46d081511bc122be1a68a86915714240c9817a90cf01dc03a886711563ec445748a787d2))) (q (q (ReplayFast.packedGroup 6 0x3dde00b800d06620cd407a4f37837a0a6440985769e53029404f842f08e93b2e02d8f8d1bf23afe0188233240e44f2711c507074d388619381449b03027c00692729abb015c5c54d4980b6015c12982511a7522d602b80190456088445a8cc3045a331a45ac22f046634da432c2311a9914ee00d800d0cda19ac1d544b9916a12e429d853f00ae358c02b805b103f094c6a447ff895a388229dc4b910ca0ef402b801b001a1ffc29d8ba31b1e0efc7118d808a77219445a84b90ffe0ef429d881f077e015c00d800d1d7e35745c78e231ad13afe02d8057003600345c28e231a81388671092929abb35747108eb780ae497a710c4ad1d99357602b80191aba1a5c349822904b22e1a6aecca30d56354612c8d509947005c006866f1945354602b8017001a0064150885701ea12b419a832904423542651c66d01f5207e25c881980ae4a2a401c2531ac11ffe02b84b900b61fde6a1863b84a6357225cc8b510ca4a1c1de80590c760f341e783c30ffe19b42678505094a12e48258f270a82207c7c144b9829a016429f854b203a3ca47c2811f1036202433a86910fba1f6c399879324da12e4241880b09e6200c35582a105261fda401c0a5013e108423a47ff87860f341bd814d077a029404f80590ffe14fc2a585451e523e14654811f10ae2014355838108ea182440847ff80b2005c006927920963c9c2a080fb01ee3e0c151814f023e3afc7d3463b916a4a1c4328ca30a7e05341de801b001a18ec7119161202918ee43288b5250e328c29f85411d9614ec75b814d002e0034710866d099e12b4404881b0c761aac15080f5065e1b6e36087fe8c77206c33a805b100640ec7e583c90d221f8436d826104a618ec40c48038cea0f1c1e8903f0d221f743ed87af0f2648f42b888110b06200a710c14d077a005c006885701f603dc33782a3029e1aac7668e21078e3afc7d04e219d7e3e8a401c09f001a0064304860b0c06200c40c80970fe6088c22b8e211fde08c47d14ecd803600341d58609074d3b2e0a683bd003600347118f77078e3dea651c14d077a006c0068ca31d960f1c71190450a963df2765c01b001a40f4711c4ad1d99328e75b8017001a328c81e901d095a03ec07b82a3029e3afc7d44ca39d6e0ef402d83c707923b2c2a28ca3095a3f34129900699470534052809f002e003400c8f371946405c42b80fb0d560a8c23a84330c1a18147d28e230fe6088c11982311fb53cde0a68f2180360034766c3ab074e18249494ecb802e00348229055095a311407b8fad029e3afe64191089d6f05341de801b002e003475b84ad07560e9c07d80f70cd618247484eb780b23adc1e3903d1e3615049354eb79d6e411478f8541023e3dea75bc53f0a963c8408f8f7c9d37405429f9016916b4a1c45a86bd116121964328e8780b63a141298e9a9cdf200c22b881890cb0ef4052809f251e0f1c1e488651d9a41d47674865a51e4a1c1de8e6f1ba20f1c04f805b00b238fc7568e87101e047c736819d06b20bf475b82b710c939be1de928f07860f1c02c8e6f0a7e15047368ed50b6d30b6052809f002e432c0a38329185a464a73dc01b001a175c1d54e6fa4f6015c5bb80591d96390475f854b0a8a39bc79b929b081a10bc20f92991d8e39641b6924709c213cc1f584a30ede311437191091cf54a6e052809f08e94a6620684311b6249be0a9926ea52f161466d528f80ae016c66e825319c122a645286b511514a1e29992869aff0f046bf5287a50e0ef4052809f08f24a3a94ac5570b1544ce02d80572266350245cc5c70b9a22e2949c017001a03ec07b92918cde3a42947c05723e24a2e6b0805700b6094c6a3452d89e214b2943d1f1077a4a1c94583c322664a36052809f00b611e4802cfcb04a64012945c0a5013e016c23c92899f9e402612990089eab01647aa82531e113d5608f82530f9e3d5240fc11f0b6f206c35a881e8b6716dc32b85b2a50f47c4942c3bd1ba249fa941c60d212d4a0604f819ca4ff016c93ece8704a63a7a93dc01b001a19b433583ab17a9404680883cf0786407a808d0110792406293cd01b24ef0f0c80a4c45803600346225275877a3742939c173012549c600b800d02d222ac19280fca4df00b4903807ea1eb13cc0a34f3982ae43d26edcddb1e7205546f34ddb82ae05446ed526d8c8e190425c526b823e3dda8edc50b23b549a635f881aa4cb18340488442a3e3116c8f8525f84a6356a928c3290691493e1b683eaa48f005c0a388bd219549161aa834a9a1f0a841978300911f222c1d9888e998332fc66c8cbd02a6335a65fccbf198205546874cbf82ae054465f5243837a15da920c581075147c635f88c8a1eb01fc87a80e0a33b45846b540038012000c8ce51e780ae34cc1e28d2a9e630ca47985191870e1d4c37051698aa215c28b0c3c7079a404275ed161078e0f3475e516180ae33a41df8ce69c5f016402b8e2ea293018c1b48758a1e7468403f50ef8f0a41a622e8fed8d86117a7ebc3c7078a364a7d8c60b0d553d361b4919098f731ec1484e2f825238bc7a68ce31f23048466a4f4d80b2015c0938f4b823233fa717c0590252015c67b8cd9023a349242bc017001a03dc19980fa825304a4095811f024a38da094c1291cca048c7174129823604a476f482f90ae3a444174f479a1204646764f438c06) (ReplayFast.packedGroup 6 0x17c36f910d1c0a094c78480b9230237448004e05877a22a46c081fd005e034c02d80591df23ed405c805b00be1b7c8868e0504aa3f1a702c05900b63be46e8cdd10562041a6e8c09f06b20d1c0cb8301065247726c0c05b1b023f44129900a9b03016c1e892888db71aac1ad86da9aff0ef44544d659aca0f341e7904c9acb40ec1e8903e9ac3027c94081970a8e45aa6aec3cf194135466a88f671aa2016c1298f609ab7125c0704d578a0210fa6a8c2a5029a04942db416b813e005c006816b1c42024a6a1c15700fd339e04f800d0476024a0d2c1a50d99332e01a815501c1328e00d800d0a0a388a45ac157225122ae01a8f38907b04642db47f78b120a8633184b0829b0294150809f077a11e40a641e180ae34a469783bf1a5505360a6805703c220f415083bd00b60a9425c8253226618ee1df8d468973356c1df8d60854b016c02b87f6854305340f08057054a0a8431d8eb700ae12e42a5880384a6348a25cc3bf00ae200a150c2a5029a078425c83bd00ae0a845c78b8d19c635ac6b483bf06d235bc2a288b5194622ac6654ca38dea029404f8057002e00e412f825908ea359c6a7840d00fe053c0a992311a3122d602b8d6b00b233fc25a80a50ec60eec2c9859d0c4e35d2150c2a5029a015c150863a915722ac3558f771b0122ae052809f086611d2451c05b10cb1a142da442d84a610b242bc3bf1a1121161e28d7e907b015c75e8cec854307840a682a500ae497c25c81e1029a0a84152483984a635923f9c2591aad0a861df82a1077a029404f80570032094c6708b891aba358473286ab08ea18343028223085b09646a642a180b2015c21682a104a633f2216c0570782354467342a1896a015c00c82a1053e10b40fe8cf119a63d5442b8f770652133c6b28221107a08bc6ab442d80ae09046c081fd19e10a8625a8511085a4a3c15081731ea910b612986a700ae00646708d5b1a7233241508f551eee0ca4216822110c910b641e8e05099e163c41c838110890a960a681e109720ef402d805900ae005c0068d431a7e33e466e8d41096a0efc1e08d471a96151415282a110ae3ddc0fe80f5099e3604194883d116a34f2152c05700b62e0c5c280a5013e006435584750c1a181469e82231a9105361de80a5013e016c02c814d085a228c1e683cf054a3eec7428ef91f9e30e47e88dd11cca152c7b0811f0fe61aac23a81fd081a10cc7658fb48fe7016c7bb81fd1b021fcc7c68df904663ed2152c8a3006610b40a680591c623bdc78385330a8a152c7908ca31d523c4c64586ab1d0e3d541528c55066222ac6c08e9d1eae054c7094f55802e003407a4e8780b23c4c0a78e9c99471514743814d002e003465186ab054203d40b48d0f05623d52790c2531ecd3c1e0528ef7013e44da77bc8a3079a10b48044e9d823e3a26641805e9ccb005c00684ab01ee142426f4e3191460f3421683bd014a027c00c900908ea1834302822304a609647ec4b9984660202454c54b1ba1228e0f0842d00b63f241299002885b0f1c1e181e100b640141e181e111460f0c0f0842d0a9616dc08f805b1ebe094c7b248a380b2016c3ffcef704a63c1a216c3c7078607841de928c83c30ef400d800d03c20e9c25684b91732029404f8059085a1ffc1e384751c7e12d445447ff877a10b4006801b03c2015c1d384ad173212e402c8cd5096a222c1de80a5013e015c23a88a308ae33b2216c00d077a006c0f08057074e12b42518b9909721444052809f00b2133c26684730d0a189c3ff8ced19c233cc2168631117d1ffe02d83c724f910b602d805719ba167467941e1897214441de805903c212b426d842d0cbe1954266442d877a1ffc0f0c4b91732016c7328e3103c210b41e48e8904a63a82216c40d014a016c02b8ced19ba33c420f859919d61cb41b6875b0eda0fb413085df0c4a33ca0f0d28f085a12e45cc8e651e42016c0f08e9d086249f274ec05b1cbf367c6e1c2531b4507862068e31096a016c93f841f0a9607f472f8e7f1cc639dc74e811f221207846e14e5f805a016c72f811f04a6017c73986e104661bb40404e5f80b6094c72f4e9d9cc63a7473b811f0e5a1bec8844e3180b238d402c805b04a638c2790d2851ccb2e641e3928e916322c426788a297332e647434c2d86b6058c0cb4b9980ae2e641de8c2c9c0b01643318657099930b62568f20913f0ca40a3442d877a14ec052809f00360034216889f1e5239941d3840d086230b47548e131c0a11e271bc7910e760a62702c0571ad62e3c2a58e051eda1aac938926f1ead30b661683bd1cca3e82616c89f077a006c0068e65074e107c25c80a5013e016471b8eab096a11e42a58e2f101245fc616880b09c6393a732c89f077a12e4052809f00b212b47548e37096a3e8c89a8e649f47016471b805719c6029404f811f1012133c23c489f80ae227c2568ce31d520f1c756489f80ae2e3c1de889f1e423ab244fc89f077a015c1e38ce31f43015c5c78f20913f015c5c783bd1f4110b602b8b8f077a12a444f842d1f433c84754489f80ae2e3c2548f2119c510b602b8b8f0d4a0ef400d800d09520e9c29d8501248e1094287842d0d5212e42888059002e0f1c1e48ead1e2a408c7ac902b01fa12d42718c45054e227c333865b09993e1687b8a869efb07f401b8cda9ef712d445185cf1149)) (q (ReplayFast.packedGroup 6 0xea42ab8dd90b161a1c14f924506020d6c19783231a42349c04a8145056e32fc4134163877a14ec08d84b709521fcc35580b901a6029404f805b00ae200c2da855f02c6133c79f847882c70ef429d811b096e12a43f986ab0946016c02b84dd0536029404f801b115215041ad81971ac2058c84184f50815200e2c987f30a76027c342868709ba4914401835b032e3a44180480380b6015c6908d2f1a4e107c29f82b71a5a466c69844b78fe614ec00d800d07560e9c76684b70aae228c26d47f380ae3e145be44b780b6015c11e842d0b32351c4548d20885b225c06d80d9105d08f602b8d91115234ca0d2c83d029900ee0a681a5023239bc0a681a5023247c415283c5078e016c02b840d02d600ec41c416b806a22d201dc40d029a069408c91f1054a0f1c05c80d3077a015c01d839d0b0a136c25981090e061b3c3c2871d08c2061c0c5814f02a209a44158d171992460c0b582ac807705340d2811910360ef48f8880f054a0f141e3837b0172006c00683ab1022077c1d884b70d221f743d7842d0fe600ec11e880324661c64360818a9007016c02b8d3c847b0ef4651853b00b6015c00c8253170a331421b86ab1a92230c11e82208fe7016c02b8d3504a634e2216c1b70aed069615283c5078e0ef40718057034a1fcc212853b013e015c00d800d1f0a066479f842d074e0ea425486ab0b02182c04b8cd2885b3e1429d805b00ae143c21686aa8fe7069415283c7077a038c6518823100614ec02d80570fe610b621b842c8fe73e1402d80570fe5200e07183bd19460a941e283c70a76015c00d800d0752222c4018cd291173e1404f800d1ba2025c0c9860b1ac1200e1de801b001a0ea40718f85054a0f1c29d805b00ae16043f9c6ab06b63584216ccc504a633220d2c2a5078e05340718035034a1fcc61684cf100614cc1de801b001a150421683a91116175c447845711620ecc45f488b878a0f1c02b8d8d1fae104425a888a885b01e41e384530032420c30686050446016c02b8d49085a34f2616c4a9078e0ef429d809f00b6015c00d800d10463e140cc8f3f029e1aac61683a9081a01fc377875d19fe177426e859309660eec1b68d4504a6357a67fc3c5078e016c02b8838985b0f141e3805b00ae160441cc8391a951fce1de881f0fe6006c052913f029a0a9407181a5095214ec35583c700b6015c79f829a903f029400d800d084e3d0c1d447f3829a0a940718035078a0f1c1de853b0172029402d80570036207c8f38d4b0a823f5c25a82611b2a30b420285f50fe530b62138d5a903f053415280e3034a128c2548035078e0ef429d80b900b6015c67f8541185a109c6ad84b5103e358a616c01b014a44fc29d809f001a0ea4201858109ea30b43554cff854a208e1e3880380ae109602d829b900634820d2c03500f20f1c22983bd0a7602e400d800d07560e9c7668cff1a8235442bc84db0966356c212801b014a44fc069922f0a9a130426285210cd2491c14d8175104606926adc01b014a44fc206809f245e0d6c0cb814f1d2201fc18086ef05621b3c0864d51877a14ec1e3801b014a01e467f913f001a0e9c6a083c5013e016c02b801923ce352c917835b032e0cd419482210fe535061de84de99ff0ef4766801b001a0e9c229908309bd11e623c8d2e99cf13c40a34c458a8a1aaa186c30d0471230e35186a7013e003419388c297db1304334463b80b6015c31d8d409013151423c419b8a76066a3f7c3c7079200bc05c805b1ec63e240fe8f5b03421fbc88483b124051fbe88486df221a04220d2c0d300ae32fc0ba87ee81c7053406980e31c5e015c15283bd00b2069467f83c711523d020d2c05701c6053408d81a481c7015c07181a5834a35620efc4cf1011069602b805b04a634fa0cdcf29014a027c006843108e648dc65186aa81c70534017805f054a0f241e3814d005e0ef4052809f00b6016400c86df0dc21d4437680e320223f0c78b902b03be152c05c8473081a107c21890271c320db41f68081034a177c11582231fcd038e36f910d0dc20a941e3814d00b236040ef8bed1e2a02e4071819b0a82451c814419b829a0a941e380591e2a02e41de853b0dee1bb4017801b002e003462283a70752354424b84a90b02385c0708ccb029e066a622c017081a109c21284291c2e01fc0a781550337066c6ad8f5881c7053415283c700b23c5405c805b1f7e1b8437b86df005e0ef400d800d20460db491981a51f3a3f8c6228585092e12a41d480e101c6053c1468ce71e6610fa5f6cd811afe077a366d031204a17847f241df9c0a053402c86df221a1b8415283c7005e016c7b78f151f7e2fb405c81090762077c3664e05877a14ec7948e051c2749a44074e058dca1c7c02b8b8f029a016429985450a7e1aac7028edf030e055c0a88dc102d63b62702c14d0dbe443415280b91c0a451c7b84e05829a02e436f910d0dc200bc152805b22622fb41d884b50d9a077c7e04d818dbe443415283c70786053402c90151e2202e46c0854b1d363dac25a91309b030a941e183c724ea40526adc87302890a96152805b1f76094c7fc4d51813e006c0068095074e053c6ad42a5829a0a9402c8d51023636047844dd1813e00340cb8199012602542a38437212d360602c805b04a63be26a8c2a5029a35441de88a91b0207f401780d300b2) (q (ReplayFast.packedGroup 6 0x24a785c0d912013c26325864f0b5d3c1e10791b09df71ea43b04ef981ba384c90c4e0b9c161ed277bc2710d021b4276fc5550c36168276dc5910b160e848e34ecd84e20a42765c81305313af634382dc9d6f1a1c7114e9b8762203a748d2631b9d3a2634785729d0f012c04d4e8584e20ba414848bb86ea22ea73dc2931c161ce2737c07b083508de0de807b046d39961918281068a0c6a71bc687101d38c615c87cb0ff938be40982969c271ed43db873b0f1e384c14b4e2383d216d2710c1cf048d384e323849e9c171e3c250456986ee15a2702c0dd070612826f6c13323d9374622284049b2b1a142d74d8f862219a26c6c6972375362e34285b89b030cb4127498b8b9217344c54d7f88161114221482380ee00a407a8822963b145c58e4d638a160e7c8e04d6185fa0b5a550c0c101e92a7e55086bb0d6a2a7a550caa10d822d326afcd5b0d6e1ad458b4d5b96321af458d4d519452354435b86b516a535465148b550d7a2d5a514c6b90d861afc5ba4a279aa2289c35b8a289aa31ae43618a40954b1afc36086b51549352e012801501f52aa63608aa89a93123c0144d4786ee102a6a2c0b302f5350e85f90ac9a831e3c3da4d3d8aae175c2d74d3585b6031c0a34d318fba1ccc3c482930c8e1272696d0590f361ee2690c6b7148533fe0e7859099f3073c1274cd39d6218c47564acf8c2a186c5674ccb81ba036c4754cc5892219a265fc481235e1e6c24d4ca38922043c8ec4b5b8e6a1e7a558d1b3217e24222d0c3b30b411fe613987f895472a8c36286c716b52a8e55886b90d6e2a8a558cab10d862a92636c381214918ee31d8ad497c30ba43fe4bd38742075c2c748d1a24e1adc35a8b6e919b2f6c5e986b117c1232646486b70d7a2342464c8cd0d6a2322616c6b50d7a29025f9ca430d6e28fa5cccacd0d6e1af45214b858742110a5a7cb510d6e2d3a5adcb550d762a8a470c0db01ba2382569ce3709412b460d78228959b290435a8a3e958b030407e48c3981232e429a8cb4918306047cb41e18b7a078245fce0b1bd922e6223852e8e47114c391453b80e214ea14fc607053d22d605d8cca916300dc5cc484587922112438c66d10e122a62df9226914b11fc85c48a3806a465a3e2c0af0f89207e281881e902313fc40848a1806a350a44dc50f24c9225e0569236911f140c8e4488b85fe475a42dc253170920f630191ce907317cc636482f8d2e22ba415c04b03b5209e2038405090e208e1b784b08a6f14dc0c3481f828213da40cc1bd046d20560c9886690230504254480f85020b62405c5590c06162a402c66705b9200e1ac921c900302b404c47ff889a17d431147f3870648623f7c67f0cea19ec5b647678b9617142e78b5a8e470f1c6b246db8c762b4c3098ad68c77185c30a8acc8b6f2b4c1bf8af28b4716f42e585c915a1167e56492231589017e016805e89df033c277453b80ae02a4842452d8152463225cc04320f112de27e84a9890e13d2242c6690fae11e62b18028885b243c48082e912c510961b5840f07d50f761a6834b064642621d8c1af0445017e902805e86b700fc1e5856f070d0ade225852c854b031c647416582ca3fac0a3429f843a091a0f0c55123de185c2d141df809a024a0d2c04707ba01ba0cdd097032d0536287817e8077053401d82a503c201641e392750349053601d82a5029a077c0f0854b00b2016c0cd8edb04a63b720cdc3c3077a016c02c829f0ffe016402b8b7900b6066c6dd82531b7d0a7e092802f0a66055c744429b89c6341a0f0c057007601640f041df80b200ec02b81df03c333f402d825319f106fe3778723037d077e01d82a500b20f1c785803b00b20a941e3805b04a63bea0d2c05b1df6094c78540e38cda137a052c50b096100ee0a6803b023616da04fc6510c96133201dc2a5029a16dc08c803b013e0294071416382c20252071c63b00ae094c25c40a580ae152c212409f877a137406983bd014a027c26f848509621434285819908e6078201dc14d107a053401d81a50b6d00ee14d80e302c600ec1de82a5029a22a40fe829f023639ec709811b005e02e402d854103be0ec425a8fd31f5a48cc36f8bf2853f0ef401d88a910310a6e07187f302c60ef429d829b053e0adc26f8f3f09521aac2c085dc856f00ec1bd81630b76053408d83d30ece1f8402d83bd1152015c6a382a50a82363c25a82b7099e2284452859f0d210ade1de8ca300760dec0b185bb029a046c1e987670fc2016c071853b1152015c6a382a5013e006c00683a71d9a10b4355859f06b61a440cb889b0666036c42d429f877a038c3f9853b05360a9440d88010966384c65181df1d9a1b6a14dc0e302c616ec01d837b054a05341de801b001a069440d8801102a12cc33986910fba1f843c4876707a6384c0ef91f30fde201420f917f101608f6240849a834b016c02b811b0535058e01d83bd01c60a940a680d3014a027c02d8057034a16dc08d823d096e058c14f8d211a5e166446088b9073a11cc267853f114212d4698429f877a016c02b88a91a8e166446085cf117d058e08d83bd096e08f405c80570b26058c794881f1a5e362c1b6829f099e15047bd8d8e853f016c02b8d4709ba4a042598359077635e43af82b7212204320b1c11b077a12dc25487f30a76027c02d80570036005c00686ab02c6) (ReplayFast.packedGroup 6 0x283a54dc3290f1608f424d8d510a4e20ec7da4a999aa2134c24d488f9aa2149c1948fb5153e32fc35d8a988f17126c11e8d510a4e3e944ef8b1515be2c0c1f4878b08a62a6c2698abb06fe105c3ba87ab243206dc0de8af1142d1e2e56f8b150a4e2c0c1f48a9b0326205429284d3220a101c49a83a515760dfc81c8f791e3a41041e38121078a35f480982012085149e290888e847b126c4688b01243a149c6a885531abe08f4235880d0902203c1c0886b0fe613164f981bd147d08f66a8852703263e942848329102a144426284d3220a411485f8133047a2794511894714c62b4c560423d8902139c3cf8707047a0e0456e8a530f16282285fc877068a473a580d21d0a4e357c406866f1aa20ca47e388c9120e12046a88329102a144426084c509a642fc09984e70f3e1c1c11e8381101f2b7435b8ad8901b20ec5a647f3a30208f224dcd510a120ca489b921d03262c0491387f316622bdc5b98b4708fe0e0c28c849b0f0e1e5c27381331cca29bc361895c8fe70ca47da87f3203a04cc4078cbf07062794590880d1445203e5738ae3141e2d3c28c84e70f3e1c1c6e7892c8fe735440c985090652203c91c8cbf07062c8423f849b0f1a1ecc8fe87f2a4732b9c571892d14ae14643614fb59f6a2d3280ecd510a120ca480e8f64a44f354489b921d065214240a09238960344dc90e8b0116362c5456f9245026605045818b4f0a320fa483087a10f8646c41078877244d49166a88509065248e68508f6515e24072406c47f037a203289bc8d1243a00643ca9239169e44dc91ec6b7166544de2a98d5103261424194867b0a32357c35b923d173244dc53991bb868a0d8289bd13704e21e7c3e884e70f1e04cc8dd523d9aa2064c2848329101e257c3618a72a473006441dc6b716911e6e288881508d6136a3cacd51032614241948b3716362d345ba847f10d62b7423588150a22258c3618a77101e399452181330f36373a361c47f0d06041436184bb02661e540bc8789107548de33d867d14bd1e6e3cd84e6a15f06f4520481f814214c200cc3291f8e35440a08f65215e006405383f10a46207a913ca5b0d8624d2911c381156d2a6e54d86c5162d2d3e2408483160127e60768b4e920f11b423380a6911b223483048f9920e27e417688f8a17342e4258518da31a0a42717c1bd1c5e4862320c6410ae511e62b08478903b19dc40e52058ac6079c2da51fd836e2bc28f8d05d23cf0e3c25851e18f0a1c828eecab305de258a49cc7ab0e6a0a6414880d30c8a24e425851d7841e499a293c3291f8e05042938f64a39f0ec417051c98386074401451c78d0e07a4855c5610b693f262ec85b48f1709c433e878a8a4f05040138503111e123429384f91f9242ac2024fb5997e2bfa407c27b1f4a0ca443b834505f20ec440786891f694706393845c98f71d443754b4f83a20ab240ec27105d21b4440e856d0fb60a442b786908daf09c41748c7a8d871a0c36b46b9969e1ae43618b60a04b409439851bb907605e28dac27105ce3a423e5c7cb0525465e0928d06a31b204c90c51819a8248628bfd1b5082d203640687f2a2d7183c3554f67890221aa407c2811ece203a435c5cb10d53e9619480231f490236046814ca27f09c417380db052544de13886830f1544ce0998178a2530a247b25127809e41f249cc37b0ae9145628a8517127143de2a985e4a17f1a5c91c8f6487eb0fd47d0442b885605ea85ccd63071e3e8285bc5cb04e20b9c85ac1bd1069420e3998704a0eb113445d840aa0cb46bc82cc88d0bc54156286814124b93c1e1f4841695a70e0406d82e715a532fe1f48383047a32fc3c681330f863c1c84c4ad3837a2b4a827cd410aed407600980232039412e1388481216d41160bc817b207f012407d503d81b62b4a15ac47f056940ee050852e8a53113c29450298896101a247c48f0cd1409e2228406a04b1e5c273501d81f6400280bd001009a05f2808c1ef0b693a4606d8e90a017112c202500986fa4292803c5570b19401634385b4a0071f74348500182f205f405580969fdf12048304feb8026009c1d34fdb808e081a7ecc66b0aae47f27ebc1d50b213f4e2ae81c50b1d3f462ed8588970b143c304808d17093f3e2878609002a02341d08d7e9f9b112c2974fcb80e201dc04e80a324a53f2600c80a69f8f01cc00f8f6494d719c433b867314d53ed61a28fad82260b5a7d4c6250b5d3e9e18d831d00ea3e827d2c13d1ec93e8e05085289f430a1c14480289f3b01cc038817c9aff35fc2204f9783aa1632436c3790051206e442886d10360b9c01d4f8d86de10127c2c68703d2155c2eb85b09ef704cc8304f778cd6182445e4f7188ae413a7b7c9bd07c93a6e43b83451d3520c614887330f29190632088309edb01240494be181ae2f8258ec51516393dae34385630cd12c9e28c8515164d3d9e1d883189ecb088c84c490785d20bcc4834f63937a110a592c51916493d8613880d705ce42d40ad4f5fa0ca1a427adc05107513d6606987fc9eaf15740e2858a9d973b2c90c44858d0e12127aac4ff090e014c7a1c04f09613d06406886890d70e04435880d901a1ed279fc47f1641022628780889e7307b41014f3381b61272794c4810702126a45ec69711793c861c191e09c6f07a471b4f15938a278c08288f69e2701ec0ae4f118156))))) (q (q (q (ReplayFast.packedGroup 6 0x45e2901d20300c51f2e13887cb0579489e04a824ea447182c150858e982b48ec60a4cf9865a33e20f0c67903c147fe08c8f3ea38f17648e34bd38c1a2f4a8e9c60923a50a7e193829e9e9713f47a548258a06209259dc60b16752c861928b20a3fb02fc089443d87aa48b221dc43d0d4a10ea8f8c3cd226300cc0304929823e37341e390912262001c0008928a3bb014485180f6a39f010c03751bb8662072c15351818b123d5c1cd516b81ba27321d3c051074d443e059910ea26f431c7cbd0b313991c4624080d9093a1c448634dd9850a0a0c3438dd90aae471c1cd8f9714f5444e114824ca1db01c403b8440a193138c92750bf94f62c0285cc2c50cd142de32c865b01a142a60548096a13b156c1c98588a087049408c8cfca083199432b82daa03b1c2c37048858ce222127eac5ad0cd1240e197819323250cee19d89029f4f121c24590ca967715740e3858a964f05fc0bd80c124192ace02880fa903b0a148654517964e145c59d433986722aca3f7c029027a3e9a247c689091d07663f7881c81cf07640734fcd84f247fa11ac21504693d2e29091ec9a4b04a46928f4b19c5221e44385e49f8f43b40704fb5a2262e2a7d2c3b3166d3e6639d87e30d213e4e1c9848909613e3e0398075213137be6f78f99045e3e4a701cfd51f1e08cc7014f6780ee3d9a412c13f104921be246886e9f3b08541834f7980724272598c1a9044d2c8613d82a88f472c843d18b30949b29340bd4f6786de00a27a0c4090ab60dbc2c74f3f8172042278fc37508053c6e02c80cb1a9204526bec4b1099e1964333848b20ba069c6b5c11305b921f6333866510f922163f7888481cf0ccc0734d639f9a13e2597cb2f13ed0ce6549833914ed0b7e13c82de998b09e443742df85be0b5a4f7c503092a04fc4f78b4fa01613e24f7c50313de13d4202813f21192c0e5a78f3f1605039e0e48ad301cd2a7e3438a7b0cd1289654f8a2481cf039c1544cbf805e01825cec2dd168f032c3344b2f96e608545494b2d878a0f446b54b018d123312569c27d04fe00a253dc28314f51f9e02687e694f70a140144a51888e11ca512ca7b0682294228bc517164113ae2758a24958303c41574a238d1212441428668940b02443fa49498cce0b624a2c949128a4774521494992362acc1798a04928b0bc4511493b8672245a28ac515128a146449d49439292144c4a14aa980a20e9c07d82790fad2a7e19e833b14952a6e06180c50cd1298e30386930d5529163389236943f0a1416c49ef8a0613ca4f2c9090676350a4aec27304e22912418c08702f5209624a84f4903b19cc597481b8d6a2a4236bc5090d5513ae50f848309d510ae30386930a12425a0a6c14d0d8a1aec4b0414d92321adc48d403b8d0a16c200ccd510a120ca434b814d0cda1aac3078d51065248740c991bb1aa214240a6921d03261a5c33683290d5610ac2678019007630b446885530d6a1c0486486d70d7a29d236bc1bd0cee1b5c35e8483166910ae243842a80331a5c6a88509029a19b4194921d0d562a6c00c860e8f2b04144e143f59e3e340c1e38f1a803335440c983292376354426a881b0032142440e83f5099e1fec4838825102900666a884cf00321e544f78b4714de2dcc598895d037a19f413882e7106216823cac4d513ca1e5453186b714e60b9c4af4a6394ee0b9c4b147958aa6133c26a880f0f2a48dc35b8a731666257c13885a109062e723cac9f716ea29dc2e5879493cb2d244f28a63128e42dc5604a9b80762e6236cc68309060fa428c86d90b410fd63338d6302820fd2430c55310c12a663388675166928ee338867714e928ce2df85c91465288e50282f5120127e635e8aa88f8f3544194848702823d9401387c6910b19e459647c78a1220443e384f8904b14c4225888487eb199c41283f509f10bbe55782ef12bd2216332866701de12b443ec3791f4121ae2078be89077154c2f1481d8cce0ca47ce90b88f37082c914820480770534194827b01e20aa417f803a8f1717045b4403b829a1e6c13d832901e20ab415482e31f4a3f1c6a8866d0a121a5c355860f13f21e2c26a803b0d8221f23d1c3e915c51e6e0a683291aa219b428486970d56183c194827b01e20aa417182ad1f4a3f1c6a8850909aa27e43c5803b11091e2e0e191f1239105360a688d08b4314642d0414d829a1af435a878b0f36223c53a479b829a357c35e86b51aa21e2c0c9850906521a5c3cd86670ca609ec3558a410c1e1e8c215848116951e6e0a68d5f0d7a1ad43cd886b148220745a5479b829a357c35e86b51aa21e2c28483290d2e47543078019169612043cd84d310762b6a3cdc9610326142459a879b0d85223e6a88193065246ea435c1410032407241dc3810b9a3d0240ec4810f47154c40e479584e242d23c5d21b02991e1e8e482a68b43120c854423d8706488a0a6c23d0ca6354428483290d2e45ac13d814d1abe23446a8852709a616844068481101e0e0443587f3037a27ca2d0ca3b147e288c7b38a08829b0a04329826f0cce354428483290d2e48740c986ab1abe10ac4688d510326142419485530f2a48dc41d8b4f0da21f443c387a3093a034c0a68179086604cc92c881488570ca40a0842b09f1126e30985a0847b23443c5849b047a0ca44478a99153632fc4ed8ab707021fcc0db81bd15e2) (ReplayFast.packedGroup 6 0xea455c88e519d233b466a8ceb0de610447ec8ae507662bca472c157125e38fc47282b10de524be1e38e3b1d82047c208892e9573275403d8ab89bff055c0a980790302393c1aa8dfd9c9a09547334df98d6a060425684cf02ae054c0d18df91bea371c2678dfd0cee19d417e8a609bfb141425684d50a9a1af456d8dfd1bfe37ea6fec37b073a18145b08dfd16e137fe0a78079003637fa6dbc0111b6d37fe4fa807b15f937f62a985cd1ebe15c26fdce531cae0f1c66b4df982ae054c6dd8df58d7a2582184c277061137ce17488fc9bbf26e44e689c89b8f36ec25c88d71c9d36ee171812b0972235c66b401b80e6182c3068dc70752006c0128dba9b8f01cc00680111b77051c29180b5014d29661108cde91cb3b544f88e3e9157393446b81450dfe38d405b89f09147049c25c46ffa4de410c67045699c5a047c66b44b9830204a47c88d24890b014c014839325190a3e16782c706c5068e0c0834f06f61414299866d092e0174023907b016202a42a684d5099e128c25689030346235c08b81131cca0bf41428023004a02dc1b283630d3a0cac19682d3059e088440f8b9d09c213e424282050af20ea420683f90ad2169425c8df3114609447a48f3d051e392a25cc6ff0972228e0a9818902721c2c38d44b989723d4409388aa890b15fc94641a3a0f602c426a80a9095a0d3c2998497090a07d410081a31146239452c8dbb04c239fa6ddc21904c23bca52ccf0d04323a8a472c25304ae3bf410c8e8a91471bfc1298dfb1b3e36ec6fe8df91bfe18c41e2811912411bfe70782611be9068e0c0850520f602c426a848503f60bf40fa80a9095a240c267854d014214cc336849722221bfc47283550d56207c8d684f1048a228c0d18df31c0209646fa49db9b4627661288da0914718148fd41a3869a0c0c1a781a28f2b23d43ca89e08de73c5403d8a59125e041457241a3a3f6177c4ed82190de6068c77882531dfd1bce77682511ddd086605c89d88347068c11882190de6228a4edc9db1b82094412c8e7e9b833a542088e9293b7370473a8e8d0466276a6e0cdc10462276a6e0ce7304a639da472c04703f608041b086a7064623940a4814509e2355c6dbc02507511bfe0c0850520f602c4050854d222212b425184cf0dfe0284282866d0d4e207c27c922f0bd6209a37fc1810a0a41ec058804709aa12142a681fb0946133c37f48e5a50a46dc31146ff8142207c31391fb09f24a1420091a7075112160c0850520f602c402384d5015212b448184a3099e1534336849706ca0d8c34e83230dfe12146db88e5069a0a140684db79b6e4a8c6e08dc71bab368c6e5c2571b69371e0a88ed09b83375412b8dde9b6f371c6db8d971b8236fc6e58151024e18c4473448583020d94191836322861212768c8e90d7a239a4ecc11902ae00d47e3818a890b125c023907b016202a40c085050a9a135426784a3095a1bfc1b28323065a0cac34e86a706c6240c02b866d090a02dc4728f051da631640d48ed713b202ec76c828f1da13c164118f709da7011c02b8ed29daf02e405e8e4d04ae3972769c0a1103e0d3427c81e5254e209c2068ed3233202f472482531c993b4e4ec80bb1dae094c76948e5813a011c02b881f069a13e41b78f6714f63dac8914485892e011c83d80b101520604282854d09aa133c25184ad0dfe0d94191869d06c6027402b866d254a0dbc472834d14f60344242912291cb141483d80b10152060426784a3095a125c023854d09aa1bfc952836506461a741b18903013a015c1a788e493b3484c71a48e586de14cc3368497069a29ec06884851ece07944ec88e51c6a095c72248e591ca049c78282531de94a9e2fd86650ace034441152a5830215347b8c4f9103d1bfe0c0836506460cb434e86a706c6240c1a78533029205142788023004a02dc066834d1aae08841d482b11fb2441c4ba92a50dfe27664ec89f102423a5c12b8eb093b3046447246ff8dfe27640938f0504a23c024ecce3f1c7a38d47198e45082218c411789d88dff239471f8e3d1c661bfc72248e59156055c46d88e711ba23ac7b888e4a54b4a946e38d971b8a37046df8dbd1b9618c409385e112b54a9695189f193e2041a951c1190242369283dc04720f51d5e3ab86f491af031c089428f851e049c0ab88d6a543010c07d529f815e067294ed28909f213d42c6929b86de402a934c60324d14a162ab9284a5330cb41ae528f9426080a8d3c3f9234d190631e864093b74a3c4ed529384e20ba4748528f8d7a2762946c05303b54a2e07891f6a513198c27a84f906ee402a7e6c66f1f994a1e32184bca4f70cac93d52858bae162a940c32b03a649ea93fc40109e549f617c90c2a4f70be48b150bb80a63d9a273d0bb09cd193603980b30c991cbe3c2872ea03b04e480e806086b7103c1ad527986da0ed293ac0bb027149ce8728221036617e2938c3570d5546668cc88a09ea70f84058853f14a1345e2fa86248973461c68b8e4d1ea612b425c526f824a047c71a526d8c06176c8db526b8c0e176c2ac81cf0b1549a62ac85fa895313fc25452658f121d92931c5d90b65497e3aa8386a4bb04cc4235259a1660562929c5f508092aae5558184a08f0f0c82352478a1a429a6f0c68905f63782922cfbb247312d47e0523782360464699522d84e61b428bcc0312466)) (q (ReplayFast.packedGroup 6 0x68c00d80350a660d3c081866d11ae10f400581890e361c2c3769275187a01f406a8d6d09c635c206ac22b06061ec410980d51aaa138c6a940d58442008c91d82c90229002e0d184cf11ae016409b8127020600d403c890300360d3c28285330cda125c68e8d191a3e0db40c4871d0e361be4376807d0456035400580e5033e08440dc828d1a2a3444110928d0b0e21ca06ac8d7016e035408a8c8f1cca0be468d8973068625ea09bc1a3003601e44818059006a125c299834f0432040c0c084cf0a0a19b40c6871d0e361be437680e1116a01fc03e80b7081a128c09b854d022633d40a384f30f2a0514169c8730bde33f41178cfa826f14fc8828d0919ea10446738d06820714cc1a78059006a006c09287e9031901660d184cf00360d3c282853300b213541698103005a062438d86ed00fe00b41a7853303121c6c376807d0456103401681810a9a0d3c29981890e361c2c5fe88ef11ae045c8828dfb1cca008c05b8137044204e41098dc104cf13841aa41038a0a068c00d84cf0302016426a82d30a9a01e4481834f0a6633b467483c519e2099c66a81030312237425c84b708ae2672133cced19d20f14678834f11ae045c8828dfb1cca008c0088025016e062438d870b0dda04dc133808300fa103401b92970751099e115821314b1040e28281a30036060402c84d505a61534676834f0a66062438d87210dda1e14081851f08c2020c1338ce08a3f01e44818ced08ae239a081c34f03121c6c385810119da33a41e28cf1020612e425b840d082233ac225893109c213c409c8dfa896f1c6c3768f7d00fd0b4e03c890305a626321aac44b12610b4e35a898e80b3068c00d807912060164169802d069e14cc0c48c9f0e390b4e29f84cf19de1354251898719d212d466a88d719ae12dc21e892f131101660d180791206133c00d834f0a0a14cc336805911ae128c29f82d303122b1c38c8cd519de1e9425a851f0d6a267a169c8d719d238ec0168e9c80b3133c0d180791206006c1a785330cda0b4c0c487190f4a016429f84b71d8641bc2b48ec080b30d3c00d85330cda068c26782d303121c643d280791206016429f8533096e33bc837856919d501661aa834f003614cc33681a3099e0b4c0c487190f4a1c6c38583bd16ee01e4481853f096e41bc4e88a0900b21bcc08980b70271282672085691c79274608f8ed086ab006c33681a3099e0b4c29f83548de71bcc1e48cef125f138c67546f39d9e138c7644355869e006c29981890e361bb40d18079120612dc3798cef1d7200b403e822b06a91bce497906f069e062438c87a50e361bb4016807d04560d5475a856989c6268435a851c86ab060412a825f04b60d8473f83551d190b4e1de8b7700f2240c66b8e530792396c29f8e5905a601645048e5086ab0c8c62c42d38ad238b425a88dc80370d5400d86f3077a12b426781a314fe053c0a989d102ae0d3c28285330cda128c29f8af31ca60f2472d8059157a38b202cc059022e044c16182cf059a0b4c00e8011004a2e74483857907512bce0a78157158d2b5676784b51d892b1e46b83bd069e2af471d83c91c862b1c279841f0f2a38d412882571c6617d47224ac78292051c4398011004a10bc9204355803612b426781a314fe053c0a989d102ae0d3c299866d19d2335c46b8cd50a7e33bc25a83551b8e062c38e87190d9e1e94084851b016e13840a3435586aa3114670825104a6095c66f8cdd19e60c540d785ed04512afe2c2928c957348ec1104a7f830229fc1b14ab7888a11d2558c023028929fe267853303461bcc2568a7f11ae055c1a78ab1156e2ae46748e3b157b00b408f925495732ae412a8ce095730f2412a8ea0956f339475983c91d752ac625681f715623a641298e829563095412f8e7e94ff054c0ab8079030237f2504c2551c99274687c8b7a8de712b4379492386da0eda472c02d00c11bce00d815702a6068c1bd85050cda133c5bb84a309aa14fc4728873212e4754379839d083e13cc40786bd12422af44e88a7f140e2b1c55f8dbb0cea273413981bd1c5e120c3988ab115aa1b44107854f0bfd1bce49186f291cb006c251853f09aa068c267815702a61414336880f11ca282435e892094132824217815702a6053c2b489230c0e1e5487a4a09885e004401283a90c16248e35e8ab500f62742472c42f16ee235c66b843d1caa045c0898011004a02dc06483a90b0e15f47298e470cd20db48bc82d51c911e562228f8c80371354472801b101d1bce4e9807b156d006e33685050346060426a84cf094612b447286f30a9a055c0a9814f00f237ec00d81a3095a133c47287951157258c35b895e8f2b054c0ab8dfb11ae371c4778ce919da33541e28cf103fa0bf466d879504663382379c15716ee06042a68153029e01e429988730d56425c8ea86f3115637ec46b814909e210fc4918dc711de0d54497cce104aa3392491c92d00f623d2477c11f1daa0f1c71d48ab82ae054c0a7834f1246282454089d31b76273439887452366447c11788aa8de7055c0c0854d02a60d3c3798cd71bf637fc095892291cb068c0ab81810a0a12b45bb84a3099e13542a68153069e14cc33686b51bf221cc35590970de6395c66b8dfb1bfe00b409588ef00f62fa2379c15716ee053c03c853311ae05240a284f10022009405b80cd087e) (ReplayFast.packedGroup 6 0xfb20f1c1e31b3e0d6c6cd8da306a639243c081f91b660f1429c8dfa83c7078c2cc8e2283c706841ad8d9b03c61c9472483531b4539261ad8d9b02421c7c29c818a9b7f18dc6eb435b9cbe02bc02b81f103f236746d98d77014e36ac6ea84491b5e0d6c6df4e479df617525a3c0c9168d042e87e910d1c8e0ac416782c11b2e3694091810a9c8f312c6d585930b520ee4720c3c91b6534462fa8d110a6138fe6d281ef1b3938ee224853f0a5d38d63eb92009c67031c8824e2d878a388e6d98dfd9bfa368a700c0a1034937f61298dfc94ff368c53f8df984a6367a53fcdf91b4600c403186df21fa38042c98d651b6a113c2268db11b5a49e425a8d9714fe383e16782551b4d380689d8dad089a372a6ffc0af242a32f46fc91769bfb07e46cf435b86d237e46bb8dd51b4618dc6fe844d1b5a375c8e1835a9bfb02bc02b80a69bf718dc2314df9878e0efc65e8dbf989e36a2689c1f1088a11246d58dad1b6a368c68981f91b65344e1b6862d168616546d48d13078247e477d85d086eb112c1ba4db99b521e5620f87949acb095c6d14d55a3a2211a512c541099926ce2d3915e92cf0cd4043817e92770a9c861804f01ed1fc62a98d648347068c3f8490f867624ec48d433b8676243a19cca25067125964b28231045a36fa4b2cdb9045e3bba478cccb126d23b64768e8d1b4208cc73a48ed9aaa276a46ac8d511da259c06d896491db035c06c89b291ab23c446a80dd11d9167665d8cab0b3a311a6fac0530759378e02480fc96270134335866d1625376e02880fc96270dbc5894dd7881e117a5a2c66b0cda004c5a24dc79b8e165c2cc8cac9b8f31242ca8c388e4f1c9c22f4d258a96137a482c00707690cee19d89049997332c785897a99ef12048e284e499b303340a248a38162473a094d1d5065e03e208ec1291a4a228c66c811d19ed37061e383bf1b0536ee0e2880a914f15544534d7983d2082a6b8c6091ae1127624080d9093935de41988d29ae3142c1ce90ec919f234c35a88ce99f3182c67c4d6d80e201d43ef4d6587d241642724d55846208bc73b4d5386463e3a20dc4190796106a6a6c607108534ee306906c90530c9441482b29a73196c33285ae9a6f01ec20e4d1f9ed2047c7874d1d8d0604149254d1b89063bda68cc5bb0792359268ac5bb0aae3ada469c8cb0d6e234a664c6650b1906e66ed81b8998f196c7d44cc3998e3454661822d1991345611782311a7121e60fa85b485770aec43c4d139b3a15bc6d44d118a5e342e27e84f89a13054c0c348c5895a0eaa43cc87925320aca43cc07500e621e215dc07500e60bf415d887986460c72396c53f20e50c9603a8073064a478a17bc72d05ee04ea424c849118a085443c4cc7998e34dc1198d4c9a0f182476d4cfd8c121622150c50b073a0a848e94cfb87e2148c2794cf580ea01dc8834cf38aba071c8e94cef974a28cc65a4ced8a6a062a675c44d0c4d30f661e8a16928719b43378a3f12862c5a672c0af245133861e38c1e99bf19ac66ec1e90bb9336e32986a30d3e01d40388f8f04960aca66bc6b514813356327864b1c45327e35a896094670f1c6554a2b946628ac2e18a2c991f16e42ee4c3d8706283a584c14f16112ff63228290960b1adc5824b7b80ca1bec93c4ab7884602b455b4b778d7a23f23bdc77b24f12c4e21483ac962310c48d24b09a4f210448794af388222fa2563c66b0cda2ae255ec5c312a126664cc80db12f12ae65868b170b7a2c4a53fc111004607b2504c66b0cda282452cc5c30b922c22504c66b0cda253658585bf1621250e06d895e8a2b14544a1894c861709cc10a830a93a319b419a917486eb0dd4276840a931f2a6c014498d8cda0b745ce8871022526260099080930f012404d4973839e182c2c54949a17e00a2497c48d1e3d126e2e2849a91df0eb426a83a8831314d40c448e38d4a1a9c0bd48dd89fa14240a348b5808242a23f4c04b23d51ec61a08277060d0d0e241882c83470d0c0d181551e691bce36384628ad318242c8451f884601248f544b98182031427a44b78a1a12c221ec2fb22c50d5635186a102f10d0e0ab81a285f31adc4b142d38c063f42164c65912910a6e019836b08264644031421985fa084e0f4820484230dfc2b841b9837236aa0dfc62521ba189a0dcce6b02a6394a0d1cde302a2375a01bc037046606fc458419f80620182005c4ad0015063601180f4804300841d441378d6a37d2093c6b502071af44d740d5817a042203eca9b01e9016605e813880370cbc0bd400b80b204dc09381a3003600d424b8533069e086408184cf001614fc06a88d7022e44147328023031a062438d870b0dda49d403f807d09c210341158355033e35bc2088d6c833f0b0c16381b9033e35e20dcc4111aee067e12d825f044234ea0c6cd1905860b1c68d825f1a2503561a7853301aa3422072c44b09e224c206ac03503121c6c38586ed00fe10342088d07089624c427084f111c633d2005c4a300b204dc09381a3003601e44818035092e14cc1a7821902060604282866d0a9a002c69281890e361c2c376807f00fa103406a8cf501ca063467d819f1a02095437f419f862a45ea0c6c22f0dfd03961158b790f2a0b4c8218255045e340467d91ad058a2ae206acd0b026649d421e829a8017133c0c085050a9a128c02c8137024e))) (q (q (ReplayFast.packedGroup 6 0xa0422782dd037e132c07d866f1365372e78f84031f9a352a6e1c17b003649426dcc5030a12438a6dac44f210a3194039914d00361fec28190e29b670e542b44db1906e3c726d7c0511a960eaa6d6c07912ca3bb41198efe9b5701e41178e029b53004c01180f69a0f008c0138feb1a0e0eaa6d3c2a3241936968fd85b29b4702ac04c4da1815e31926cfc44508051d663ac83529a9305ec02481788e97013c025817c8bcb03146a443078bca1d2c1834b598182051a5abc0ab0f17012404a412d81ae0b9c09690830ff91d9e28b8b568217042c3b3878b0b9a171c5ac478b8ece1e2c5af4d9d8bb208323c5c56b0ece1e2a6cdc0270441366601c8153241604e216dd1bf0b19031e1a28e65018e0bf416d4d97a3023d5c8df839b1fad332686785db19910ab62c685910cca1a9c1564d8f870615c21cfc39f01493596195927b009e49f2689c1e924c5227e44f831899db009400a80f4942b285406c80db12ed28564cb80d7142906be0d78e0d1be208b47034cbd935a035c51f4c778d4e0d7260ac46b20ed2ebe191835e903b0a0440e4bad8cd63ec259fc32f23992c061978323028929fe2af85590bb92816306847490330fa48bf8342861709cc0de830b042a20640aa829693b7037470e84a093b3182c2c74911866646e2487c80b25391ec610a87b0915304cc8d948098c0e08742ff47cf87f2455a2f9c0ad012516b619486970cda45d22d1c60d1409167e332865705b10cf630581cf25090cee19d890f067a0d0448844ed865e0d820d7c1af1fba08c47cd41af846608bc7ca410d865649f2085c59f1152168c56c405b8c42189c22685fe802f005c6d382551b45005e00b82b11b86367c2f98d97021a32f40858d9b023e016c6d180b504ae09446da8da11b5613b46258ced0b76164c2d68dad1e9a17dc6dc40179b86367c2f98d97021a32f40858d9b023e016c00b8da3016a095c12882551b6a36846d38dab09da06bc1e4806707721b7c59f8d9887730c5491891f52196140c4b3410b9b4609546d382511b42095c6da82531b3e17cc6cb810d197a36ac3e786df021612cc25a83b91b611f3e02d9215021a32f46d18dab078e094c6cf85f31b2e019c6ff81231c7d17ce3e78da285ab00cc1e6806280b7368c6fc82d51b5e016c6d18d77014e11246e542d580b6368c0868cbd101236cc6bb83d1014e27646d582571b6a17cc227844d03da36c46d682b10002383c6cb4001896a0b5493c80010ec61ba41a949d99b6636ac2c9810d197a0f446d1863704ae36d4227844d0c3e36c46d6913b0ec21d74365877f1bf643fc2998d9b033a0d3c128826d1b4208ac1d848099aca29fc6da435b88ea20249414353878e018a086cda3021a36bc72f8057016235dc68980a6821b36ac1298d9f03ea0d6c6cd87cf1b2e4a8c6d283531bfa36cc6bb805704ae36d44ec85351b62043484249d9878a062c8f08dfa8f9f094c6cf80171c1e0442311c3bf18ed17ce0d789d88be315642c745eb816611246c744ed9b4636cc2248df90b52189a1dcc44f2469078e2fa82288277138440f41098dca019a083c4630a6614ba067c5f10816101428084f4802f008c5d78bad1cbe35946da80cf03da005c6cb80c9019616aa00bc01d002e04ec6b28db50046397c06781ed0c3e029c2d48db30b2636ac05b81e3020e043465e83c902120414091811f077236946cd876303de1ba46ff8d9c8213451c0848db1096614bc2a0853f016904361ad81f5016201b46cd8da31b5e4a8c31b83c51241041e8858107021a36c4259852f0a82366c08f92a303ea32f20f1c01d002e04ec6b28db50046397c06781ed0c3e029c2d48db30b2636ac01280110e0642443b186e503c60f141db8e23077200141b683691b6212cc0318dad1b5214c42978cbd0bd613b427891a711de07c494a41e39b5e48540588d9b197a047c1e48066819f0a141588d651b6a36ac09d8e5f016e2ebc5d68da304a209546d08da70be60b3c16882c1160219a46cb8da5019e36643118cbd06b607c46cd92a303c5188e09181070f9e424401886e51b3a019c0f98e4085ef00c4878413b8276375216ac9db021904ee72f80b700460bdc224844f089a36bc6d58db11b5a04ec0f682b10c460b546cb84b52216276e849927885ab008c72f813b03da2ebc5d680c701960b541678da7182a394a311c3c71c5a32f209dc2f71b5611346d6836d089e36c42248daf1cbe02dc0128011002e00745d78bad0b2616a46d983c5076e1d6c385862306063e8409d85ab019e3662311c2f70b2611346d6844f1b6236ac72f80b7004608a46d0825b1b4e0d348a282b12336365a17bc02305ee08a44ed42f7803a005c72f802500222ebc5d68fa105ee188c2d5c5ab1fa90bde0128303016e032c24a80cf0922365c2058d991b5a18a42c98dab05ee14c46d84e5384b63682728c6c521fd393e3c2845c9c9b0efc8a04e4ba47608a24f8c41f08e9078e1ad8d9b06a6367405e89f10a6613741f08dab03c636ba724c5050961388e25a83b89b1f0f7c89a4ced99da164c62589da99db368c1e4836d076e1d8c3748d77175e2eb4128919f00ce36840158031035e312c6ce85ad0b5607bc6d281231b2e451478d8d8e94ff07e40fb81f30b5232f46d28da31b3a00c46d583c700c61b9438f862714fe113c6cd8db102560d4c676472586d6) (ReplayFast.packedGroup 6 0x3e82411c8c910450e6e464839a98cb23246324f19919246aa0c8c8c903213c564649084839323240e440a79192029a237c8c908dd00a646480289e1f232482e4bed9b1a2fb400c4ad595aa390a786cf2120053a263a3925d02f11e360de80dd217a1e343c887b30e760a5c14c86451d113c2e03c843a9e0b1834048824c915b0e8c45684b09593026c426804909612aee04d884d009617c211ecabb047a2b2277fc8c9092a49fc0144289851209ec07a4c3b919230ea3c3c8c90f0d04a635381289dfb182483b4efb896a3b0a779c0230436432a5a3cb470225126e2aa849a9dd334340958ee89de3048c0908d32870b0da41c24eef8c0a141c8ea4eed84e20a525e1c32f17853b6e8488dcc9b1f03646c74dbd870215446de4dc189fe477a6c8c0bd09c204e2431c52110c536263d78868912f05e444b817496a71e342de855124ad20c62a08f308f5b199c154472b831e20c210fc667092a087c84c430b8f5a1edc3a2872b0e760c2a561cac30b962d4a391c7231b22411c82647238e4637046c447f78c120e7428587f69db3104489e4de99bd205540a98e6c9bd3005c0a88de8980714b44de850718052a0654785cb15013b5e03980a6952f1a8c1b24a9580f6005a44fc89f152a1af454b489f8d821b1456c481d903a227c86549a19362268428c899e8ce319d43384949a0ba12c2247c48f12913b4e5b186b716bd371635a86bd15f936c634a8669092b12542498028906f20dc6d88dc5082a3cb260ac60d18293b3e318846293b315644ec4ec9895a03e2193c327043a1f7a44fc89f06413b1622692529b7f0f2c6df4ec39c9a46848be4ec187c63aba5a8c31319b12c965928b509d774314348498f8cda417a18cc3230631015e02b8043131d3a661ff8e989d73285447380dd11f93ad64d886b7135922964528b329d672ccc35b8b369c533fcc714822f20193a8e5b68b750b7a2d8a750ca7b21713a764f589f30b7a27a274cc4fd0a4613da74ac2a904fe0442749d09301a9382e1e18e0a9acf0cc40e582ae8c37186c6b34e0ba28200cc8c74d8f8706382c6c741df887e077c21c4e8d99da209a4ecc1cf13b108462e085510421159e2b381b499973e644e64021801e00824cdc44d080523c666588f11336035c50c4e8b803a03d2741c6650cc6139e08780d0861304d424084e70611376e8518dda9c3b1c548634a179c3a42f24ccc32d243923fe47f899901b2035c50b48ff926a23a406e88fe9cff32f44af4e719ce248dc7744e778266447a170c1f505c139d656882449ce736dc2584e6b84be096c7d74e67894249846ab4e5f828a3d2a725c65b0ca6392a4c5c98b1345396e06481149c9719843338e4a94c3051427c46718cee19c45304e59948a1a0c53b4e558a2e2d32063c285018d33260e98cc89b830f146e04cd58bb233524f7c02313dd00662b580188e4b103c3924e5387a245da6d9c60d1b65368602b8da09c83142c8f34cfba2023ed2563c4fd19f50b4e2ac82d2941328245634e3f805a018a716c6852155345e2268d16913b141c44e4e2389fe46f25abc16d16ad38861f088a29c1f180c8aa4b11815a2c426bec5051af92aa68518aa88fdf0ca43f74b9d850a2e72526c32d222527be00889ee8cf71a7452645a18cf61682662c66f198921be34a886e83b319c40ec4e0d815646920b1c0ab02c5381e02790c093e311144f84dff8bea427a402c659100937f68ce901a9bf303bc07484789be3183445e4de1865e063c1b244bb8c8612ea6eac2770fa536f66de8c6c9b2f176c6cb4dc381a644ca6d9c39519ff176c67f4d618bb636ca51ec1e91ac128e651c86b7147936363068d8c9b7b495c3c64855870611fc06c885496cb182c1968e20949f03740ac48138ae6204c6ab42f1969604d44d742eb9fd2386c1178ffe85cb0b945018a3f05d627ea172c2e5149e0bc453942e585ca0ba4557461b96ca2da430d8b6e96cb185430b8b649acf2db45ba861316e5347e68f8d669aeb3dd478c811f1ae936be31385f89b5b12b46d748c580a223124b2cdad12ca36f217dc2fb01f116ae05086270c4a1a4c2d54db9820a0af26dac051095a428c07d4d5784e60a5a5fecf5d1dea047c69f488d87d222342f14bed8c0a22f22f8c6030be11d5e1a089ca8a5f00e41c2875700fd13be0de87af0e660ade5fe8572801b13bc336869f0cde23246da8db91b860034197817f018201cc2278bed0a5e355c15b8ab30881355e335866d0d3e19bc48384d31b5e110a297c0730a5e207c48384f11aad2fb6277869f119236d46dc800d065e05fc6e1844f1baa2fb415b914b1b9646b26eac32f103e05041a68dcb85fa0d925f6c66d0d3e19bc060844f0a42432c18a914b1a96100a277c8c91b6a36e46e1800d065e05fc86c844f09de0d340a083130a62448c342918517d921b62e585c915b913be4648db51b72370c006832f02fe43641a284ef22461a1c8c28669057e0d92265c0ef095a21b20dfc53102820d32006cdb91b86113c1a583490652050409e817f0a62438c0df800d099e378407d41bfa24636d41a5844f1b72370c1a481410a621a2434b8281037e1a7c8c286691b72370c1a48141089e130429841bf9b72370c1a4814121c60d2c2278531065205fc18a813d0d2e0a0403991150abe21c42ff8dcb120e110c0288f6703d606d46d386890d2e)) (q (ReplayFast.packedGroup 6 0x726306898e81e3486c5278d510a0a19b46bb8d7b05e20c8c439860f0836064c14a827b01e224447c98179027a072214ac56d149e173c6a88d7b05e2106c6c3866d0a0a21cc30784cf0aae16ec14a8a39141a23f45208a1b0f8e1b645104295949e35441788d7b0cda1414439860f099e106c0c98557064615b42e78a3b0b760ba413886b511a2258457e8b350f8e04145a583e909060a547c9817902fe10248c58a131dca465c71e429581a60a5439887390f261b7425e83c9025d1f1e40887c70a46331a14ac0d301de0a540db902e883735ec527866d1aa2141417888730c1e27fc2e7856d1b0e1ad43478b9911a226bc4b08afd13ea201c03d87371ec21ddc0998acb08362d2a178c5cf149e17345e489ff0b9e1ad45208a4f0b9e3544178901b0d1e133c35a8193065e14145488961166a3a24842c33709d9420e2568902a1030d347cd501b8b9e15b46c3c6b514e90bc65278b5513fe293c2e78d511af615b435a8b9914ea26bc4fa8afd00f625847b0813315960bc45484d7b8b76293c5aa8d198aae1c5a5aac5cf0b9a2f224fdc6bf0d6a2d52485c9fb05e6242a4ffcd77055a222c867839304fa2462422ca39137227fc3d88a40879734644228d7b0796361a596cb2d1ade0f2480d441b87d2106a565c505090e12a427c85231d19293e6af921b149e2b2c26f907585fe2f0a565cacb149e074c17f85bb252a182480390a306560abc02880f6a0e70134481506f81f2005a527d22120de06dc56585570b76173c5cc86b520e6293c4b0507386f60df467e8afca0df488456585cf0b76401c1bd856d17321ad43478a7504e239ec06d8960a0b313f45304acb8d6a416456585cf16c141662e485cd15b540be6bb85bb095a03a416d457f8cd615fc817504d866a2eb22cfc59f168d2a7633a86730d822a721c8c39119f9410e54d80f6858308341608206a07b0e4c8214717873a33f2156c1d3055915b635e87170ada227e26a8d508fef14342dd86090fee15a4074889e9a2b122424590468adb41644738d150ad91c5e2b6905f0d7a1c5a67fc60b19fd293e179903c8e2f357c64f904d1aa21ad459a921d01b60bcc17e87b91cc21e445488717068a39945d78b3f0266060452789aea0db14248534f4f842a04d47a7505f97324a0490e504d8d7a413282ec60b212d41366a8856d209a239c2e386b509a62b6a82cc5c7243d413634485bb1ba707a46e9504783aa071401442ad9aee16ec2c682ad0ab6157448c448f8722123a821c5570746276a44fc5bb213a19ac6bb85890cc6197432b889e944719ac3498559144540be2518668a04b13f43554b398022025a592cb251671408e254844b202540566a48097003517f693985fca027121c27f8fdb94c2030427c4f1d93020b7269acf0f0cd133563368695090e19a2501c0430961276e3368f0f153d262e27986a10cd1260613c82c3022602fc154491981e6404a44fce07096121b60298fda8adb38b42df85c911ce227c2b68e2d0b9a2464436489f8ada38b42e68d5109a6227a48cc2fd19a915b671685c90b7e15b4473c6b516d515b671685cd10da35dc90d82fd0ada07a434391c71e3a2e622b6ce2d0b9215b435a8b348adb38b42e6886d243638b46a8856d09aa0bcc71b85c90d6a2c647308a908adb38b42e4921b1c6e239c6a8868f12262a642b684d5126515b6139847f22d615b44ed48e783d21a1c6a88e2d0b9235dc90d82fd1232239c6e5898b12ee471c78e49199b962672473d21b1c6e38b42e48d511b96262c473898104e6246426a899692330bcc74842f585020d1469a8e648493092448c82f31405092617a82489ed33da44e6501381d600a2806c2fd06c52ebe1a28bae9c5b1af45e44dcb865e064c6e54d138a4613cc563881507f60ffc6e841eb83d6401266ac5bb03d238b43438d7719aa3adc689865d0cca157c2b191150c4a1124651908d00d6082471a83e49fe703a44a44e37868a0bf471b4f1d84f2043478e8fdd817e0b727ebcb9d1ad5123e53d848e9e3b3c7493d4fd5814e3f460ca83649f9b09ec1918af105fe07448508b211f8f030407b4fb584f60bfc8dd4831906220427d8c1590016056a744c277020a1f4c926873f01a63a227d4c3350122143c0bd4fa1a51e36027cdc19309d93e5617f8d6690db1ad44364f91a442203a7c7c6bd15b521b6565886d15b5187e30f80a69d1b3a348054f7d80f604d47b04f759b6e2522739cc57028e2d647394f7181ae332a7b5c66d248d3da609a90249ecf33b46e84f5f8a1619b43349075094610e277dd01f1c3240bc8158f171df640627a8c0a1032d385661d86009c233d4470a8411081e384270ad013082a38527a8ce172046104c80a4f4984a23eba79ed0cb00353c1619a8f0499bb337410648939126064405380ad232523260ca80a6843f232410f49499192252276bc8c91dad36c64648db0892b232424a448f9192123a703c8c91c0d3a864648ea09bf323246fc44cb9192132a16dc8c905b5341e4648d068bcb23242f248939192224a23cc8c908f11b4e46486d29c6b232471a4f35919242ea54fc8c9153d3cb646491be890b23242424f219192443a326c8c90c99365e4648d968fdf23243f7487d919221f278fc8c91ecd35f64648d7c81cf23240734ad391922b4a483c8c9120d29ee4648a7a9e3b23248e44f1b9192) (q (ReplayFast.packedGroup 6 0x30d474a450b8d2e4202257c4ad23b9122e7c483c71f0d116e7388125023e390a22cc3e90aaa41921fec9311b5d0eae01283aa86f33dfc6c1811f1e450cc693d8c550699008601082ff178613720f0c42f2521008617f802081e748dc68640eb9242247422c891e8043136c19580211ade02bc1b2402189b60cac07587ad01d60cc426d81d3038603cc4148021021a27bc30284ae81e703cc19584db01d6070c0f0820b1cfa215c198845b0aca0de41fe84ad16410ff69158f390bfd0de60128693065619bc13c83791c69078673e807706de116a075c0f3041a03cc198869309b60cac33781b703a2070c10583fd0e46043413c81e101d601dc61d848b0cd20de6168835c83c3082c0ee8e0f06f201c404e80a30a1611d41e581e086f30434075832b0916116c61d837887fb03cc0e181d10662136c1958d791052122c22d894b07fa0fdc7ca8eb89297157c1bc49199cca0d1416bc8d705ad142e302850a90af072c10640f389b6215c07948898b52080a42bc32b095a04345908e7a8f5b12b4157445588aa252c22b892681e70cc426d87ad0be21774195883f04fa0abc079927b1052116c62a84dd1fa23c9a3d6c33114fe074c42b832b09b6070c0e8882908b6009424583310d26137428291d51fa20d941ae87ad17ee0a7477f8b5906f217bc1ee4883832a187a440c6bd0d6a25841768a7486630cc41958c5524f639ea36dcdd914e5158678e8d3e87eb0fd474486da873f2b8c57f851915cd0cc626d856106621374029839e90ff07a4567439f8a0a0cac256810d05520c943308ad3073e47541c9860e864b0c9415941e190fe220c44481e1110115862b08eb909ba0cac2a583648ac3136c26e832b066214143d6912103a6141419589190f5a1294079866f0bba070c4148fd108b615841b2835d19f649c41bc860f07de029a725d11913ed25064a089470a32258a48cc1d310af17740f98ace8db7215c68243318662136a31dc6db0c75116e5698e4a88ab115422d892a895f12bc1c78fcb12311eb63d684b08a17142c2204ff78a0a425a7fac32b19ca0d927dacf491f653e562388fd108e9165e3038d808b2b16542cb8599204116567dd85951f893c9e7938f39869a31da793c61f232a0ff40534e1588ea112436980a31c293c767dd83c71f7d3bc602d85fa9ddf20fc13e8f389dd33e2c6fb82311f5d35667fc8ff707863562772cef11dd135960868d651f8e399275cc3cb1f212b3e19582790d0e0b6413c86871e39216642c8e388db71b6c567472383da082a1e5c3cb0e453a261e683c31e4d39f60288053055d39ee1a6835c8bc3415c7fa85e120a5396635b8afe9bfb2ccc5a4851916e935be914806f01e60aba596cb2d1cb133ce6fe8cf324ee35ba1cfc4ad071e0e7a73ac39d08e1396e304898e9cb335cc81583c7203d158633285610ac6392e48c82a89bb31adc53b4d698a8e475256dc60d03352b3e5678ada99e745841df8d6898db02cc23b42a7854e0aa4027907895af0e048278c6c917322e4711463b8c762b5a06cc37d01b20f4c93284a088171a546ec404b854235c41ce850b0c123e4c6bf804b129233cc04980a1015a102c23d4e41890e2d3c1b784f89bd7155c2eb8cfc9bb3182c3358e7c9b531a5473e4d93873a37026bdc6e70d9609b21cfc39f05512d3e2438b4f0951344607780e91e59168e44d8f1f0b45341e1b48758942b3ae450a89329993134c9104cc7878635ca3e5c6770f950e7e333839e97db143c5f6472b865a1caa606c6751cb10dde00f8376819f198c06741298d3a04a24f7c6931ddd201e17388068cf700944f7455b8d3619ea1c8c55b07212f261888e4a96ab0b3472d49bf89123902126c69d0d3226fc12644cb894a132a000c3c7000124ee13c893a964b113c68847cb85d21f2a3acc3c70eb10dde0098d06819f0ddc0674a3387a228ca24dc5d91bb103b633f849a81cf039c0764b1d8bae3462565d019203e0efc815433185fe3ed456583309043175c80347d1a09241441e18d9286633e5417f81cb06621f4407988211cea025405583649597072c6068ad1104346ec0e582031426392c4104ac1a026101407f9022875b01441d64879899e35423e8c33315810e7e13e8919073e2b4a3c3c3411ba91a362ec887907c9122e17f832b0cce122c24487868737073c10642ad8326142448180c1003509de13887d28437079c10d40f18d7a354407884d51aa203c426982ad04ee41d490e42ad9abe15b435a8b99166a2c7453a427781e22c9413b82ad04ee2c940788d770736486a156c39705590e6e44590cf199236a413f839a84ef2b2c35a89af1abe1ad42b68a751aa2486c35a896101b22c9435a868d01e2134c5b086b5166a1ee423f878f04ee23442a987d084ef0bfc137827723763f345484b25985a354407884d516492ca659a84831695086e10d81b4964b1af40788d5109a615b4591c6b514ea2c6459a8b1da5262582585ca67161625449498b289597227c07848e791ce16fc5b04a5d8cea19dc52e4a4f9aee16ec32c92051e1d29261388a4893ff42f43dc8b2292232c74592482d8026070491347f781ae44da3e3c4811059050e0a1912881db0ccc8b882af01da2b4a2bac6430ae9171e0de807b1bd5106e1ce87f685e3037473d40f1a442171c2e788e701e2488214ac13302b503c6078833d16a9) (ReplayFast.packedGroup 6 0x435a4ffcf8f07a6115c59a83b316d50ff630192850be219ac28288730d263fdc2ac880b05fa17cc1fe8e010405211630186930cd641b42f883f5108a23f617e832d049e38341b248dd8d7a2e646af8a1513ad2116301866b0ab217c41fa926d250a428c36c881b9fd6043236cc87311ba39921fac0c507ea19ee33d86bd121519ee35e82e905da23f21fac3f50d7a361a28fc13d202d0fd66a889590a1219ac1fa860b2436425c43988ae87eb1af41fa895910362b0490d8193065e24ec33b86910fba031428f86b50f3a1ccc2848b7116962bf43fe80d3099e05e45948f7a8a3f28845068a41147223f436c84cf14350fd640d8ac1127619dc34887dd0d7a256433d921b0222133c4ff81930e8e1ccc06283f521023d6479843f58a12211447e8a1b09aa05047989055020a281c4718e410a3e22d41fa481b92b22b0490d8193127619dc34887dd0f3a1e24284881b0d7a486c1978d5f0d6a23446e28a251695206e49d80c50cee1a44560895924360cbc0c98a710a121f7435e8747108a1d1c39987fd01a605e4099881b223e46cc5b8821513e92b0630189590cd61a4c836921a88170cd42054a719aa2064c284832f0cf605048224a259fde370c85e49ff8cd620bc83649ef81ba275e31f8d310d211c4e09a8712938333b456049b981f2285400b49599276253606286bd14761ad45cc89af14ea0ba434887dd0e66201c09b494b989e080a0d0c1a1006d23ce4dc896d13822f8447949418452091a31ecd8f0c7a3c32493c6b5124d24ee2dd880b01e124d627e84f4924f1af458c8f0d1b8924860438d44921b026c008814491d3157c2dc48e78a0205da45dcc571ec9229603d8afa8e971d2c800404b9b26012a445c5051f2521761fc885c911316ec70780f090ff11ac6cf487b8c5a08d242ccfa515b9215604e806e8c2f185c4af46ff9fb6402c07f84f4847b0e2c11e45f383ca04322f2c5e515f5115676a8f4688731bfc7318d2302363b72075c45501d5024e6bf80490be6024c21c80a11a8d0d4e018835285af0b5c18d43f798760fdc014484b89aa4882157c605055d20a65ac8f648437158c10d482783ce081a3f9c9650236330a3b3cc450a7e1084279445b966e258c0828a7681e7116c0798cf08e23462c83884a88243152c09046618abe48ac2ff45658aca043230bc9590c2e258a2f7c1410a06124c20084f88bdb387c81b84152069170e2b283f79b360fda28bc0a10c4d114600a802700ee22ec6d88693080d10f658b861516350fbe444820c87170e2c1f78b0c8877253458b43fb8442455a1f7c37d07022bb21c5c37f07022b7a195c84b042a21ea154c9bf09fe0aa453083fb104d07460e88ea2861316f44af42ff8d2630a2091c69520490316062921c8243347c091812b02423402091cee10246349a157c693131d0aa601284ff0802298213fc7671dad074647385c30b922d720a5ca71167904361108ef0818b0cac17f8d511fa2008433780c51116359c08682af05522c8441481d10cc22b4c4908093029609fc1c5846b08760fbc7ea427f8c1e074e355854706c9052e17f80c51ace0cac6a882af03a2043459082a912420084445882911d22b4c13f866713de052c20090588297052c0e9835d066e4354184836483a70d341b081cb830217b2062c2ff1aa22f0c19582ff08a2215449d801d1aa23f4421e80a7018a24345638507004211bc0e988a50bde072c89081b701a6134c43f85170e2210ec1bd87f28e230cac49d801d004211bc1f3844b0a9a0604388861b10b21adc751485991a21adc42c8b628e232c5c4af89ad16921c4454745178ada1af435a8d5f13fe350428b490d9aa210f422888a50bde074c0e5860f05fe0cac1ae802109a621fc3108365136a35a2452c8e91ac921564748d508bdf10f40e981cb1aa227bc010845106560bfc7e884d509a624ec00e80c1014e3a641b281810bda4354455890d0d6e2bec58b89ad16be215459945ed8d7a249c64f445185fe35445e18d51087a20a4474829d03a2072c19582ff1fa2008407b80c106ca229434b8fcd2132029c23785410a8e47542f785ed08a1229619582ff1cf50c2626985410a8e229427a8308914b060426985410a8e243427a86b71bfa2292493c6b5152226bc5a587111631229658b8a73114a26b2486cb3715fe2d8c58d885513611fce468890d1abe1adc5a687f316c5243658b8b490fe62d7a474c4d5004110f66a8832b00420bfc3378af1087a3154330865b0cca1354490904300d60cac21e802105fe3674777430991d225044a3890d126a0c2448a4921869a2cfa1fbc3f722ad247e2f79098923b0f6c1ec820a8f5b358c27a476787fe46222f2c383162d145e5b591ef16c10d7e7728d731ee6047c78b41c38a2e1d9c72a8513166d008617f80211fea008419582af18220d92010c2ff00422f0c0e143318c0a3bc20e1c1c300420bfc94584de864b35641298840854f0dfc1c089d68043070c010868905fe3544153832b06ca133c49d849114490a9e195802104f2133c15341c38662072c6a882ff00420cac1b287ad03860aa4333865b1449070e6a883250662013c19582ff06ca1eb401081d30386179448e868514490cc617f833106bd20fe4f485cb13e50d7e17f832b055e20fc6a8865b0cce00841af8c35144924762ee872290af249c35f892c8f5b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22ba108c72f0c821a4c17487fb065e23f47b582110142112c2988276889720c40a085ef20aa03bc78d891e84ef133c33886910fba1ccc05082e90d2619b43208f9b066e0cbc3fd81930a1220544088893015a02c406980e9094a03bc00d8c3b02660c4c18a86690d1609dc1f38601136616ac35e86b5040e29d452081b71dd909de33886910fb61cf43ee879d0d6a13ac27789c513c609dc47b42118c820ba47cd88fd0ff6029c16e813d062a1b4c40a844f08961ad4300855f14d60842369c4490da63854300801301de198c2af8a7f03da21b4724472f89aa23f2347c4871349130626082dc8c834204174d21b018a0ba44a685c90b9a03c432092211aa20cb411586050d260d3c20685330a0e22ec23586ab01f228545ec8bcb04da1cbc23246418c8225342e489fa8c8325342e6884b129a172435a89af0c8229044fa8b4b0f1a2c62320c0f10b920ba48f28b2314810c2e0de864085d303141748dc485db0c2c71c42e985da1a3c6a882e911f20bb42e482a7036e1ad453a8ecd0e721e3c70288f31abd23e617685c9143d0bb690d867b05d92366027907d01e90bb635a8c2d05da35423dbc27314910bb617682a7036e1eda174c6b505d217244d742e991f20ba446c88f892033e6476648d9854e06dc46c82710cee3e6414848d98d7a25fa174c2e905e6236247cc6bd12ed127e1c1849e90c7157c54f42a7a4360a9c6a845c7832a4032153c86324f60a9c09bcc2d05e604da153c8f9054e218c06c85c70c7b13542cb45c7854e218c17e927b109a30b435a86bd1b8a435c2e389ae854f0a9c431856d09a618f443bc5d9043118f60ec8926854f218c17e856d24f60364153859785fa0cb494c8fd1068a165c66e82028b2f14b40378597048a004c11442a7854e18f2108c21120050a9e06c83a501f21ad44788e791d4e275c0de82a7139d18f635a8a19142225ec31e890090c70314431887711f223ce2e6884a90ef23cc06c895b10ee1af4585495b90c623cc495c5c91646172466b48f391e623e606c8e2c91e7218c2e68cc890c7036443184cf018a23cc35e88f914ba3e644d148f390c60bb635e80c511e622ec50f82ed14761a443ee87af0e66256c434892b09aa286a495c92b14aa201c4c8495b92b6269c4038a6c943f031466b48f385da28ec66b900305da1ccc27788f294370dfc910490b818a30b2431c0c50cf6218a176c90b05da286a4d1c951134628b44038a66943737cc4854a0d816211d2431c0d9018a23f443148c9857623241b0421b8382086a505c4ff169d281e2598c0c819f113406741298d5204a24f6ccd51ebd27762258e8c899703a426549d5818a416a4c0c981022d262e34a898a908b211477f42118f5e084427789d48423284451b8211141527564f689dd13a927fe39988068a63133c29849dd84222772431c6b510c62c3a4f7c86922d22d9a4dcc19517ed226644c817e90ef1af451647b79abe0a341c185770f6e1cec43b49a58ff6142468980a6929746b447148fd8d7a28ec49348bb8cda1a4c3038ff690ef23c414c484d909a20046d18987013237041094871870615da431c9a513de28c2422c07300ee13da3b2c6bd14291b6645a81748b1f2a74348457d95c22bf457a8ab51dbe2bba1ffc52307fe388a2aec4832459036606c921a87eb198c68884b685af029c16e846f102a148c26040d987ea0bf406c8bc31aa103666a880d909aa0b5a260d0cb167206ba16ec1930a120cbc80a42d98d0e175c6e942d787ea031449d81370d7a417c6af8a1505e6275a109c5050a9a133c40f41d39382370206cc3f501b2074c2eb8212820713042a640d981b20fd46e58d5081b3036408183f505ae182c196824f0a5a091c16c8ad103950b66305832d049e0d1417e8b4106c638345ab922285af35440e980d902060fd4062893b099e076415f86bd0d6a25844d78a4115220bcc7b842c5868a08a206cc0d91aa10afe1408323068a21dc1d882d6851f287c7d641d385fa0fd20e5c2fd040503661fa8dcb01b106be0c98509055a3cf206cc3f501b21a9c2be82fd06ca072c26d810f8d12397c087886281b306bc08183f50cd6163c32b855d057e0364196894081b3136c33583f5035e163c32b82bf0db20bf406280f9058a20cc79680d90082368c101828f023a04da06cc1af0b1e0fd433585910cca195c15f86d9018a03e4162893b10663cb417e865d00aa017403481f905b20b748a8852503a61aa41ab854d08a61ad435e8d5f1f2237144d780d912c11b661fa81af0cd6040c2c78657057e13f4944918710c6136a162c1491d050afe06386d8835f0fd4062866b214606bc19785091786064c7cd9045057e0b1455990cd20e645b20d7c3f5035e182c47e457d868a0bf463b41af89b621348518feb02060fd449d866b0d121d9434c86a70afa16044228871044e06ba438c281117619a2422ce5f050221ba3b2c10307ea188442680c51bb6428c7f5866b0db2089c72f8f410d6a1af446890d71b8a28544dc8b4b07d2485c1198dee835f06bc86b4103820635421fec32f1b51040e30186930cd641b42ac85f107ea21142828ff710e64a1417e83fd0be6252c30192850ab20fd42f883a319ea0e4c53d85f3090e0e5c17e869310e22aec1bd80c51276080c02e810d004629840a283e70d6a03d408181b91b8a27fc3b287731cde) (ReplayFast.packedGroup 6 0x1dcc30d885f1cb504ae5cc8d5105c6165c1c6884d0a0a0afc16c855116ea2b744fb8b3712c62db44d88aff0766035c22b807b002e38942a58e211bce04ac66642bf8cd621cc30182be8aa30e3442682d90d6e2b644f98b33135a39fc5b48afb076601ec00b8db50aa2186c3108e268aa315643018fd302190e3616c8609073a0e347e9867b0c36188411385510d6e2b7459b8b6d165e0ecc7f8455195b227cc5998b69151e2dbc1d985508cf718241ce8fd3071a1564086447f9b9e11fc2aa87f88b2f015c5178b5f0d6e165a1c6c5050cda21cc30282be85a70b4c9368a23071a411a24dc687093607a42ab8f8504ba3f5a31ec5591de118062cb8a308743170c0149047074217c22d5c55910dd165e4aa82f316c5154610a8ff08703076c9468f4282ef143c0bb43079e3e10fa17cd0b302b90bb64ef80dd12dd0abe261911c80af35dc02b416592de035c47a4057a43a35441718bc3243a354417185b702ca015a11ac135108d05960628b991d6a059473f80d705f1059675a9299068a09bc0628b9910b2060419b832d046a23441578d5f02ca355c77c873906f60e0c1c087151f22057403c8c151cb217920b2c32d25320cdc42c8181018a2e641a2826f1d6a08d41578d5f11a2154c2b581b705da1834123816515a2134c7d042ed91a203145cc82730b2e21dc30d8217060d0abe468855325320d1413780c5173215ac28282af036e07040e68d5710263c3c39b87b324320dec25884d501ea180408542af899e0abc10c88770b56165a157c32d0c36217c0e4863c846b181c11a8d57036e093c1238079041e057438790ac846b1cc439c87450e2a42b40ae820f00f21f7a0b2c24f048e01e410790ad0e921d34383871502ba1ee44cf405785c6487406285b700ae0a5c5cc816504690a5e74d8689057d08d65cc90d5037a234414b826f1aae085439b87310e521f0c3a2823521ee42b431a86af16e909be1378a92852f2e6486a81bd11a2154c176881304df1adc5474057818a16dc5cc805702cb39fc35b896301ae26c202bc0c505c648746a88b990b6e435402b8d5f02ca1a1c0f48e370abe3f240de8f910702384c9218e67150105966af80c50b6e0b8c0b2826f04ff0d14191835c84df357c5cc90d5037a15ac34281d10d6e2a3c5b48d5704e6154433c873b0c9211fc2698b3282cb03142db856b05c6042c33d86850d120d147328baf05ea031c2e3816504fd015e0628b9921aa06f434982af0d0e07a42af898d04de0a5c39b87b300ae16ec2da40578d261a1c0f4855f131a199c3368b9d099e14c4062857706f639246768e0700ae080a157c4d50a0a03142b5810b0d0a0d1473283230b8e0abc76b83ff1ce51a165cc90d5037a1a1435b8a8f16d215443f0468595261a145b64859865a0d92425c9130d6e245a2b2cced137d060e4f388f5030625ba201c6270bfa100c0138564908b1a9c1b24831823a22aa3f0ca3f098a204a3ddc61f0b710216034808501691e7646b87ac87e7065410942ed93ee2dcc4d88a4305da2a4a0efc60501420fcc23381de8f1b22ec0c9832f175e0abc3b945678d260a0c0f2908b2476159a3b9cde10d1e1302397c6630cce3f5a300c285017e1802177c2ef147d19ee2b5810b17323e4439781bd0cf62b5c91e42ed837a0bb2397c9d313c236f44f546d3947e16f451a46858aa2204a33dcadd166e2db42e08ad68cef21645b646418bb235e2155c27922e60aaa307c46f09b518060f48ebc8bdf1a4c43145b7818a04da273c8f10d6e2852248c49109cd16b671b82288b5718340f48fa103fe1a1c2988e370cda137445d8ff7171608a4881457d9a9a187c474453180460a0c0f28d6a89d71ccc3a3821a899b076c0d4906a8997087c90d444f843e2a9220eca8d1c7d087e06280a481db140c4128844814b354405285cd2442134c26a892a814b19ec17480ed043e19b405280910c1a35440c9855b1fed029617480a503263542052c21f0cda0ba4076850f065e15ac6a884d5014a0dec1c784cf118a19c448181790d2210dc09987dd20da36241124287885e10c42ad906c814b087c174866d01da2fb419780a5043e35442678671043e0ba433680ed17da034c19782af0d221f743d78733083a38e435e8ddf0d6a42ba077c28700dd0236077808c814b143c0bc8fa70149107651c84ef1996271a185cd4b156635fa143c0b10111087e6a882e901da143c10f80910c1a064c1978b271b01087e616821f0fba13bc86b421f8d6a1a4433b830b1389086e4e68dc3108d03b60768d508423050428191cb1a92087a076c72f05d208443fd81930a120cbc47e88bb0c8216b42758531205203b44718179047e42643328287099503b645d82e91f3614c481486b524421fec18984cf0ce21a443ee87e10f5e1dcc3dd80ed04361074266844f06f621a45b8845715f103b64f785b706fe15f457280ed15f114c628481410e561a3a275c21111fa22ec17486411022205481385ad0ff6064c284832f09d635244718179047e36d443e909889d70ba426786710d221f743b987af1f3622ec40a8811204e114c91083130d6a10744f7837f1b89107645d87fb04361334481844f00f20dec434841d15f113366fc84ca889f1fec28489490116240a225d0e7054a05e213bc685099a198c6ca81f71b1508462b582110c1e0ba447e8f6b0b5a)) (q (ReplayFast.packedGroup 6 0x186c7f482eb21a62cba02ac2fd00aa074c44f80f9178613620e9c4db05fa00040e9856d09ba141417982bf18b2015413f82ca85a303641ce85688597015c2f9427f85fa015c0f484dd0a0a0bcc33581f301b247f430491d30cf60e7448390410c4233cc938863b0d6a35d449241d383d2000417e84dd0a0a0bcc2a8800100aa074c0f282fd041a075478782fd09ba141417982bf01fe33b462c81e9071a0924301863c83a733b417e84dd0a0a0bcc15f8c5903d207cc1c680ff03a60e8c25385810af2165c124c6ff0491074e2f881d30491015600082fd00ae01542ed839b05960b442b68eaf09b209fc0c98c731bc22ebc16b427f80ae0bf42ed856d09b223543a680d904fe48ac743862e85a30bf424d84d88597227c02ac4db03ca000417e805709ba222c28280550ada0a840ea81f3129229ec2bf82d106550a8615080d880ab0bf400084dd0a0a0bcc0f4855105fa000426e850505e6079417a82cb05a2015410681d50afe252202ac5050cd607cc150884d00aa15e41d18d3480ab01544a442f585fa000426e850505e60afc62c81e900ae31dc31e86210c363ffc1288fe880030bf46a88357075e0d7c1ab8d5100020bd41f944919f8a09647f442f585fa015c5e182f50ada123e3b28ec085eb0bf402b88ff05e90fce0008d5106ae0d7c23782fd0a66015c3208bc309ce338c7568e81077a2474753803304c23ac45f48ceb081e3aaa1afc3571aa2000417e835f075f2f0c07c435f83ca0bf429983bd069e015c1af81f9178611bc1d7834509ce3a5c7568eaf0c6e37ec3c186cb04da094411582211d1d0ebe17e835f08de2f0c0f881f900ae4a641ae83af137a0c8c47f801718b23a5c7568eaf1b5618dc4f9435f86be11bc1a282fd03d2015c247856d0a662f0c3b28eaf19c63a5c1f98eac891f11bc2998bc311fe3ab447f8e9719c60fcc7578637115628fc5478b331cc22c5a1f9c3bd03e60f6473c8ea700622fa42078eab04ae33ac758435f86be0ebe2b682fd167e015c46e435f85fa2cfc47f805705fa3a9412a8e9686af354426a8000861b3ffc1298fc48553140c3d642858f7e492210cc6590e5d0736310852b0386186c818406985fa4a62000c1cd091e0bf418686870a620d1426e800110b208840f483650d52086475e880509b60bf45e1806905de1e6a034c28500d202c41f98a7b01ea0aa210cc2fd06ca1aa454b8bc314262164343853103d2015c46b811323fa2d1c0d180110196157c03781db016208642a685bb09b6207c7248d0b06f60f9c1ab8ee904b2380a1abc96d12d225c41d7896a839b0c3426e80010399049e0938eb4839b0bf442c86870a6207a402b83651786080c0ed882b0022013c0898b01023a068c7684001861a07a426e82fd032a1e6c0008c1100de06942d5400185fa123c18686870a6207a426e819504060d7c2be85ad039a0d5c0c980570562136c2a385410a96072478784911d7a0a14411859f1fca3f8c7ef8d4f1fc20004780459f84b209447d94491a3fa044c6db8d7c86bf0bf40ca879b03b62afc008804f0b3d0c36247849106be0bf402b83650bba042c7e18205061a09647f3435f85fa21641a2805718b20d7c0fc810b0be73f9c1288ffc86bf0d1417e885918b245140f280570bba042c106835f105618bc86845ab8022167e08988051c92136a248c4dd032a0bf424885dd0f35124624784dd032a12445098ce500de011c0fc8345228a0bf402b85410a96042c7fe8f9f1c3208cc77d449189ba0bf402b854b0bba2cb47c8448f89b619b417e848f0d0e07a42cf8a3c891f0bf402b85dd02160cae80782551ff90bd674b82531d010bbe03781a514050a0619588c680af35dc06280568493186c31090d51d6a09bc4688f4f101908a619b8a86821f19ac0bb40c79bd23cec6f48ddd1cad023e16281cf1ac2182c7d08cf9011e2d94335868903ca043c06382291e5a0a0443782f4821f19ac349855913b22f4c2474057821e092402b860b24d6176c6cb8b3b12e6195c063921c8493354408782e300ae092428482f324390926087805704923544171921d058b182c1968b6519f24a647e8882d234a276416242499aa2015c171810f0a0e0bcc12486b71289092612482ee85e7182c0e7866b16ca3e8486f909680af015c3008282818f2d94063822885070a0c5af413785b207142ac86030219043e09b810e850728b4179895083bf0a14248412b8ab2206c2f8410fa43a3544171812b0d0a19ac5e1868905b2133c47f80f90506043c14082970b560bd2087ceb5021e17cc00b8abb121a186c310880d03be39722f9d0d500f60e8672c8afa85072f0c16c84cf01f223fc33585070c1221cc08781b50c3618840a48e5d101a3ad40efc13504dd06d6283866b0c1221cc5e186890ab2288c0ef85f30b860e846d7904705063f4c2b381b50406107c6d081028aa3064c5d785508b2f03d4011810c82573544171812b0b2e126e2ed84d5093611fc2848de118e60afc16b449b8bb619ac24d447f91fe03e42ed874d08fe27dc4d88aff00f6005c4de8e87041911fe2ed874d110a1dcc14b86b71666257c51f8b69162e2a3c23f8b6e8ee723fc07c8abb002e435435b88a51d691d362358609072a3dbc83b46018d6e1802387c6930c0641b2342c0571da504ae26d82e30b2e0b646a88505057e04ac2a8c78d065e) (ReplayFast.packedGroup 6 0x3ecc7678fc5015234fc89c84298b26145a202c77f0eba3ecc0548d3f03663efc050825704a23f147d785f5085210141b391390b2618a2214c0a91a7e06cc7df8429093513263718e3e894f054c7a2449b85aa3ee2248cd3f005a06cc7df81e115e5122e740848f1f79109e0ab90fb23fd07861de81b31f7e15847dd83bf078a3ecc7dc8fc303c20dd612b8fc486d717d45e48375136625d20f0c1e11f7a011c7d9836f036630bc61882551f6e09447d78ec50bea1ffc2138bc90b4e16942eb89ed224907860548df71f6606cc7df80a108220db40ff8f8b11621bac3a883ed0bbe18920d9c0ad016237dc69f81b3229e06cc05880b31eba02b46fb8fb30dc21bb40f0848b1d020ef469f802d1f7621041e484ad00a209541288fc31f6e3ebc1b58f8b11622fd4206814f02a6428c9188f4486d70dac2c2840d057e08ac040448f829e054c7a280c119cd07860d980b31eba02b46fb848b03c23a02245c6e50e3e055c84741e19f7606cc23f8fc51f661b7c87e82511f5e07842598e3b1f8207648fe8ef483c30ed48a0927906ce3ee47de841f1d8906ce0588d3f015a37dc01680b31eba3ecc04e8c2f18622ff4092830b1d0247f405f84b31f76078403186df21fa09541289141076a3edc7d78fb906ce0abc0d98051005107860588d3f01663d745fe81251d0247f426480bf061630bc61883bd108201442568aa901ee078455943f197fa049426383f088ff095c7d943f1a3fa3a02185cf5d1a7e2ff40928c351d010b165ef8bdd0d5509360be820f115103467a88ed722a203420bbcdb302ee487419681cb1cb6137a0e3c6bd132d05de349833d0c4226d454340258cd60244012855b1a75009628783350cd60bfc6a88177004e009400a854b0b4505de0628d5101220cd4305866b02ee44042a44177839e071c01180910cd60cd41268176838f024430587f51aa22e1428782c508fe0fc444d839d066a071c846830b1e0a3bcc0be447f866a182c3358da9234510fe39a8806880719ac38743f785fa21621f9cb6d0d6e2da21d7c851099623fa1d5c8430c3d0e6e6258ef086d716141d242f58d0219e453b42d386d6104c9078c7b00fd08e62568ab283bf1b4c51741b58fe623b20c6c013031904ae77581251c8904362b6821f0601040e17a810307920f1469741039f060f4469540b58a760032051cf1500e20032047ca73014a299a042c4e10a5501d6062869300ea002c17e838d1786133c04285590c060b4c16c808f1de206d4915812a810b031417e8bc30d2601d400584cf01f2015c042832d1fa2028c3448102810b0314349807500161a2404280b50207157c0f487ba816b0bf403a80c50d26002c5e184cf01f2015c051c4e709a60e6a042c0c505fa2f0c34980750016133c07c8689071a015c0508fd1032a1a9c35186a9021a153408184d30a42159c0a481df010a100c051855f03d202d48024085810a0fda051c0f9074a028a086c0a10d12031402b890708de02c411c82a7040607a408642398d461a9c3498239075641ac49789d48757004400a81451e96100c6cf8660816b07fc41580b481470a9c11e88ff1d4d01d603a832d1ad901d61c687fb19ea003c062801f03b601d430282a711a501d6051807700ea452c2fe439b8bba042c75742ed85da26ea1c6c34506462ab217bc0b905ed0d7e10a83579a862732195c4830a32459a190c7330f120a4c3238f32861b085444389cc83af003c42a41c783ae071c01442f5891634ca179c6b514020d044fe42eb8eae270a16dcf1b06410b5e334908b019a3cd2168c5bd070d0aae1558ab2859705fc0bd80c125410b160388077087d052e0a5891116550afe0d480c503b50a8630a8a76852f154c830888d0f3e1e843d587770ae218ac7834285a456441a13fc0dd026a355c5ad91ae839719ac0e542498792174a109c40f222d07961df845e83b3443487e84b5120a451a0e9c7d50e95052e488814a839b00441d541cb8c12418a0dcce6d1a5e046c77340c79982031c1e381b8821b177408580551ae640cc7578f73024a185a036ccd31d2d01ae67680f514f63f7202ac4490c4d002e02b82fd0002015400585db1aa21354036806b0ada04345e180f9091d04de6b080d8821b0bf4105406d85fa2f0c6d982c480d70bf424d400b89b60bf426e80010a0a0bcc035856d00aa246402b82d9021a01b409b8a132452339470c80b10a2e3dcc915830d24d2002c565863a826f0bf402a806b0002137416c810d00da082a086c2a101b2072c451839d14263bf2036c1d90ada0bf402b81b703aa16146be80d30d221f74399829920bd01ae17e800100aa137402b84db0a0a0bcc036891905b201ac10292290a2e0c3409b861a80d70bf400082d90cd6015410c84dd123201b42828a1305de0bcc5e180a11fa2065405885170d4e084c2a6838d1d6a043403589c0821b015c72481a30af213c46d792730c361242036c2fd00aa082c17e800100aa137428282f3123219ac10c85d70aa20e340e581c503aa15ec2c18585129203fc2cb8ced044e0922035c5590c060434456818c80ab000417e81e503d201540fc81f103a601ac0368d6101b2073426c8bc3058a11fa0e6cd6101b2202c17e805709aa0e5c787828512920b6c0e680c1121d074e0fc81f1101607a45098cf90762136c17e880b19f20a5c02b82d10c42))) (q (q (ReplayFast.packedGroup 6 0x3f608384e1028e03347a280ab1bee055474080c3001a12a407e40ab801a041c33384e1019a13d428086a90d4a12a427d8f45028e053c04e80ab1eba054474080c30092261c6f1829d04f62b4c13e8401128103360838147029e03340a2831716a239ac7db4147801a0d4c0a38f5d015e03942288df6828f03946fb81b31f7e00347e0810703c214d40a38fb7030a3bd40c78fb90362146c3d386cf23fe123a0d8c00d2489063e20a91c11ef1051e0068fc103663efc0728df7028e06241a88fb2828f00347e081b31f7e14d40f087190e421e943c2851d08ba1ac42088fc523f63ef42fa8e6a81cb041c7d9814701ca061606482cd0221051e0d98fbf001a3f040558f5d0a6a02a45fe81870e3a1b8c189400d820e07840c784911eba00347dc81851a7e126c89880330dbe1b94384871f028e3d140d88aab030e14cc7d18fb309c20d4409c8fb7017a0ee20d8c1b11bee00347dc818509360d9a0a3c00d1f7207840d98185093634fc89886df0ea20fc40838fbf019a051c67381e2836300347dc81e1036612440c2849b1a7e44c436f875107e23d740838fbf02a606c47a28fbd019a051c2708424830b0fc42488f5d020e02a46fb818502a6055c7a28e8119b2010c1444185801a3ee40d98fbf015237dc1f88107031e3de43758709030a2d545a8881f1dea36447a2418583663efc0548df7001a3ee47bc86f10e3e3ecc1f88107031e12447ae86650cb630bc6188fb706c60d444c28185168e0a3c77a810512f90fc60a7800d1f7206cc7df83f11a7e126c8ae83671bed0fc60a7800d1f7212440f081b31f7e02a47d98df7082a3de437a8785163e3f1405a80e584aa3eda006c49101ca34fc0548fb307e209547db8257001a3f121f8c4911eba039469f8047015237dc28983db031e041c0f0851716aa3bd41f888da8a2f3ecc7ae8fb706c6260a289c107029e054c0ab8f451d02460c2568ac489170dbc7de43b996aa3bd20d8c15709150396083805d09223d747dd80e51f6609447d781b1031e199c2648fb704ae3f145e48311164a033445983b8893712440c781070cca196c6178c31168e2ff2248c18f014248d20f1c4e1084a3ef20c7c4911f76063c7dc80a91bee00e40d98fbf082a12cc726875b0eda1bb40f144918966063c7dc81b31f7e34fc7dd80331a0d0c4e69f81e100cd063e259810703663efc26e84c71f763bd41f8849b1a7e11fc6e68f5d212203547a28b510626063c1a443f1820e0fc405784911eb90fc60838d3f07e2046c74080c300a212b407b80fb031e09ec13c834681fb053c06280fc89bb3edc264c2551f65124608c848f9d020314061823888ff11fc7dd448b891e3a020f1c0a91bee02bc7ae88a11d0201fc245814f02a6138409dcb591e89041e0f181b31f7e3eec0838df7092202bc7d98f5d09923ee420a803909ba0f8c7e1863703ca1dfc3be875d0eda1bb4726848b096604ea26ec1e11f211326248849b83c20f6c7c84491820e37dc69f849103663efc0f0849b1c7d129e2598e4c893743bc3744491820e37dc155c1b31f7e10547dc81e1123a3e42072cdf71a7e06cc7df81e103020aac1f8871d0efe0dac7dc849108ba342420684111e8a03947de4491836614e47df448b914201fc927848a86d71054834410783c6078405480ab1a7e0fc403381b31f7e078c7dd80a91a7e02ac7ae847f03c2028436f86e90f0a0dac083447f8966131c4948ef486d743f40f180a901560fc41b38fb91f6634fc0d98fbf1f7630bc61886310c6e3f147e183d92246164c4d9913b094647a47de43679f6602a469f81b31f7e3eec0f0803306ce3d3403085930dd21e141b58631083b448c7e2436b83663efc7d981e1185e30c46eb8fbd04aa095c1288fb71f8a0dac7d743f19eba0fc469f43678152082a0f1c1e306a73eec05081b31f7e3f0429a8f5d1e3237dc7d983531f7a10741b38374883b0d4c7de80a103663efc29a8f5d1e3237dc7d9841d045608cc1178f8b1f5e37fc1ba441d814206cc7df85351eba3c646fb80af1a7e078420e913c86a706cc7df85351eba3ecc0508f191bee02bc69f81e106da10441a98ed90dde1bac3ae875124f2144c1f5435383663efc20881e1045608cc1178f8b1f5e427c2ef83ed09921dba0f1cfc11f760d4c6fb81e31eba02bc228c45109223ef2228c0af1a7e00b420281b31f7e07845f483679f6606cc7df84291e91078e20281b31f7e07847d9825504a23edc7d783670efe1df43ae876d0dda078c7de836d082249e490783eb096a3d142708ef5062a43820f1c1b31f7e17d421488b11f1606a484f81e304560c5425380828853103420a8ec506de3ee21b3c1e103663efc0508c2f08ba37ec20684111f8611447de42ab80ba06040f081b31f7e02746178c310eba1b8c4728bfd024a0c2c74080bf23fa12cc34484c31c9a0ed47dc836700a212b470382aa880b11fc7e243539f763ecc20283751f7a02a469f81b31f7e078421483531f7110a6019886a86a73ecc7a4804d1f7a02a469f81b31f7e10a41a9823b190e0afa1a9cd3f06a63e2a214c1b31f7e1b7c87e8429227510167d981b31f7e078420286df0dd243f43c28251093611747678faf06ce10347628fc4880b3ecc0d98fbf03c20284617840508ba37ec767840d1f863f147a48451912a3b143ff85a708a1126e0f081b31f7e) (ReplayFast.packedGroup 6 0x5b40d941e3800601820d9d15d1bed06760018d3f00662aac0c2c2691f65041e26f80eb830a3efc24b8003095a12ac7dc80eb033a10340838d3f07c63eec7e181b303c2074c31141e18eba1dfc7d9863703c9074e0d88abd12a506ce304841b19fe3d8a0d8c5bf0611041e01b8003020d03ae0d8840d01d506c60c28fbf095a3ee401b8497000600348e78d3f020f00cc08391f0833b06147df800301d6215c2568fb9001a10546fb8b5700921e2c7ae814f033a34fc1f1813a833b000c8f886e50e3e14e40c340eb830a3efc00180ea830b0614238819d09a222e40c4419d830a066e006844508ed0626001852b0a2a3f020c2c40d092e12b47dc8e211a7e2104019800300c2041e7dd86e10ea60e12039c0c50016045a001c0031f7e01cc7ae80bd8a963542004cf5d001a29e2001c009000601cc7ae800d0a8e0662004c0bd0a66000c7dd800908a601cc7ae800d185e30c40a88d3f0ac2041c3a18da31e223a042068011009a046c22e8fb91dea1dfc1b481130eba12cc1da4107986230bc00680731eba00240018107033505462968adb137902f600180731eba00340cc40039f76002422980731eba00346178c31029e05b40b081711d023d1405d80bd1a7e158408d8ef5000606740a38fb906d205447e081851f6e06241da84b3022e086425884d883131d6c385826302723f142718f19089a3ef20c2c02f02de06142598758830b01c408b89810015054688284c701961e742954147985e30c40a3927109b9051e026800d028d000e00480731eba05bc0b8800d185e30c435580031f7201340a3c437012e041e7d9823f1e91000e00480731eba05847a2816d1d0202f469f8533005e114c2b080bb1f760da40318be924061ba420780030f0a3c647de8463089a18647e240fd9f863d740b0816f02e205b42dd82051d023d1405d814f185e30c40e9840d01f902f60398f5d0012284c1de804102da3a040b08f450176053c1f1813b01f9020e69f802d00a212cc2298c3106e20dcc1b78cc51f7a3eec2b08b0915d502060628045817e08e2004c0091f7201cc7ae8c4f0089014e393807e808b00247dc820b040616140298d3f008a37dc0398f5d001a2474040840d0822122c1d44081805a018c37086ed00fe2fa40a7853303310116229800d077a1e6c0d285608013002401bc3bf1f7500266fb80091a7e105401c82d517d21ba43c28fec801337dc20a8039010201147c580831f8615bc7d988b1006e1bbc004925e8107105401c83e31f6622c437786f50eba1d543c28fbb070a393422e8497096614cc26b4081801a01bc1f1800d00de3f0c0628df7082a01cc7ae800d1f66081431b80811e8a117c3be86ed1ef2053c0cc84d5158a285474040818c6e105422f841500721dfc3be87550dda3de4040814f02aa08ac1178e811f5e03e415f84970ad60e22039c00d010634fc0398ef502323a0405580431c423eec7dc806f1f7e0da41df83e3018a3f0c0668f45017a041c6fb8153082a063c7bc80a91b3214d437a8cf71f661e146df410780e63bd408c8e81010634fc021800d01563ee47108fbf1f760da41df80c5019a3d1405e806f07c604ec07e81070fb104ee006840d012e041e7d9820504763d2207ecfc31f66081431b845f04a21df47d7870b035208ec8338220819b030407a80fb029e059c24b8df7015310542974073810634fc05480cd1f8601cc7df80cf801a06947dc88d709660f8c0ff8fbb14263e2c7d98df704663b0a039c0a900e600347d9912b06e9033605480831a7e00342dd80cd1f7e0f843cd40cd91ae12cc00680ab1c663eec7dc8fc10782393429a875d0efe37ec7d940a9810634fc0068f4501523a040558fb9019a0074008806f077a0f841f18fbf1f863eec1b480fd1f82033c07240fd801a41c42b68f151f763f142ca91f90c56391a072c00d019a004403783e11f7e0f8c1de80cb01563ee47a28e8102a230bc6188fc10a6a063c6fb84c91f6e045c88e8fb3040a094412b8faf1f8a08ec41c40cd801a02ac7dc8f451d0244147e080cd07c23efc7dd8113019f0ef40a884b31c9a1d7c3ae871f0efe39440c440cda20a3f04740800d01563ee401e8f4502a230bc6188a131bee0b4c7de8fb304aa3edc0888113055e033c1ba40ab834a0f6c3cd40a9810634fc0068043017e031403791532541027606280f8810701740c08fbb024a3a045fe80bf022612cc06282391f722104019914880d710341534067818a03ea006c09d020e196c0668f5d010637dc0548d3f0156053c006812506163a0413c804900d500360418df7015234fc7d9800d1f8203347ae81b31f7e14d40f080670dca1ba438f8785031609a487f40ab810603946fb4083801a3f040668f5d03663efc29a81e1055611743be87810dda1c7c05581891f66099404140ab81fa3a040668f5d0156053c0a9813a81fb06cc7df800d1f8203347ae853503c200d40ab818f1f7203f48e0807e81fb02ac0d98fbf0142103420889311f79033608380cd0356028478c8df7015e34fc7d981b31f7e078471f86e104aa095c12886ed1f6e3f147d78bc9062208842fa822b1db23ef2066c0a11e3237dc0578d3f005a3ecc0d98fbf03c23e2c71f82330dc2095c12886ed1f8a3ebc76c808108523ef2055c4e1028e03347a280ab1bee054c0aa8f5d1d0202bc07e804f0405)) (q (ReplayFast.packedGroup 6 0x14cc29f8fbf081e1172042c76d00ee3ef400680e51f7e111c239840d010a0faa072c76d01c9037e7dd80771f7a00e406f8e8081c33eec03b8fbd00723a041de80e70276038406fc4b3098e49e406f8ef4827700e474080e71f7200f41de80771f7a3eec1b680030a6614fc7df840f00ce117469f877f07c61d743aa8fc30c4606c41c340e7877a01dc7de8fbb06da00e47408003001a0f6c1ec8d3f1f8600bc0308d770dbe43f41db8f150b29038600680e1088e35dc05340e19f7201dc7de80031f7e03841f18d3f23e21b7c3a880e5810a1092070cfb900ee3ef47df840f1f763f0c07081e50efe1df43ae876d0c4610942ca84e10a5103866bb800d0c56039a06fd09323fd02ee0728ef4806f00e401b8e80812b0034020806f00723a047dc803d000639340f0840d012a058c04b814f1e8a33fc05d893d07060382054c4c71f81020605e800680a7451c25a87030ec6450201bc0b901763bd446b8f44806b0cd453140079f7e00e474080350006001c69f80771f7a481c908400781023efc7dc80371f7e3ee47bc86ef0df21d7400180391d0200d400384990152037c7dd8f790dde1d543ae86eb082a014c1b48e4d0c460e1c364867f037616f413a8bcc815300e474080b901763bd47a288d7094e3eea003cf790dde1be401a80a9000e0382029c415077e014a03bc077001a101422680a6827300e47408157000604e420688a102d61bc438f909a82733bd409c8ef51f763d4c91c413980723a040ab8003001a47fc21386fd0d9e14cc376871d114210342098fb907ae294429b8fc081ef22846fb40eb896612d446b8ef4813b00342248c6480cf47c489782128073003401c806701d634fc299809d01ee3efc2b081391f7212b409d840d08ba03343bf413b82723ee403380390a66000c00691a5074e37dc1b788e51f7a1ba42088e4e81ef027409d8fb900ce2c446fb84ad00a200e429f8fc10a963d742a28003095e3f1c07b841f1e8a12e47de815309c6237a09dc0390a7e3f04006806701d634fc7dd8003078600cc03086df21fa07648a08ef5096647f204ec03909aa019c04e413980ce00e42998003033a47c4897911681d7473c26a809c80cf00e42998003001a053c0338df7009205b47ae80eb1f7204e47df81870e3a1b8c8f88d3f006e473c1f1813a827303ac7dc80671bee05b47ae8039029e14cc0018e211a7e00cc0c3871d0dc6210403040eb80ce37dc0b68f5d029e00e400680eb027214cc00181870e3a1b8c0c791091f15063e3f3823b1f6903ae00680eb027302ac69f40eb80ce37dc0b68f5d007214cc001814f030e1c743718173001a30bc6188f1d033e3e2c12186d68107103422e40678072053c29980eb1a7e020c7ae80670ac2000c64188e480cf04e47a2816901063d740758d3f00ce3ee401c814f0a66000c0068c2f186212b41ea8c45085e0e940c38fbb0ad61604301871d08ea3f0c078876b08921654124413981063d740758d3f005a019c7dc8079007214240a78533000604cc684817b0e3a1c6c19986e30dda239403f83bd081a36d2041c0eb1a7e00b40338fb900a2053c01c800302be064c7a281391dea30d48fe854b1f7e020c2b0915b081a47ca09cc54b020e34fc00186df0ac22392083c003221a1c245459209067e0ac418183471f6d03ae0338fb9010300340554067829e00e4299800d00ce38848e78fbf077a063a033c37b029e14cc0018d3f22ba3efc2a58f5d030e1c74371884111c900e60018107077a02040338fb901d604e40a78199081a108c6fb803922b6388469f41998102066c075c0671f72020408383bd01d63ef40cc80bf008634fc1ef8fc303c603dc024804f036637da0f1c0671f7203ac0cc80431a7e00cc7de8107077a000c0a781e31bee2394209915883c7066405f80eb018a40fa0ccc081020e0f7c77a81991f7906ce7c5856f053506660338fb90102000c7108d3f1f76382c7dd84b3096a3f0404081071f76019c7dc8e211a7e00cc7e183bd03321b7c87e89231c7616520ccc1e31a7d019e04083d5020d010e05f804300cd0426006825701cf3c547e240cd9a7e000c3f640819f7e041c1de80eb0006039c0408fb9021234fc0218fbb018a0da495080cd017e3d1477a8199096613620ccce931c9904ee0018187031e1c846fb878502761172084c0811eba04240cc419d801a103420a878b1bed06660018fb923e21ba43c286e50e3e041c1de800d033237dc3c58539081a062c36284648333000c8f886e90f0a0ef41b54109800602047dc91f10dd21e14372871f0dbe1c24886805d1eba041c1de80eb01a6053c8ae8df702ce3d140c385351f8211fc8fe8ef501aa01640ce89331bae34b2040cf5d027204240408ef48213041c7dd83db1a7e0ef40018929096612d47e081090a5613840a780eb00061c3438f805918d23d141a780c102820d2455982df06763eda09cc0eb0139039e7df8107077a03ac001800d03323ee402883db1a7e3eec0738bf701ee41e47e080b71dea12d476d914681cf35dc7df8d3f1f76000c0a7816d02be37dc7a2802d11ca1b7c37087090dda01fc908840d1f7a0dbc45b80e70472011405b8ef503b204e41338fc08333041c1de80eb033234fc1f18fbb1f8603141b480f9029e05b46fb8039082a3de402981e10dde188c3aa82d0833300340cc8003029e) (q (ReplayFast.packedGroup 6 0x9c471841539e3205847a84151818a0c020a3c5092099050e016915a827713f46894139866a2482084c66d1fed041e2b181ea81fb141c3b340f7839e05dc06c40eb826a27343988745042e46ca073c273037a242439b87310f861d1442986af1f3903961968345155903861388d1d0ff9037e1ef85dc819f32ac1e18ca4819b15b401b80cd019e0fca068c8f51376036c4ef40cf81b6074a066c56d1571032e5448915020a292a05ec32d14c502ee1cb88888173121c27a8dc11eaa2a82055c5071b1902a608c8d04814b0f241e79038813b2684725807b073d02560118142811303145cc4085856a373a041c717073a35c41fa407780ee16dc4af8057018a1adc216408191fe41ba03bc0c50b6e01dc1738a3f0b6e01dc1738d2080ef015c2db86da80e705ec6a480ad01c1019e50982ca80cb073c14f40618cd64172029c057014a0b92020c46d011100f602480c102ce03d201cc50f066a02441268f04804f009c00a81da806f28ac0ef401d960a2c1a006c67305e90026439834c800f48941f94003807a3d7405e801d1f7601dc7de80391d02000c02092790ec61ba40728009029e001c6fb803d1eba010401b8a1302c205c40b789b700ee3ef400e8fbb24f21d6c37b8fbf001a291c62783e3012a3f0a020c009007a3d740a780071bee05bc0b88161077a15844db9094806f01dc7de801d1f7649e43b186e9001200f47ae814f000e37dc0388fbf008200e47408003001a30c465f8d3f253e01cc01b840f1f72069407e4037807a3d7402080771f7a00747dd92790012053c0038df70eb61db40b08f45219202a2004c01d1f7600f47ae80771f7a00e47408003001200dc83f8d3f0ac200bc5bd403780123efc00e803d1eba01047dd80771f7a00e4740800d185e30c4299803700a637dc00384110ef605541e28f45019e3f0a029c52d02a210d4601403780123efc69f8561006d002601e8008806f00f47ae80771f7a00e47408003005e019c0308fb90dd21e1422e840d082238346fb401d806e12cc01e8f5d008200e40068c310226007406580c900e6034201bc4b3007a3d7402080771f7a00e47408003029e014c69f802f022600dc46b80cb1e8a01942a0854b1f821584271901c80cb0aa40c44053896600f47ae804100ee00e40068c2f1862045c46b8113043247dc7a2801d002201bc005929f1a1600f47ae80771f7a000c2a083e31f823f0c271856d128d01067dd803d1eba003477a805300ca12d47e08bf7029e02040208a13210e0ef41f180fd1f7d020601e8f5d010237da032cfbb00ee3ef41b68ef5010601941dd80850dfa1db41f685df21d23eec03b8fbd06da3bd404180650776021437e876d07da18747e240859dea00e474080031e7d019601c8e81000602ea029cef51f7601dc7de80391d02000c0298065017649e2032c05300723a0469f80831dea02e403b8fbd1f760db401e8f5d00060ef42b083c91f8617ac7e280851f82451c37e87030eda1d8c1f6861d0775014e0298d3f01063bd47dd803d1eba12cc25a8fc100ca0ef462e856080cb00f47ae854100723a0401780771f7a3eec1b6800300ca3efc03086df0dd243f43a887851246493c1f680ab08bd01967dd803d1eba01dc7de800317f602742708431249e37dc3b786e311c9014e01c8e811a7e00bc0418ef5017201dc7de8fbb007a3d740018fb91082014c0668fc10966150406f8fbf17f61384927876f0dc6019206fc0771f7a000c8f886df0dd23d343a887850e4a10946eb80ab8c2613842948fc4813b00f47ae8541001a111c23b408380723a0477a80b900ee3ef47dd803d1eba000c006840d01063efc04e8fb9082637dc055884100a63f04223854308ed03368a080bb8ebe424479f40ab807a43ac7ae409d9dea020c7df840d007a3d741ea916e8107103403b8fbd007a3d74208840f1bee3ee40268e0d02c6053c0b88f4508a600e4740803d1eba000c6278d3f0ac200bc0308147020e1b7a01ec003001a00f404e8fbf015614d46fb80cd1f7202ec20691a5029e061c041871c8177037c041c083013a02ac6fb8fbb0176284c2b040bb80ee3ef41b686e30eba00e47408003076a02ec072ccbf1a7d037e04e803d1f7e14d4001871d0efe062c0c28460819b020c04e80ab1bee00f47df853500ee3ef4001806701bd020e7dd83bd019a020c7dc40cd80ee3ef41b6803d013a3efc29a8003081e019c22e8d3f0efe02ec3ae83b481070ef404e80ab1bee00f47df8535000600341ed80cd0e3a1dfc041818681c310cc50291ea81bf284c69f40bb896600f4288803901d612d405d409d9f66094412b8faf013a3f12041c14f0106469201ecfc1007a037c05585611bee3ecc29d837481bf3f040708085801a1cb201ecfc101c200e47408003001a00f40428d3f005e018437086ed01be111c29f8473081a10c407b40df9f8202ac6fb807102123eca055c0391d02055c0034085801a02ac01ec0e5088e003401e8071014d00f600680df01ca111c00180391d023ee401e80771f7a3eec1b680e101ce021437080611a7e21d409c8df681cb01dc7de8fbb06da038406f8fb901ce02143be80e5076e3efc6eb85930c321072073cfb901c201dc7de80391d02000c299853f1f7e103c033845d1a7e1df437688a1142637da072c0df01c201dc7de8fbb06da1d6c3ae877f010a) (ReplayFast.packedGroup 6 0x49408f82c5008a2fc20a5c66b0386113c0a5426384c62fba0a6c11f0299098e5c6811f180d09362e6844f09a63e42124ca13239e464a122c50f23a60e740ea81c51fe6411a0a3ca87028d090e0fd82010b1509063c9873d04e2346c08282bd0b3612f2118cb53214908be03d82f884530dec70842278d221f7439986bd0119086e1978899003508662ec8864811b023461641038aaa2232054c1b901e6040c1e883c5015233a210bc4891881078e6228cf283bf1ccc2878747065e072c0c982290435076e6a886bd0ada015c0ed8a990d21076e2b680570d6a1af44b08691018a30b40ed84cf1631076e06d863e83b3272c35e89c88393193c3358c8e835b4064663901e8357087c716419d8d6e0662065c6bf019506663808b4c82ff036c190417b82f608c41198c4c82f7303c1178c1282e71a8c1b08c7e82d3369c15191268003031443c800082af23fc2b683ae827704ec7ff8637205904ee315862d1ff503f612980028197289c4ae81b2811b1edc0ec402180422a3c40a808d159a03f44088b49099e2ccc455807703262dd42768337068a29cc13885a10e821f4a046c7fb02f5008601080fd03c5008640a8193065e14247cd817301a6464c0bc80ad09aa133c18188150042032c7d3808c81970c0c0d788b32196008c0088815060606bc0568dfd16922ccc22987fb0a12008457d84c1019622ec4a48b6f06f62062065c815015a1fec26d8469014d023609d847480432dd440a8193065e142444e846b0042136c5668077011a01bc0ab817f0036034c09980cb1aaa0d045394157956e10cc7118f6b1bfa2e8a07ecb1701fa036c45540fd962e0a340c9832f01fa2cfc1718157151e032c4e68a1714e61cc45a4874502d239dc5ba4157962e03f40ab8b33051a064c1978199169242f4383819d0f3e29cc7328dfd026642c20cecb3f05c6412a0ccc14102d103f60ab8b33102a1fec0b98a8f120e11bc57d8f9120121e4439d80fd05c62f0a07ec34501f905ce40a88cb02e62b340bdc46f004105ce19b81571666064c1978509019629cc4558077033905a641285092089055e28484cf09a62c5c0108077159a3e6c19b8157151e285c6aa8ded1691055e2698021159a055c53984cf162e01dc293904b1691055e7cd84d300422b340658345151d03f63fe8a728197064c28480570196133c58b8a17169247b409990851aa9032e02b89cd0e721e3c39887450f2e032c07e819309aa2ccc40a832f0a12232c19b8847215a241c099820f15f605e40bd8d49095203a40568e15169237f41a18b6e81fb0bf459f40cb96661ee458b40b9935a26a430a89b0814b0244481409d90f60c3201cc0d30071024e507897900f626ea041c3231ec9009e1518ec8803f007c0fe82a301f2009c2568e0e804f0a8c07c84d503fa34640f780270b6611248fd8474804f0a8c07c84d503fa07ec01380f1101e3b241e54027803e0a8c7648e0f01f2133c17184d503be141402780f5018206340078f0f0f92317c67681b701a634647ec8557141605442c4840900c21a9c3f280c3004e089c1a683610302152c0cc88370bda032c22d834105d629cc52984571c51007e15180f90a0a073c0c6800f009e3c3c00f8ac909aa03d40608ced03f607f417181b701a63b242678e0f141610247c8808307e6024c2e289f316de2d2457d89ad07d201ec0528cce8127034c0db82e30546007c76480f9099e07f4707804f01ea03046768a0b039e020c282800f09aa07ec7c883cb0a7e06347878ac90fa2188430d809d1c55020e44480278d7a2b3454c8f990531007e15180f909aa07ec0fe839d1d720a8c027853f08d6228c23684670a0e07f40f78093003e009c07c8565031a003c76480b90cda129458e838106b61f5430681510bde35fa013c01f08d6228c0fe81ef01260a8c29f854b08ce141c0138173012210cc0e580fd1055009e0f781fd01061814013408383fa0a8c07e8083131e2c9a041c2a3009e1a8c197833502a2076c34380830aae2a6c90640fd83fa0a8c0278023035a03ec4c78eb71a1d009e31285b2803f11ac45181fd03de024c151804f0a96119c2838157039605a40ed802703160afc00f8023035606b407d866d099e12944c780fd0cd201cc3458ea1103905a60e480f901222c9a0abc9990d461a9c23588a303fa07bc04982a30a7e141c0ab815120da04a4041818a82af11ac0fe82a308da055c353804f0a7e141c10b8dad03b6009c0c582bf004606b40b480fb09520cc46bf42178106136c651920c81271a4c32a865d174e097407885b10c362eaa041c39d0c12164467e8e0f01060e4405c809284271a9c21b88e302fe030411c41eb81e21a420f1c0c5159907868138dd1092624d2007c00f1d1506e622a81b883bf32540fd8ba683b30a4456641d38bf6266c2ff41bb8c0e1a4c4e841998332264a0d9c291144d06c65e78bd10d5505960b289ba834b29145038b36833f3764047419d9baa13ac39f419b849e252c1224111a31630d40888b3902e906664968a0f15ce1fdc541418f8b823e420c5d127211106263ee8733053230b20c2c0c50015030e01180e9018620a20bbcf251b0a047c7c041718be207f4707416f82d6031401b80db0216227c21d8a59157105ae0e98957129e17241f941679dc634a408d8e6882c728e40788e3882af09040b98f6c82ab))))) (q (q (q (ReplayFast.packedGroup 6 0x15c6338c170272052c115822d18a231641c6921c829745dc37386cb18ce052c360826c827319ac2ee8057182e319c1de813900ae052e31c8c66827345dc37487850dce1b2c335866f159a2d7c0de86f304d9033e0228005007e07bc02a805718ce07bc0f98057192601c451981a70c6e04e4115866f0cd600dc0db864f0d3e07440678ef1043a083c11d8a8f177227946bd8e3e827319ac5af86a10cda1a7c337928d1056322422185e4819f188430d8c9680ab07bc0d381f3000a1c8a022c00504c601140d381ef171a015c3914045800a098c5d280710cd62e2401f8b9f0c6e2d7c33786a30d3e2dfc262824718960b0412a8b90800b001402282631749011602a803f008a16a42ec8f91019e095c65b40cf878e095c6564045807e011400285930d461a7c65a8cab19de04e413d81ef019d011601f818303ce015400285930cd619bc0a58cab1e1233bc09c928d184a00c403186df21fa248c659804504a231820a5c5a90bb207dc0f98f910322052c65683c7196d06466708c2282973e44134866b0cde0f1c318814b1915060e02a8005007e19ac3378ba5173e16a40fb81f317522e345bf863102970a0c02984c4827333bc1f28f90819f093c6128b130062018c65986fb22750156002803f190231e45c48c71078e17647c8400580aa00140f7807718cd015602a8005171200fc63c83d10b76164c6098e530dce08343d4813880ab001401f863318f101162fa83b0800b164c01f8055000a18b431b8cb704d20b8c01f85bb194e0f247c883e50cd61a8c34f81ef01be00c48bb919f0dc232bc376844d06de2c4c5dd824f11622fd4206814f116e01147c6400580aa164c01f80cf077a01dc0a581ef0272164c3de874f21fa1ba40319177000a037c89c8c1e8297164c02a803f019e0ef403b81e91922052c3de874f21fa1ba46458063000a44e20a5c3bd1aee16ec2c9864b0ba21754078824d05d2113c4ca81910362327a09cc5d50ba219bc08640df984607bc64840cf9f220f241e88ca680ab00fc5cf80551f220f145cb405583d200fc5cf86370b2619ac02a8e2d0cde087c0298c7f171901561de803f173e18dc33586a30d3e19bc2ea8b5f0f7a43f403b8b8d03de2dfc02a84c5049e2e5c5898923173501c6327869f0ada0e6c0784045854e16ec335864b0cda19bc128823305da3a742fb8bc6807f011401f8f9104ca00fc335866d074a35dc48384de807f35dc09c86a30d3e0724224803f04ea093a02acb7f0ade2e4a01fc0cf01be072402a8593089204e41ea803f008a16ec350866b0c9e192c32986a30cda1a7c337865104220ec42fb898b052201c4220829d18da07a40a5820d013e05cc873844b02ae0a9c0408bc117962efc1198182853b35dc2374291974232a48cf8cb0842307242248d770272436c13a820382f62edc5d8822d1769072606f80cf008a35dc2dd81390c9e192c351866d0d3e19442d7820d0392091c62582c723b211bc26c41c98272011406785bb0c96193c2d7866b041a037c0e88d770ca61a8c336869f0cde19440e485fb0bf2312c62c82c1019a0b1c18d88cd23b219346a580f909b2084443f41c98cd603c41d88e9d0c363214613822d18c5037e29f8d50819f01142dd8139040d011609c8045077a0f541ef803f194a2e9465580630dbe43f406784b32281033e02283bd07be2e9409c83d5007e018c36f90fd01be19b4067853f09b1033e1ef8cab07aa32941b483bd19720edc1da8593096a2fc402a85930ca6082c167918b18960f72022c29d1f22037c09c866b0cda01142ee82c1040e07b41bb80ce808b011406f829102723c240e48a970406337c1a5404581be0a7414881390892189c1f780450892189c14886a10cd61a8c336866f0b520aac1548c3508960ebc157c28917950aae16182a8808b3e44335866d1902309406783a5086201142068ebf1779072632581f703910a765d2829d04c707dc131429d97120a6e1298b82852319b469240df8cda037c5d283df0535037e06f859305220a741de83d507be32ac652836922ee1b7c87e83b6855319b426f84db0a7e027a14ec66d0537137c2a586a306c24872148c13918360954609428984a62f1213ec43d1629037e06f826784c2327206fc66b01bd00fe1338b93007e2dfa130c2551901092e1ea810a8417371c2ce41398416092c2dd86a10cd619b4337827d03de05bc14483f3051e369c0b480c104c204e407c428f97ae16645e242898cde19ac140c10d1c5909866bb83f31b8e1124053424b8416092c0f7864f0c9616d4623826100aa32ea13ec64f0c964042125c1fd041701dc1058b8d1912092c0f98c9319160f241ea8f90849703f4633420b841601dc6338257192d082e03b824b04162e3464583c307be3e42125c449049601c60388275815a029a125c1a703e609d41258dff04f301dc633825118a1092e351869f1a2e092a13ac27503da164c13d807704f109ee03b8c9284f32e346458c8d0066467a13ac37b0d421a7c220866b00ae07a46498bb9191a104c574426980ee3242067c05d04ca033a133c03300623072132c2651aba2e5a132c3c107922e4a131c077171907367c886a10cd619b434f8cb5174a0efc65283a5039a0ddc023830683870a0435e88488363301c35086a30d3e2e34131812523fa06c2022c6a10d461a7c3378ba51812) (ReplayFast.packedGroup 6 0x10c45582e30cd6282401b803f09b2027c017802c807f193c00e802b0c96001400983e107b61a3401880330cde19ac01b8a090cda010c07c88ab05c600fc017c02f02fe1c1201fc02d10cd00ce002802b03ea004c00e86a10c9e192c351869f058a0f841ed868d051e0fca018c02b04020012009c0131f22007401580050d4219ac351866d0d3e19bc0fd8a1300ce093c47f805f01022f045e58233040220fc16240139f220074015800500ba1a8433586a30cda1a7c33780af03f6304403781d71426004c0238201049e00c40688203044617d422083ab1e420e2c08581cd194100c634f86a3049e1a8433582c517822f2c5ea80170ade08cc4f4401d805600740c086b5006219b4171800500ba19ac337856d021a2c3c4aa8a3114d2036c09887050e6644fa018c00500560074100803110063272018c00504020982017c005189e00140c082e300ba19ac327864b07c21a340b7813102d5007633686a10d4619bc00e802f01a61ad447881791c6600b2017c02b005e001435086a30cda19bc033805f179607d4144402f803a00ac002866d0cde0f841f186b5005e03e495080bf005900be34f86a10cd61a8c3378bcb17b20b1431b805a805b00ac002864b0ca602d41708172803b00ac002866d005a007426c809f03ea010c157401d805a038c00e86a10d4600b4336802b000a19ac327864b07c20f6c1f184d9013e1a34225816f04cd0076002802f07c2017c017802d000a1a84351866d0d3e19bc1f184d9013e040400e8bcb177e2f6c5ec82c50a6a094c31b856d144e1f2c532401d8cd619b43378157118600744708a26805f038c016c66d0056001435086a30d3e19bc2a680b107c2473c0fd820103ea284c124907b049e0a9c03584411a2e080c46a8bcb17aa0b145e08bc5002e15bc0d0402b80ee000e002866d18ce000c01583bd005a324c1f083db1922322c644863709b212cc72687610eba1b2c3bf81e508c6103420a8bb9116a08ac05b402d87c60012015c0e3000700ac64880031f2200b41e28c8a805b319c002802d1925000e002800307c6324a001c3bd18ce00ac6488533000a19ac31b83db19163224129846300061dfc0f8875d182e188c2b7859300e22d7a015c00507c20014633802b005b07e407e402b800a00ac5a18c888057324c7c883c11915001602280490c7202440028a9724390016048803f00b20154024800504a630fc600802b04aa30cc63f82c3029a2f9a015cc011f22193c17e8cdb0056018c374878504ae43fc6248c4308c63c548918533043240ea015c66b0cda19bc015802f006600b40188bc5186e2ecc60580fb01f200f40b48fa9109d02460248005012248741ac825304aa30ca05bc6c704d90246024800500ee03f203fc96101b62c6202dc10d16c1016602480050535015602480050536011400283c71872094c024c03f18f22e24024803f18f22e2402a86e10dda1b7c0028c2b1f22016c02c807f029e01dc0488c13040e00c4336866f07b231bc6388f7906d22edc91980b7207d0246455866f18ce19ac0fe8281190101fe02c805f8cda19bc07c4059807e31e45c480051856016c336866f179601642738bb700aa1b8437686a10cd61a8c336814f02fa017c8ae8143242208ac637840d18ea0dbc5a28df502f6097c8fa8c6a80b300fc63c8b89000a30ac5e5805b0cda19bc455876517960154372871f0dbe1c24886807f17d6097c635805901aa47fc5fc8161180901660a7866d115601dc63384b309b214cc0c38c050d8205841ac854112362fe463e851900b101fe03b8c67012201dc633807f06a9016e02a86e10dda01dc633805b17960494602807f900601fa048c2a500ff097c635405b8cd619b43378d4b01f2053c02d8bb7005a3de403f8c6f081a0eb202dc66d0cde03e481f816d017e301408f8bea80ab19ac336866f05aa31bc02491771c7e018c6098bb7005e01dc5e58c6702d2352c07c8091075901261e38c70808b001401f8c3f04a631e2002c005007e19ac337804518f2012465a803700e2015417180df00b606f41168b5f18b609ac62582fd154d016e01f8005008a012465a805503de31e4351869f0296091c62582c104aa326a02ac03f008a01241068c9100ae0152024c1f704d1011602280050d42194c351869f0cde033c09c81f700b608ac0248c4b18b20ac417e82c1058e0c6c0668c81184a2fc41198bbd007a054c16280f305ed0336335866d0cde01c4066816b03062fac5e5811f01f2057c60241838cd619b4337863716be2abc2628c1b17820d4407c815f17fd012611581f70406060c0c8866b0cda19bc0b5816f17821d0c02480fb17fe02fc08f8be2832301c4337866b006e19b40de8b5f0c6e064416380cd034e05aa0c8c0710cd619bc01b81bd16be18dc0f680230cd619b4337816f207e2f2a0c1cc81184a08b4630405b827207dc06780050d461a7c0c182fd1896016a0c1c13903ee033c02280050cd61a8c336869f0cde060c62582c1058e099c038814b019a05ac12781a70c6e06445578bc118360d4417d816d17fd069e3368bcb17d60bec0b6811f1809064672986e90f0a1b9c36583d10c6e09b43638dfa830704e40fb80050d461a7c067805b848e016c0a5c66b00e23a7202dc64f0d3e320412b805b197504e60678045000a083409c8c4b04f104e633585dd077a)) (q (ReplayFast.packedGroup 6 0x2943a380870072017443c86bd133a242c26581db0fba1ccc4e680d710f21af449f405d8996076c3ee8733121602944e68747010e00e43c4805d1f22001479481c701ae1ad449b40a58d6a1af454840a3a43a1a4c031c08700b2354202ec0870146242c26581db0fba1d1c39980390d6a1b04031805d007e29f2051c90b0996076c3ee8733010e354405189cd0d7a1ad400e8a908147227c485828d0ec9023e197850f00dd021e04390d6811713cc0024087a436087c2b6805703b61f74277890a80fb12a40024053818a1af402940678cea1572025c2b702c501161be8f90807f00fc34c832f048e437c127808b0d260114025806706ba08145f289b50f8a1882033c359150d012e197869706c20fdc1a64045807e1a64197824721be216c5c5403f865e00fc0f881fb06ba26d40ff825c807f00fc5c780570d2e0cbc73d403f950e1a6c34a869706b2086c0f7823b22062e2a00dc509032601f400d860b00c2102c02781af028e021c4da80a32236205200dc04b09aa064c1fb8045009621e4062803f00fa019c050868f000a006c28888d1074201147698553034a3e441f480a516ea023c5668b3304e20caa052c4570149006e025806701421a3c00285091f36064c1fb834d009e011443c8ed300fa00fc7c880c50ff60cbc40a8021204e39640548133003605e46a4823f01d208e443e831e81530dfc46886b7052e120c59b40a586fe1adc40c8b3680cf2f0c0c983f7008a3b4c4558f91009621e419785091f36112c062803f00fa019c3958967010e0d3406081bf235a066c0528625004207ec0fe84070472172c1bc837f15ee0e7c2f040678ff6029a025cbc3065e14240c98f9b08960fdc062803f0ff602a402283a500ce08f45ca804b0336021c053832f0a1203140c98067074a08f476988ab1f22136c2928815004211242e582770bba0de2054c19307ee06ac0c983f7065e1424062850b00963e6c0cd808701521fec0558523014d02ae76988ab03260fdc28480c50152144403e803f000a134c58180af0156036c5f940af962a2b7c13e87f0815700141978cf70f461b0c0cf40a98ff611bc40a40a58652050428188251022411204fc0231ee90276349805721ca314a02cc60d0a0e0162048c999008102360de829880970cd40258b26807324244e681b70071000e00182868107000c531407d800610aa038c003024501be00182fe80d7000c8364063800637c202fc003136501760018d3a80b7000c45e40598006425a027c00310e5012e00187d4808f000c3eb404180061aaa01ac0030cd100ce3418db88063000c05e402b96ea2a4c5218b6313ee2dcc2a989cd0e6e1ca413981bd013a42d2012c0030ab233d447387cf10ba0c3c0d48495234d00266a8802500aa14140fd8ce52436000c422800906c50096001802500aa0314022802b0d2615646a881d5006201f426784ad0d16175c70740318006011402a80330056354428280c5004a010490d81cf0c0621cc14281d507ce3a1c2ac8cf50d2606dc4408f91099e19c401a837b0b0a00c424383ff0e22011c934804b05ae13c4345804f1106153422980f30b9e023439b87770d6a105c57e404f96ee212c35a8ebb0b9e2582025c4cf095214fc91a86b50152031c4754047800621cc915404199da222a01ac9491b8206a40e9402b9aa2000c02a8045038a073c0ea921b004a22040628505006a160c2c2857b03fa175c43984cf171e1a2c159802a806b141402a8045038a073c0ea80f12436009444080350082007c72489490cce011a020c1ad1f2100d6267800300aa011490d85050b0e21cc062888101e206dc33882268067009402a8881018a0114019804b009e063462f80f50182486c1ce8889036e073c58e808314d6089a019c39d1f22383c0fe81f30649009602280410c06009402a80c5006a0164197805b0b0a3d5c1d1839319ea143424280e900661d2c09f803080b70094022804100b2100c238805511023e4470781fd03fe33ca02ccaa302a200d4022804119ea009402a8881018a01641c983a30b0a016c24280e9099e00cc02e922b24d1017630185591f22088488381d3089a04fc076853f246a1b64596405b808a01542c28dba80b301140208cf500aa345402284cf0082383c4448055036e220406284b701a6175c0c4858e806b000c020850d00690106062888100aa03c40db86b50d7a2e6451d890114e90096001805511020114304839d004a1ad435e8f770082486c5b88b311ed60ff486d8a91042a3f3c0778b868083182434980411ed62a8a020c0030d2635c41ce83f5004a18247c8804102e248a40f183290b86091202ad21b008a015444080c501b224ec35a86bd173235447bb8a3b15221a440ef87dc80ab256402240498a020012023cd53056501160d5921a8087000c8368193042500fe0018193014a34ec86c8fa8806f17147c84033865207142868f0f1f2625248ed851f208d00c62ac86032456074a017c4d51f2100b622b8f90805701f44a4401d800602aa002c19d0009004e1c18575093d00165a486b50331000e01880770006004c784800503ea082c0034013802600141f183e1005a19ac015864f07b6192c346816f190200744a18639196900b6018802b000a07d40168c8104a6311a016c64f003a00ac325800500260f841ed868d006200cc337866d01f2) (q (ReplayFast.packedGroup 6 0x23241b186a7252a07bc6d240c180b60e741cb882f01920cf43f38557072603746bb85bb13e211d42238449149e16cc69e8d391b2a20f408381e7076200a40bd810d1686031c06080d9055a052425690b681b3043406c81510241030601487ef06320b6c0cb81510182048a063c5bb019211242d983b11a7203743f3850506960d341ee804f0182161c055c1b521b5016e06e805b06de107c477409f837a436a02dc13900b6027c0b9405b80b6027e26a80dc80b7037428280c91aee16ec0628acd00b636dc4c484791e1e3adc03180ab013e020c0528341018e02dc0a2816b046a1d2421f810c818f037403b80c6813f16ec0648eb701ba0dec03b809f018f006c00ac1510029027e40488d10b763adc03180bb018a2b3405b8453013e04347839165100d02ae0628acd00b635dc4c48f0f017604e406e850508a60dec05580f500ee24e43ba8d37016e03743f380a52106031a02dc0c5159a04e406e80c91aee0dec1c7842f01da03d45a1807702124a345c081130abe23448c68ecb04e6038c02d80e88227276c0318271231a23441fd80a5007e031e35d80c6821316ec03b846d0272158c0f3811301d200fc084879a8227031409c8273231a2344266820681db10c421780c90b762d0c076856303ce07041048d8102133adc0a840ed81ba01dc218842f018a04e400e8acd06f6020c13980ed11a246340db8a4d243903b645d921c81bb0f5406e8139145203b2083c16101150326064824b01bb0e5c73a40c987aa001c085921d006e0e7405d8b43021a01dc062845306f6008c30188d10f2a027c78387710f821874453409f8a0a002c29f808a804702ec566850508a6013c04182730046054c084806b0156037405b8d3722ca0a4a011c0bb08a6008c5c78c19150d008e282804f0106042403580ab01ba1c4c05b4015899e12b42a5810d168604740ba80070046004400a81150d0e0322011c5bb1aee133c2a584ad1686043408e8b8f02ea001c011817b027205cc2828b43021a047446b8107013e044a0bdd03d022d05d6267854b095a2d0c086811d11ae141401b818f02720e8c1ce80d5018a225c0bd80e31d510326267854b095a2d0c2dd810d023a235c5c784a30046032400881128193152c6bb8029019200d42ab813911de05cc083c431034605d405b40238046041c08a404982d201241fd8ab102d5062e005808a83130f4c7c84187877e3e420c1c3c31f2105fe1e68f9082fb0f3c7c8417b87663e420b9c5cb1f2105c62708406829313840a4416f89c2432a002c4f5000905b627b800482d713e4002416987f200120b2c5230009058e290800482830504002416189fe00120afc4fd0009055e246800482a71a5400240c38546062a04ac095018501ce3538072813b1a5c04e40038326000a0a7c01b05b905361c9821680e71a94039414b913e3e442dd85cb0e2e04e20a3c3e7083102d66ad80b5068201c20a1c37f1f2101fe139827100fd04fe2a991d68013002413e413980123b4a015c009005504de00486da81270024049402180120082094c00902c9048e00488308173002405c410d801222aa080c0090349034600480d08103002404040fd80120e8207dc0090ced03de004826e81eb002426240f1801230f2077c00908b503b60048ac281d3002454040e3801239fa06fc0090c3503760048cbc81b3002419c40d580122cca067c00914bd03360048a888197002450e40c780122aba05fc00914ad02f60048a0e8177002457d40b7801226b205ac00914b502be00489de815700244f940a9801227da052c00916e9028e0048afe8137002459b4091801229da043c0091505020e0048a8e80ff0024525407180122a12033c0091485018e0048a7280bb00244d8405580122782029d2590ff9012e00480191eee3b4a01cc00914de0a84539402f801246d436d40259d660026004921a8017121c002400980160094017838d001100be44f80248017354401280c5005e133c26a80391066002a01cc0250a0a0bf42b685b70cbe1a7464a8b8f1fa20bba017c025001213540128009005e1344012402f8b6e19c40128009007202ec34887dd0e6604dc0db80c50195009601280f7005d00966a886b5009603c4012890b0b6e1af490e838d00aa29d451d81b71201012e0128d5f005e242c2db86030d7a4874025804f071a037427e8a7520960012025c6bd243a100c4d740258d7a012c02a81b7121616dc51d8a751d0a1cec3f181eb005e2a444fa804b00aa07540db8d5f12161a4c301828507ce486c20189af01ba09fc002802500e22bf404d81291529012e48585b703b61f7439986bd152201fc4e6402f805e38b201fc507009d00e635c802f80a6018c01c80870ad6012c15384cb007e018c01c804b054e1434043833503b61f743d7808300ba018c4fc8d5110c200ba025c1b70096021c03181bb036e017403182e90ada076c3ee87af0aee0dfc7c884d505d215b40ed87dd0f5e15cc3228733018a06ca025c0c501e2132c0ed87dd0f5e1ccc025403f807e496c00040638996357c0ed87dd0f5e15b401c80872436017443881b7054e006c6a8405d9b8a00e690e80390d2e018a01cc0390a021a54043860d012100e6051890b0996076c3ee87470e661f6c0438005014a00e402e80670aa61ad44d581352366096c423405d9216132c0ed87dd0e66) (ReplayFast.packedGroup 6 0x1dc0018033065e006c047804b1f36306408780288067000417e81370066000417e80c500ee000c024832d003a2e6402b804306c21ce40c081271c3a03da024c0c50066000417e851100ee000c024803f1732010c398874500ee000c09380f71ed204d42408483223e357c267809a809303145cc860511a2182409c8553018a1a9c019810d00ee000c13887fd013e1cc441a8035014a19f402486d1099e01862408d5e806b05cc3198635113e11ac07c8e9e8067000417e8511018a043403b815302c6016408080330d4e1824302813911a200d403380a9014a0244077809b04e2021485a8d5b113e05ca01ac8d102a601640b18b99006a01262a980770006010419b83610302150c3fe80490e6e1abc1f3889080931ff404f8739024e3b2c38a815d06f63c2a020c0770d6e2e6407080d48067000417e816302a6016428880c5000600fc0208b99026e043403b80430e62012402f80328093043403b80430e621e4c08080ef013602146af889f0016012425f855f01f5017e39e878700bb1adc06a404180ba00fc06281530a0e010402c816300ee000c29f805f2352136c1ca802880bf00fc062800308f600a202ec00105fa054c01f805902c6144400183e702d20224468810100ee010c39b87310f861d143c990db01ee085402e85e901de12ec04d405d91a21adc86d87b100c500065e1800113720d8a021c07f05250006062800100ae010c5cc40578a0e016401891151369010e5e1807700860d341918fd117ee0d92021c33700060e3403a88d121b60d7c07b4001818a01dc0018001032a3f4442c836306460cdc5cc90db01ee0d341ab8075042a2342000c0c5173201dc02183371786000c02b8859030214f42a18031222a26d4030805b0e6e1cc439c87b30e7a1c5407e800102ba049a000c07902722344062807700ba00047568411082a3aac94d8ea68003043446780c500ee03e467689dd000238440318f5b04e21f4c26880d480bb01b409d80f910d22774114405b80061ff40268345026d015e06280771786000c04c90db024e03f403d80171c12003c78a82571c35011e39c871500a20572021cbc3018a000c94c8363168231dc04c81810a86013c0218047024e014686d807b01f9009e01381d8809b000c4e680f6808f382470b8639016e020c7cb815c80872b340498e090c72385a01bc045094100d635b806280671adc0414029827200ac5cc88d121b6039c07b402780f6021a008c4830481000e00180c50022139a011c157011500460698903003614240c980230a9a1f9c056832f02f204cc001802900d6009c21984d3116a025c55b8475004204340088449006604440918277000e00dc07985dd2102100c0a088d101be1adc2aa81770146356c24c888c80670cbc0bc82fd111e048c0b784c3011500a60998693044a23ec54387cd1832015c04e911b0daa3262013c023000614240c9854d0ff6183a011c193065e372c1b08337018a034c0c98509065e05e400d890300061f348c5810d004622d429f81b9004e134c01480db1abd00a6566802d0179009e06981930a121f34086801b12060cdc011853f0006136c45a80c501a60cbc0bc81bf014248fc1f285db0bb204e40038d5f01b6032c56680f10461008e069810d00ee031400d800301a2064c284832f02f204cc04781cb009604e45cc81bd01b63084038400381a613540018027099e14144818193065e284c0bc88d70245000e001810d018a064c0114003899e0bf408b802901a6043426a80c50006008c72485050a9a196432f800b0cc611f40868903065e006c0108f6b02f2284c21987e9015a11d47d38449006603cc2d7858d021500ce09981f71f3616e418a80070bba49a435b88d101be040c051400385fa1414014854d01a604345a1801501e607f40fb810d0a0a153406280330006008a019c10d0a0a15345a180d3002a03cc251837b08a61354267882f006a196c34585d700be04e401988d10f2a21a408387b50ed21de40c48f07023604ac05d8615014500ce069810d0a0a153406280310fce00ca01ac5050a9a1354417810d1686034c00a80f3018a00d4021858100d6009a021c6651686043406985dd1b6e26242dc828b22360a7c3cc83110fce1fcc4818128806b128c08680c501a600d4023857911de01340194029899e00a417e81168053034c086853f09aa00a402181b900a2059c0bf81871a55014609281191a06061c682404389aa034c0148e490cc6043429f80c503f6284c48180e3040216340218139023205cc7918f2f030e3caa021c58d027205cc7c48f7f030e3e1a014c0d3021a13540628029142600ce48180228053034c267810d018a14140138903065e05e40148b7d02322de2014c04d0036141402180971f36028417e81be8047008c0714027821a022406b812680471adc03380d700b9005606480dd00460e641d18051009a133c09c80c502e60354566810d004e01dc0ee81e900c600541388903006602dc4ff873e804f16ec4364023818a016c06482d900b6032419e87e7072e0e4c06e8d770b76030405880d900520054011810d0a0a0d342678323009e045c2c3860304460254055402381ba0e5c00a85bb00ee043406480b1016602841ce837b1f3623241b180c70d4e202c0118027099e045c31a843881b30714413401581ba01dc00a40c78142)))) (q (q (ReplayFast.packedGroup 6 0xf9c01286090272154c01d8035014a19f4368847d0116120c00d402591a2031403b8003026e1ff486d87310e8a09c4011c03f005203dc58e8deb1f3a02d41bd82f08043000c3fe873111a2001c2aa8ef708fa1cdc3e180df0bc60f9c0458d1b0037120402b8024801f141c00688d10026049c0628009000201dc00182fd0022037c3108eb11932003c07c84cf030900460f4838d05fa000c86d804d01ee1cc410a874506ae46cc19b8133026a0b24002400d818a2e6401080750a0e01bc1918013024e0024000810d00ee000c021807f0e6e1cc439c87b30e7a1e4c36e81370022040400680070abe009474881050fa602d444f8b1d027204bc04f90db01ee0d04052814b248615cc0c19286801b003401240118006141c0378323099e006c0b48022801b003439e807f1d221f4c05a801102d2062a010c075004204dc004801310020224093807700061ff439c871501fa01440ae80c5021a01dc00980030ffa1cdc3bb8453024e00047b08081002e106409984cf09aa44b403e88a309c6334408f8dc8804303145cc8001005601d4267810d0026049c0108181026e00be086812d01de041402e402b8012004c0868001024e00846d180c500a20202010c075018a1534282815f1732006400ec807026d006e03b80430033357c39c878f0939004e00080130042100c09c8009011e20543fd80c500ee000c23781730d6e019c05480a302863cda009c00117860bf41978009018a01dc00180210026012c285810f0d6e00aa009c001004223447cd881517860cbc0c9850908961fec00c911b08de006c050814f0266050400984db04ee001c06f86b7014611646ad401380323e6c00d80a1029e0c5409e8141000220542228009002600844688bc305fa0cbc0c9850908961fec0628003099e053482380fd07d21adc05480ef12ca00f471e401b8a12006400088150ff63e6c237911b009e0024009802111a20cdc5e182fd065e064c22580c50006029c5068073015a050418a890302e236d400d84cf01fa0fa435b810100ee019c04880ef02aa0964781401b821a0314593882101be05dc35b80a3008a356a00ccbc305fa4202009cbc305fa3e6c09c801906990026004801b024d00260628b9900ee000c00480130086012403440138ffa039409b4009803a103401888bb11a214140628b9900360cb4000810d00ee000c39b87310e721f0c39e8715001203dc34b8bad0272002c1f4801310760cdc1a28039099e09c4017400b8a0a0004062800300fa002c099808b02b23ec40c084b11ece1532004c7390e2a1cc43a2800900fa04cc6aa88c102b100760628b99006600c40628b99000201dc00189cd0ffa0a4c00e807f010e010417e889d00b2227c8e78b8e806303145cc801b00ee000c07c8031006e27343fe82930082007600e80e5017d01060628b99000601fc04382fd17a2016201bc0c5173200ce39c87150e621d14196800301fa016400e8153001203da018c0010036031407c8b99065a01dc001803705fa01a41fb8bd103020104024873900661c540af8159175a04cc09c800508fa00c2024c0c500b62e62020c0c517321cc402d4037818a2e6403b8003006e1cc40204037821a03145cc832d00ee000c020873900661e3c0a9815f175a04e40188d5f0c8e3a4401b84d3004901063fe813680671f043a2832d0e721c5400480f7006604e4030803080672d94032833d041e234406f85e680631ce43c7849f1abd004e1968361030205740ac8079026633e4193831d027204fc4684009846a23048634001818a2e6401980fd018a043400082fd002604dc138832d000600240b2816300621cc439e802f066e2322018c0770ff9002603b800105fa04dc00187fd021a004c062807700020bf409b803111a20fa400d8271065a144400187370e621f0c3cb873d0f8e13a427281330c86499c2f1820f0172002407580f7063a0cdc267802e806301dc00188bb0062057c3fe87390f1e357c2408037093e49ac09c403b837a205c046402d819e015404d87b10199004e0628b990066012407e812700260124086807700020bf4019813700061ff439887eb005a01043cc833721b61cf413887d30f2e01ec01d80c50c062aec0278505010100ee19b851111a2445401d8062808301dc3fe87390e2a060407e90db1e26049a017c07700821f4c04d402d80ee000c3fe87370eee1cc417e80fd21b6049c07b807b1efa3d840af81630266017c052809b005e357c26a800b005a051c0b54049802600cc00082fd021a01dc024813704e23e6c201911511a20cdc28880030ffa1cc43f587970e7a00ec05180638136058c3e38057899e357a01dc67d0d661adc15c80df01aa07742ab85d7007501267cd833700ee000c0708136802703145cc8049066e031409c803300020bf40868077000603f486d81bd011a1cdc39c87b30f1e004c6af84d502863cdc0b980a500c6133c02040498092031409c803300ee000c7cd879903022e6407e90db024e08bc0464049827200cc00082fd018a01dc00190810092015c179806680af010c39b873901fa436c09380f70e521c5403d8237060a056a024c0c500ee000417e8033210204e40018b990086012439b873901fa436c09387b30e521c543c7807b046e06f40ae8013069a06046af884d1bca236445f40499aaa03da019c001018a) (ReplayFast.packedGroup 4 0x1ce438a801b03020cdc1b086a90a9a1a74353878f0e621d1439d807f0576127405a84cf020200b424186490a9e15542a980070272175c942824301b2162400f817b002a2b5200dd0c7004e057200cc3370f32060409b8003008e1ff200bc089001a003c4688013024e0024000810d002e0e3400c801d001a003c0098127018a002400080030e721c5402882950045006600e80fd07d21ce438a87370eee000c028841902ba114c0c0854d0a0a006200bc0890026049c03b801b0112003c0068013024e031400480010006057c01080270046243407f80168047057c03e816d010207846d1854c8043054c468810d00ee27341398d5506ae1cc409981c3042a1d1403e8005015e055c74881850059006e02687310e8a08d407b400f818a2e640008507001a23440098127018a002403b8003001e04dc3fe82710e621d1401090db0046006c004810d00260034468800100ee000c00781370ffa436c09385070e721b741388609084204e42a68553007638bc0c0802f0262134c0be401b80360024009800d11a2000406280770006003c09b87fd0e6e1f0c86d81270a0e008401286090272154c04f803b107646c401a8611041e02943568fab0d9a030c763401b8012004c00688d10002031403b8003001e04dc3fe90db024e141c010873104e2)) (q (ReplayFast.packedGroup 2 0x44003815f11a201dc00180430e621ce43a287150f1e002c05a8dcf005a055c002813300a2056a008c8d100ee0bf42e38b410132004406f862100a2386a003c017066e02240078013024e002403b80030032010c39c8715003606041b18001000600240098127001e043403b800d11a2022400b80190086) (q (ReplayFast.packedGroup 1 0x31403b80010012004c093800d001e022400b83370022001c002879903020144011813300a604da002c10d000200240098127001a003c0448017066e) (ReplayFast.packedGroup 0 0x6a8921d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32116 : (runProg 6 (evenMask 217) (s32116,get4 s32116 0) p32116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h23 h64 h76 h79 h84 h88 h99 h108 h120 h124 h127
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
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
  have good : Claims4 f s32116 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4002 u76 76),(R (R Z7698 u88 88) u99 99),(R u1 Z5 1)⟩,⟨(R u84 Z1016 84),(R Z5338 u124 124),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1914,Z6298,Z1914,Z1914⟩,⟨Z2771,(R Z6971 u88 88),Z2771,Z2771⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),Z4496,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u121 Z1274 121),(R Z5530 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),(R Z6526 u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z7097,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,(R (R Z4798 u76 76) u127 127),Z493,Z493⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5759 u124 124),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u126 Z2382 126),Z6755,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3427,Z7228,Z3427,Z3427⟩⟩,⟨⟨Z758,(R Z4976 u120 120),Z758,Z758⟩,⟨Z1726,Z5976,Z1726,Z1726⟩,⟨Z2598,Z6860,Z2598,Z2598⟩,⟨Z3692,Z7467,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4056,(R Z7753 u99 99),(R u65 Z30 65)⟩,⟨(R Z1070 u87 87),(R Z5394 u120 120),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1953,Z6380,Z1953,Z1953⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z7011,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4602,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1326,(R Z5631 u127 127),Z1326,Z1326⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6602 u99 99),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3205 126),(R Z7126 u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z552,(R (R Z4846 u76 76) u120 120),Z552,Z552⟩,⟨Z1499,(R Z5794 u124 124),Z1499,Z1499⟩,⟨Z2428,Z6780,Z2428,Z2428⟩,⟨Z3475,Z7269,Z3475,Z3475⟩⟩,⟨⟨(R u1 Z814 1),(R Z5034 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,Z6018,Z1757,Z1757⟩,⟨Z2634,Z6889,Z2634,Z2634⟩,⟨Z3738,(R Z7539 u99 99),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4224,Z7803,(R u65 Z62 65)⟩,⟨Z1119,(R (R Z5416 u120 120) u127 127),Z1119,Z1119⟩,⟨Z1975,Z6432,Z1975,Z1975⟩,⟨(R u57 Z2941 57),Z7050,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4702 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,(R Z5685 u124 124),Z1372,Z1372⟩,⟨(R u108 Z2216 108),Z6716,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7152 u99 99),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z635,(R (R Z4874 u76 76) u124 124),Z635,Z635⟩,⟨Z1566,(R Z5829 u120 120),Z1566,Z1566⟩,⟨(R u108 Z2487 108),Z6810,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3578,Z7318,Z3578,Z3578⟩⟩,⟨⟨(R u84 Z891 84),(R Z5219 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1821,Z6114,Z1821,Z1821⟩,⟨Z2669,Z6907,Z2669,Z2669⟩,⟨Z3799,Z7594,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z4328,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R Z5480 u127 127),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R (R Z2054 u8 8) u39 39),Z6486,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u121 Z2960 121),Z7070,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z462,(R Z4744 u76 76),Z462,Z462⟩,⟨Z1393,(R Z5722 u120 120),Z1393,Z1393⟩,⟨Z2295,(R Z6737 u88 88),Z2295,Z2295⟩,⟨Z3352,Z7193,Z3352,Z3352⟩⟩,⟨⟨Z680,(R (R (R Z4902 u76 76) u120 120) u127 127),Z680,Z680⟩,⟨(R (R Z1656 u88 88) u128 128),(R (R Z5861 u120 120) u127 127),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u121 Z2547 121),(R Z6834 u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,(R Z7416 u99 99),Z3649,Z3649⟩⟩,⟨⟨(R u23 Z935 23),(R Z5283 u124 124),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u108 Z1862 108),Z6166,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2735,Z6934,Z2735,Z2735⟩,⟨Z3862,Z7646,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4014 u76 76),(R (R Z7713 u88 88) u99 99),(R u1 Z17 1)⟩,⟨(R u84 Z1020 84),(R Z5361 u124 124),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1922,Z6342,Z1922,Z1922⟩,⟨(R u126 Z2815 126),(R Z6982 u88 88),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z288,(R Z4512 u127 127),Z288,Z288⟩,⟨(R u121 Z1280 121),(R Z5557 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),Z6538,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),Z7105,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z4809 u76 76),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5774,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2390 126),Z6759,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3441,(R (R Z7241 u88 88) u99 99),Z3441,Z3441⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),Z4994,(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1738,(R Z5986 u88 88),Z1738,Z1738⟩,⟨Z2607,(R Z6867 u99 99),Z2607,Z2607⟩,⟨Z3708,Z7481,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4068,Z7760,(R u65 Z34 65)⟩,⟨(R Z1075 u87 87),(R Z5402 u127 127),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1957,Z6404,Z1957,Z1957⟩,⟨(R (R Z2877 u87 87) u127 127),Z7029,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4618 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1337,(R Z5647 u120 120),Z1337,Z1337⟩,⟨(R u108 Z2173 108),(R Z6642 u99 99),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3209 126),(R Z7130 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z560,(R Z4855 u76 76),Z560,Z560⟩,⟨(R u126 Z1536 126),(R Z5804 u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2449 u79 79),Z6785,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3531,(R Z7275 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z843 65),(R Z5052 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,Z6026,Z1761,Z1761⟩,⟨Z2646,Z6893,Z2646,Z2646⟩,⟨Z3756,(R Z7549 u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4244 u120 120),Z7815,(R u65 Z66 65)⟩,⟨(R Z1125 u88 88),(R Z5428 u120 120),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u71 Z2013 71),Z6446,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7055,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4722 u120 120) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1377,(R Z5696 u124 124),Z1377,Z1377⟩,⟨(R u108 Z2225 108),(R Z6720 u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3317,Z7161,Z3317,Z3317⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z4882 u76 76) u127 127),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R Z5835 u120 120) u124 124),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2495,Z6815,Z2495,Z2495⟩,⟨Z3593,Z7333,Z3593,Z3593⟩⟩,⟨⟨Z899,(R Z5232 u120 120),Z899,Z899⟩,⟨Z1828,Z6124,Z1828,Z1828⟩,⟨Z2677,Z6914,Z2677,Z2677⟩,⟨Z3806,(R Z7605 u99 99),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4348,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u23 Z1191 23),(R Z5498 u127 127),(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨Z2061,(R Z6496 u88 88),Z2061,Z2061⟩,⟨(R u121 Z2964 121),Z7074,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z473,(R (R Z4749 u76 76) u124 124),Z473,Z473⟩,⟨Z1398,Z5738,Z1398,Z1398⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6741 u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3359,Z7200,Z3359,Z3359⟩⟩,⟨⟨Z684,Z4931,Z684,Z684⟩,⟨(R u1 Z1663 1),(R (R Z5866 u120 120) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2556,Z6840,Z2556,Z2556⟩,⟨Z3658,Z7444,Z3658,Z3658⟩⟩,⟨⟨(R u84 Z952 84),(R Z5301 u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1879,Z6188,Z1879,Z1879⟩,⟨(R (R Z2744 u54 54) u61 61),Z6941,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3875,Z7651,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4026 u76 76),(R Z7741 u99 99),(R u65 Z21 65)⟩,⟨(R u23 Z1024 23),(R Z5372 u127 127),(R u23 Z1024 23),(R u23 Z1024 23)⟩,⟨Z1928,Z6356,Z1928,Z1928⟩,⟨Z2825,Z6993,Z2825,Z2825⟩⟩,⟨⟨Z293,Z4540,Z293,Z293⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5585 u120 120) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z6550,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7109,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4813 u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1484,(R Z5780 u120 120),Z1484,Z1484⟩,⟨Z2401,Z6765,Z2401,Z2401⟩,⟨Z3454,Z7249,Z3454,Z3454⟩⟩,⟨⟨Z799,(R Z5009 u120 120),Z799,Z799⟩,⟨Z1744,Z5994,Z1744,Z1744⟩,⟨Z2612,Z6876,Z2612,Z2612⟩,⟨Z3715,Z7503,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4116 u124 124),Z7767,(R u1 Z38 1)⟩,⟨Z1082,(R Z5407 u127 127),Z1082,Z1082⟩,⟨Z1963,Z6412,Z1963,Z1963⟩,⟨Z2888,Z7040,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z367 71),(R Z4662 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1341,(R (R Z5651 u120 120) u127 127),Z1341,Z1341⟩,⟨Z2187,Z6662,Z2187,Z2187⟩,⟨Z3231,Z7136,Z3231,Z3231⟩⟩,⟨⟨(R Z572 u44 44),(R Z4862 u76 76),(R Z572 u44 44),(R Z572 u44 44)⟩,⟨(R u126 Z1544 126),(R Z5812 u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6790,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3563,Z7295,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5056 u124 124) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1767,Z6046,Z1767,Z1767⟩,⟨Z2661,Z6898,Z2661,Z2661⟩,⟨Z3778,Z7572,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4274,(R Z7830 u99 99),(R u65 Z70 65)⟩,⟨(R u23 (R u7 Z1132 7) 23),(R Z5441 u124 124),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R Z2024 u99 99),Z6454,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2952 121),Z7059,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z436,(R (R Z4730 u124 124) u127 127),Z436,Z436⟩,⟨Z1385,(R Z5700 u124 124),Z1385,Z1385⟩,⟨(R u108 Z2270 108),Z6728,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3321,Z7174,Z3321,Z3321⟩⟩,⟨⟨Z653,(R (R Z4891 u76 76) u120 120),Z653,Z653⟩,⟨Z1614,(R Z5842 u127 127),Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z6821,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,(R Z7343 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u84 Z904 84),(R Z5255 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1837,Z6132,Z1837,Z1837⟩,⟨(R Z2689 u20 20),Z6919,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3833,(R Z7616 u99 99),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4384,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5505 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2077 u120 120),(R (R Z6506 u88 88) u99 99),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3019 57),Z7080,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z485,(R Z4774 u76 76),Z485,Z485⟩,⟨Z1407,(R Z5745 u124 124),Z1407,Z1407⟩,⟨Z2336,Z6746,Z2336,Z2336⟩,⟨Z3376,Z7215,Z3376,Z3376⟩⟩,⟨⟨Z693,(R Z4936 u127 127),Z693,Z693⟩,⟨(R u65 Z1694 65),(R (R Z5870 u120 120) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6845,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3671,Z7450,Z3671,Z3671⟩⟩,⟨⟨(R u84 Z999 84),(R Z5309 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1899,Z6226,Z1899,Z1899⟩,⟨Z2757,Z6957,Z2757,Z2757⟩,⟨(R Z3976 u76 76),(R Z7672 u99 99),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4038 u76 76) u120 120),Z7746,(R u65 Z26 65)⟩,⟨(R Z1048 u5 5),(R Z5381 u127 127),(R Z1048 u5 5),(R Z1048 u5 5)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6364,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u23 Z2832 23),Z6999,(R u23 Z2832 23),(R u23 Z2832 23)⟩⟩,⟨⟨Z297,(R Z4580 u120 120),Z297,Z297⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5606 u124 124),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2145,Z6568,Z2145,Z2145⟩,⟨(R u126 Z3197 126),(R Z7119 u88 88),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z547,(R (R Z4835 u76 76) u120 120),Z547,Z547⟩,⟨Z1495,(R (R Z5787 u120 120) u127 127),Z1495,Z1495⟩,⟨Z2413,Z6769,Z2413,Z2413⟩,⟨Z3469,Z7256,Z3469,Z3469⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z5019 u124 124),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1753,(R Z6004 u99 99),Z1753,Z1753⟩,⟨Z2623,Z6885,Z2623,Z2623⟩,⟨Z3722,(R Z7516 u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4214,(R Z7797 u99 99),(R u1 Z42 1)⟩,⟨Z1107,(R Z5412 u120 120),Z1107,Z1107⟩,⟨Z1971,(R Z6422 u99 99),Z1971,Z1971⟩,⟨(R u64 Z2898 64),Z7044,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4674,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1363,(R Z5662 u127 127),Z1363,Z1363⟩,⟨(R Z2210 u44 44),Z6702,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7142,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z4868 u76 76),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1554,Z5817,Z1554,Z1554⟩,⟨(R u64 Z2474 64),(R Z6795 u88 88),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3569,(R Z7300 u99 99),Z3569,Z3569⟩⟩,⟨⟨Z869,(R Z5205 u120 120),Z869,Z869⟩,⟨(R (R Z1790 u3 3) u39 39),Z6062,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R Z2665 u99 99),Z6903,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3784,Z7589,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4304 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R Z5463 u127 127),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2044,Z6472,Z2044,Z2044⟩,⟨(R u121 Z2956 121),Z7065,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z453,(R Z4736 u76 76),Z453,Z453⟩,⟨Z1389,(R (R Z5705 u120 120) u124 124),Z1389,Z1389⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6733,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨Z3333,Z7178,Z3333,Z3333⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4896 u76 76) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1638,(R Z5854 u120 120),Z1638,Z1638⟩,⟨(R u121 Z2538 121),(R Z6829 u88 88),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3642,Z7357,Z3642,Z3642⟩⟩,⟨⟨Z910,(R Z5265 u120 120),Z910,Z910⟩,⟨(R u108 Z1858 108),Z6150,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u84 Z2702 84),Z6923,(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3854,(R (R Z7636 u88 88) u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z247,(R Z4412 u120 120),Z247,Z247⟩,⟨(R u121 Z1265 121),Z5517,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2081 u120 120),(R Z6514 u88 88),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3029 57),Z7085,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4793 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1421,(R Z5749 u127 127),Z1421,Z1421⟩,⟨Z2346,Z6751,Z2346,Z2346⟩,⟨Z3415,(R Z7220 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z701,(R Z4950 u124 124),Z701,Z701⟩,⟨(R Z1706 u99 99),Z5964,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2589,Z6851,Z2589,Z2589⟩,⟨Z3677,Z7462,Z3677,Z3677⟩⟩,⟨⟨(R u84 Z1006 84),Z5321,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1905,(R Z6250 u88 88),Z1905,Z1905⟩,⟨Z2766,(R Z6964 u99 99),Z2766,Z2766⟩,⟨(R Z3988 u76 76),(R (R Z7690 u88 88) u99 99),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4006 u76 76),(R (R Z7705 u88 88) u99 99),(R u1 Z6 1)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z5349 u120 120),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1919,Z6304,Z1919,Z1919⟩,⟨(R u126 Z2803 126),Z6972,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R Z271 u5 5) u8 8),(R Z4504 u120 120),(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R u121 Z1276 121),(R Z5540 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),(R Z6528 u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),Z7098,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z497,(R Z4799 u76 76),Z497,Z497⟩,⟨Z1447,(R Z5766 u124 124),Z1447,Z1447⟩,⟨(R u126 Z2384 126),Z6756,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3430,Z7232,Z3430,Z3430⟩⟩,⟨⟨Z771,Z4979,Z771,Z771⟩,⟨Z1729,Z5978,Z1729,Z1729⟩,⟨Z2599,Z6861,Z2599,Z2599⟩,⟨Z3694,(R Z7469 u99 99),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4058,Z7754,(R u65 Z31 65)⟩,⟨(R Z1072 u87 87),(R Z5395 u124 124),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z1954,Z6382,Z1954,Z1954⟩,⟨(R (R Z2874 u87 87) u120 120),Z7013,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4610 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1328,(R Z5635 u120 120),Z1328,Z1328⟩,⟨(R u108 Z2164 108),Z6618,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3206 126),(R Z7127 u88 88),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z554,(R (R Z4847 u76 76) u124 124),Z554,Z554⟩,⟨(R u126 Z1530 126),(R Z5795 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2429,(R Z6782 u88 88),Z2429,Z2429⟩,⟨Z3491,Z7270,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z817 1),(R Z5044 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,Z6020,Z1758,Z1758⟩,⟨Z2635,(R Z6890 u88 88),Z2635,Z2635⟩,⟨Z3739,Z7541,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4228,Z7806,(R u65 Z63 65)⟩,⟨Z1121,(R (R Z5417 u124 124) u127 127),Z1121,Z1121⟩,⟨Z1976,Z6438,Z1976,Z1976⟩,⟨(R u57 Z2945 57),Z7051,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4704 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,(R Z5691 u124 124),Z1373,Z1373⟩,⟨(R u108 Z2219 108),Z6717,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7155 u99 99),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z644,(R (R Z4875 u76 76) u127 127),Z644,Z644⟩,⟨(R u23 Z1568 23),(R Z5831 u127 127),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2489,(R Z6811 u99 99),Z2489,Z2489⟩,⟨Z3581,Z7320,Z3581,Z3581⟩⟩,⟨⟨(R u84 Z892 84),(R Z5220 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1822,Z6116,Z1822,Z1822⟩,⟨Z2671,Z6909,Z2671,Z2671⟩,⟨Z3800,Z7595,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z4340,(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R Z5486 u124 124),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6490,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u121 Z2961 121),(R Z7071 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z464,(R Z4745 u76 76),Z464,Z464⟩,⟨Z1394,(R Z5723 u124 124),Z1394,Z1394⟩,⟨Z2310,Z6738,Z2310,Z2310⟩,⟨Z3353,Z7194,Z3353,Z3353⟩⟩,⟨⟨Z681,(R (R (R Z4903 u76 76) u124 124) u127 127),Z681,Z681⟩,⟨(R (R Z1657 u88 88) u128 128),(R (R Z5862 u124 124) u127 127),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u121 Z2548 121),(R Z6836 u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,Z7418,Z3651,Z3651⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z5284 u127 127),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u108 Z1864 108),Z6178,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6936,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3864,Z7647,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4018 u76 76),(R (R Z7716 u88 88) u99 99),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z5362 u127 127),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z1923,Z6350,Z1923,Z1923⟩,⟨(R u126 Z2816 126),(R Z6983 u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z290,Z4518,Z290,Z290⟩,⟨Z1282,(R Z5582 u124 124),Z1282,Z1282⟩,⟨(R u121 Z2119 121),(R Z6542 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3069 u124 124) u127 127),Z7106,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R (R Z4810 u76 76) u120 120),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5776 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z6761,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3443,(R Z7243 u88 88),Z3443,Z3443⟩⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R Z4999 u120 120),(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨Z1739,(R Z5988 u88 88),Z1739,Z1739⟩,⟨Z2608,Z6869,Z2608,Z2608⟩,⟨Z3710,Z7491,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z35,Z4082,Z7761,Z35⟩,⟨Z1076,Z5403,Z1076,Z1076⟩,⟨Z1960,(R Z6406 u88 88),Z1960,Z1960⟩,⟨Z2884,Z7036,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z362 71),Z4624,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1338,(R Z5648 u124 124),Z1338,Z1338⟩,⟨(R u108 Z2175 108),(R Z6646 u99 99),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7131,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z563,(R (R Z4856 u76 76) u120 120),Z563,Z563⟩,⟨(R u126 Z1539 126),(R Z5806 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6786 u99 99),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3534,(R Z7276 u99 99),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z845 65),(R Z5053 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,Z6028,Z1762,Z1762⟩,⟨Z2652,(R Z6894 u99 99),Z2652,Z2652⟩,⟨Z3763,Z7554,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4248 u124 124),(R Z7824 u99 99),(R u65 Z67 65)⟩,⟨(R Z1126 u88 88),(R Z5429 u124 124),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u71 Z2018 71),Z6448,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2949 121),Z7056,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4724 u120 120) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1378,(R Z5697 u127 127),Z1378,Z1378⟩,⟨Z2228,Z6721,Z2228,Z2228⟩,⟨Z3318,Z7164,Z3318,Z3318⟩⟩,⟨⟨Z650,(R (R Z4886 u76 76) u120 120),Z650,Z650⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R Z5836 u120 120) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R u108 Z2498 108),Z6816,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3594,Z7334,Z3594,Z3594⟩⟩,⟨⟨(R u84 Z901 84),(R Z5233 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1830,(R Z6126 u88 88),Z1830,Z1830⟩,⟨Z2678,Z6916,Z2678,Z2678⟩,⟨Z3823,Z7607,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4356,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1197,(R Z5502 u127 127),Z1197,Z1197⟩,⟨Z2067,(R Z6498 u88 88),Z2067,Z2067⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7075 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z476,(R (R Z4750 u76 76) u127 127),Z476,Z476⟩,⟨Z1401,(R Z5740 u120 120),Z1401,Z1401⟩,⟨(R (R Z2320 u46 46) u61 61),Z6742,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3372,Z7201,Z3372,Z3372⟩⟩,⟨⟨Z686,Z4933,Z686,Z686⟩,⟨(R u1 Z1666 1),(R (R Z5867 u120 120) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R Z6841 u99 99),Z2560,Z2560⟩,⟨Z3661,Z7445,Z3661,Z3661⟩⟩,⟨⟨Z958,(R Z5305 u124 124),Z958,Z958⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z6190 u88 88),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z2748,Z6949,Z2748,Z2748⟩,⟨Z3880,Z7654,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4028 u76 76),Z7742,(R u65 Z22 65)⟩,⟨(R u23 Z1025 23),Z5376,(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨Z1931,(R Z6358 u88 88),Z1931,Z1931⟩,⟨Z2826,(R Z6994 u99 99),Z2826,Z2826⟩⟩,⟨⟨Z294,(R Z4544 u120 120),Z294,Z294⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5586 u124 124) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z6562,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7112,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4823 u76 76) u120 120),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1485,(R Z5781 u124 124),Z1485,Z1485⟩,⟨Z2402,Z6766,Z2402,Z2402⟩,⟨Z3455,(R Z7250 u99 99),Z3455,Z3455⟩⟩,⟨⟨Z800,(R Z5010 u124 124),Z800,Z800⟩,⟨Z1746,Z5998,Z1746,Z1746⟩,⟨Z2613,Z6881,Z2613,Z2613⟩,⟨Z3716,Z7506,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4120 u127 127),Z7768,(R u1 Z39 1)⟩,⟨Z1088,(R Z5409 u120 120),Z1088,Z1088⟩,⟨Z1966,Z6414,Z1966,Z1966⟩,⟨(R u64 Z2895 64),Z7041,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4664 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1347,(R (R Z5652 u124 124) u127 127),Z1347,Z1347⟩,⟨Z2189,Z6666,Z2189,Z2189⟩,⟨(R Z3237 u61 61),(R Z7138 u99 99),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z599,(R (R Z4865 u76 76) u120 120),Z599,Z599⟩,⟨(R u126 Z1545 126),(R (R Z5814 u120 120) u124 124),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2454,Z6791,Z2454,Z2454⟩,⟨Z3564,(R Z7296 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z856 65),Z5198,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,Z6050,Z1773,Z1773⟩,⟨(R Z2662 u99 99),Z6899,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3780,(R Z7578 u88 88),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4276,Z7840,(R u65 Z71 65)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R Z5452 u124 124),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z2030,Z6456,Z2030,Z2030⟩,⟨(R u121 Z2953 121),(R Z7061 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z440,(R (R Z4732 u124 124) u127 127),Z440,Z440⟩,⟨Z1386,(R Z5701 u127 127),Z1386,Z1386⟩,⟨(R u108 Z2273 108),Z6729,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3324,Z7175,Z3324,Z3324⟩⟩,⟨⟨Z654,(R (R Z4892 u76 76) u124 124),Z654,Z654⟩,⟨Z1623,(R (R Z5850 u120 120) u124 124),Z1623,Z1623⟩,⟨(R u57 Z2512 57),Z6823,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3633,(R Z7345 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u84 Z905 84),(R Z5256 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1844 u44 44),Z6134,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2690 u20 20),Z6920,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3837,Z7624,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4388,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1242 57),(R (R Z5506 u120 120) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,(R (R Z6508 u88 88) u99 99),Z2078,Z2078⟩,⟨(R u57 Z3020 57),Z7082,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z486,(R (R Z4781 u76 76) u120 120),Z486,Z486⟩,⟨Z1410,(R Z5746 u127 127),Z1410,Z1410⟩,⟨Z2342,Z6747,Z2342,Z2342⟩,⟨Z3378,(R Z7216 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z695,Z4938,Z695,Z695⟩,⟨(R u65 Z1695 65),(R (R Z5871 u124 124) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6846,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3672,Z7451,Z3672,Z3672⟩⟩,⟨⟨(R u84 Z1000 84),(R (R Z5310 u120 120) u124 124),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1900,Z6240,Z1900,Z1900⟩,⟨Z2758,Z6959,Z2758,Z2758⟩,⟨(R Z3982 u76 76),Z7680,(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4042 u76 76) u124 124),(R Z7749 u99 99),(R u65 Z27 65)⟩,⟨Z1054,(R Z5387 u120 120),Z1054,Z1054⟩,⟨(R (R Z1949 u46 46) u54 54),Z6366,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2836,Z7000,Z2836,Z2836⟩⟩,⟨⟨Z298,(R Z4582 u124 124),Z298,Z298⟩,⟨Z1315,(R Z5615 u124 124),Z1315,Z1315⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6582,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3198 126),(R (R Z7121 u88 88) u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z548,(R (R Z4837 u76 76) u127 127),Z548,Z548⟩,⟨Z1496,(R (R Z5788 u124 124) u127 127),Z1496,Z1496⟩,⟨(R (R Z2423 u15 15) u39 39),Z6770,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3470,(R Z7265 u99 99),Z3470,Z3470⟩⟩,⟨⟨(R Z808 u79 79),(R Z5020 u127 127),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1754,Z6006,Z1754,Z1754⟩,⟨Z2629,Z6886,Z2629,Z2629⟩,⟨Z3733,(R Z7520 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4216,(R Z7798 u99 99),(R u1 Z43 1)⟩,⟨Z1108,(R Z5413 u124 124),Z1108,Z1108⟩,⟨Z1972,(R Z6424 u99 99),Z1972,Z1972⟩,⟨(R Z2901 u54 54),(R Z7046 u99 99),(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4684 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1364,(R Z5670 u124 124),Z1364,Z1364⟩,⟨(R Z2212 u44 44),Z6710,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7143,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z4869 u76 76),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1557,(R Z5821 u124 124),Z1557,Z1557⟩,⟨(R u108 Z2481 108),Z6806,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3570,Z7302,Z3570,Z3570⟩⟩,⟨⟨Z873,(R Z5206 u124 124),Z873,Z873⟩,⟨(R (R Z1791 u3 3) u39 39),Z6082,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2666,Z6904,Z2666,Z2666⟩,⟨Z3789,(R Z7590 u99 99),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4306 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R Z5471 u124 124),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z2047,Z6474,Z2047,Z2047⟩,⟨(R u121 Z2957 121),Z7066,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z456,(R Z4739 u76 76),Z456,Z456⟩,⟨Z1390,(R (R Z5706 u120 120) u127 127),Z1390,Z1390⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z6734,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨Z3335,Z7189,Z3335,Z3335⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4898 u76 76) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1644,(R Z5855 u124 124),Z1644,Z1644⟩,⟨(R u121 Z2541 121),(R Z6831 u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,Z7406,Z3644,Z3644⟩⟩,⟨⟨Z915,(R Z5266 u124 124),Z915,Z915⟩,⟨(R u108 Z1859 108),Z6158,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u84 Z2708 84),(R Z6925 u99 99),(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨Z3858,(R Z7640 u88 88),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z267,(R Z4416 u124 124),Z267,Z267⟩,⟨(R u121 Z1268 121),(R Z5519 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2082 u120 120),(R Z6516 u88 88),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3030 57),Z7092,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4795 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u84 Z1422 84),(R (R Z5750 u120 120) u124 124),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2347,Z6752,Z2347,Z2347⟩,⟨Z3422,Z7222,Z3422,Z3422⟩⟩,⟨⟨Z702,(R Z4951 u127 127),Z702,Z702⟩,⟨Z1712,Z5968,Z1712,Z1712⟩,⟨Z2590,(R Z6856 u99 99),Z2590,Z2590⟩,⟨Z3689,Z7463,Z3689,Z3689⟩⟩,⟨⟨(R u84 Z1010 84),(R Z5324 u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1908,(R Z6252 u88 88),Z1908,Z1908⟩,⟨Z2767,Z6966,Z2767,Z2767⟩,⟨(R Z3992 u76 76),(R Z7692 u88 88),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4010 u76 76),(R Z7707 u88 88),(R u1 Z7 1)⟩,⟨(R (R u84 Z1018 84) u88 88),(R Z5351 u127 127),(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z1920,(R Z6306 u88 88),Z1920,Z1920⟩,⟨(R u126 Z2806 126),Z6973,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z286,(R Z4506 u124 124),Z286,Z286⟩,⟨(R u121 Z1277 121),(R Z5549 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2112 121),(R Z6530 u88 88),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),(R Z7100 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z503,(R Z4800 u76 76),Z503,Z503⟩,⟨Z1461,(R Z5771 u120 120),Z1461,Z1461⟩,⟨(R u126 Z2386 126),(R Z6757 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3433,(R Z7238 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R (R Z779 u8 8) u15 15),Z4982,(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨Z1734,Z5980,Z1734,Z1734⟩,⟨Z2602,Z6862,Z2602,Z2602⟩,⟨Z3696,(R Z7471 u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4060,Z7756,(R u65 Z32 65)⟩,⟨(R Z1073 u87 87),(R Z5396 u127 127),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z1955,Z6394,Z1955,Z1955⟩,⟨(R (R (R Z2875 u87 87) u120 120) u127 127),(R Z7017 u99 99),(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R (R Z2875 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4614 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1331,(R Z5637 u127 127),Z1331,Z1331⟩,⟨(R u108 Z2166 108),Z6622,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3207 126),Z7128,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z557,(R (R Z4848 u76 76) u127 127),Z557,Z557⟩,⟨(R u126 Z1533 126),Z5796,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2432,Z6783,Z2432,Z2432⟩,⟨Z3503,Z7271,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z823 1),(R Z5046 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1759,Z6022,Z1759,Z1759⟩,⟨Z2640,Z6891,Z2640,Z2640⟩,⟨Z3750,Z7543,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4230,Z7809,(R u65 Z64 65)⟩,⟨(R Z1123 u88 88),Z5424,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u71 Z2007 71),Z6440,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),Z7052,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4712 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1374,Z5693,Z1374,Z1374⟩,⟨(R u108 Z2221 108),Z6718,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7156 u99 99),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R Z646 u79 79),(R Z4876 u76 76),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1580,(R Z5832 u120 120),Z1580,Z1580⟩,⟨(R u108 Z2491 108),Z6812,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3589,Z7322,Z3589,Z3589⟩⟩,⟨⟨(R u84 Z894 84),(R Z5221 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1824,Z6118,Z1824,Z1824⟩,⟨Z2672,Z6911,Z2672,Z2672⟩,⟨Z3801,Z7596,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z4342,(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R u23 Z1184 23),(R Z5491 u120 120),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R Z2056 u8 8),Z6492,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u121 Z2962 121),Z7072,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z465,(R Z4746 u76 76),Z465,Z465⟩,⟨Z1395,(R Z5724 u127 127),Z1395,Z1395⟩,⟨(R (R Z2316 u46 46) u61 61),Z6739,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3355,Z7196,Z3355,Z3355⟩⟩,⟨⟨Z682,Z4921,Z682,Z682⟩,⟨(R (R Z1658 u88 88) u128 128),(R Z5864 u124 124),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R u121 Z2550 121),(R Z6837 u88 88),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3653,(R Z7436 u88 88),Z3653,Z3653⟩⟩,⟨⟨(R u84 Z945 84),(R Z5290 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1867 u99 99),Z6180,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6937,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3866,Z7649,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4020 u76 76),(R Z7725 u88 88),(R u65 Z19 65)⟩,⟨(R (R u84 Z1022 84) u88 88),(R Z5370 u120 120),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z1924,Z6352,Z1924,Z1924⟩,⟨(R u126 Z2818 126),(R Z6990 u88 88),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z291,Z4528,Z291,Z291⟩,⟨Z1288,(R Z5583 u127 127),Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z6546,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3076 64),(R Z7107 u88 88),(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z4811 u76 76) u124 124),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1475,(R Z5777 u124 124),Z1475,Z1475⟩,⟨(R u126 Z2393 126),Z6762,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,(R Z7247 u88 88),Z3446,Z3446⟩⟩,⟨⟨(R Z784 u8 8),(R Z5000 u124 124),(R Z784 u8 8),(R Z784 u8 8)⟩,⟨Z1741,Z5990,Z1741,Z1741⟩,⟨Z2610,Z6872,Z2610,Z2610⟩,⟨Z3712,(R Z7494 u99 99),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4084,Z7762,(R u1 Z36 1)⟩,⟨Z1077,(R Z5405 u120 120),Z1077,Z1077⟩,⟨Z1961,(R Z6408 u88 88),Z1961,Z1961⟩,⟨Z2885,Z7037,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z364 71),(R Z4644 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1339,(R Z5649 u127 127),Z1339,Z1339⟩,⟨(R u108 Z2177 108),(R Z6650 u99 99),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u64 Z3219 64),Z7132,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z569 u44 44),(R (R Z4857 u76 76) u124 124),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨(R u126 Z1541 126),(R Z5809 u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6787,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3550,Z7278,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5054 u120 120) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,Z6030,Z1763,Z1763⟩,⟨Z2657,Z6895,Z2657,Z2657⟩,⟨Z3775,Z7558,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4256,(R Z7825 u99 99),(R u65 Z68 65)⟩,⟨Z1127,Z5439,Z1127,Z1127⟩,⟨(R u71 Z2019 71),(R Z6450 u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2950 121),(R Z7057 u88 88),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4726 u120 120) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,Z5698,Z1379,Z1379⟩,⟨(R Z2241 u99 99),(R Z6724 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3319,Z7165,Z3319,Z3319⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4888 u76 76) u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R Z5837 u124 124) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R Z2504 u128 128),(R Z6818 u88 88),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3595,Z7341,Z3595,Z3595⟩⟩,⟨⟨(R u84 Z902 84),Z5243,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1831,(R Z6128 u88 88),Z1831,Z1831⟩,⟨Z2680,Z6917,Z2680,Z2680⟩,⟨Z3829,Z7609,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4362 u124 124),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1208 u8 8) u20 20),(R Z5503 u120 120),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨Z2071,(R Z6500 u88 88),Z2071,Z2071⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7077,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z483,(R Z4768 u76 76),Z483,Z483⟩,⟨Z1404,(R Z5741 u124 124),Z1404,Z1404⟩,⟨Z2332,Z6743,Z2332,Z2332⟩,⟨Z3373,Z7203,Z3373,Z3373⟩⟩,⟨⟨Z689,(R Z4934 u120 120),Z689,Z689⟩,⟨(R u1 Z1672 1),(R (R Z5868 u124 124) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2563,Z6842,Z2563,Z2563⟩,⟨Z3663,(R Z7446 u99 99),Z3663,Z3663⟩⟩,⟨⟨(R Z969 u87 87),(R Z5306 u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z6192 u88 88),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨Z2749,Z6950,Z2749,Z2749⟩,⟨Z3881,Z7659,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4030 u76 76),Z7743,(R u65 Z23 65)⟩,⟨Z1032,(R Z5379 u120 120),Z1032,Z1032⟩,⟨Z1937,(R Z6360 u88 88),Z1937,Z1937⟩,⟨Z2827,Z6995,Z2827,Z2827⟩⟩,⟨⟨Z295,(R Z4548 u124 124),Z295,Z295⟩,⟨(R Z1312 u58 58),(R Z5595 u120 120),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2128 121),Z6564,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7113,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4824 u76 76) u124 124),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1487,(R Z5784 u124 124),Z1487,Z1487⟩,⟨Z2404,Z6767,Z2404,Z2404⟩,⟨Z3456,Z7252,Z3456,Z3456⟩⟩,⟨⟨Z804,Z5015,Z804,Z804⟩,⟨Z1750,Z6000,Z1750,Z1750⟩,⟨Z2619,Z6883,Z2619,Z2619⟩,⟨Z3718,Z7510,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4192,Z7774,(R u1 Z40 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5410 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1968,Z6416,Z1968,Z1968⟩,⟨(R u64 Z2896 64),(R Z7042 u88 88),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R Z386 u88 88),(R Z4666 u124 124),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1349,(R Z5660 u120 120),Z1349,Z1349⟩,⟨Z2207,Z6682,Z2207,Z2207⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7139,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z609,(R (R Z4866 u76 76) u124 124),Z609,Z609⟩,⟨(R u126 Z1546 126),(R (R Z5815 u120 120) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2463,Z6793,Z2463,Z2463⟩,⟨Z3566,Z7297,Z3566,Z3566⟩⟩,⟨⟨Z859,Z5203,Z859,Z859⟩,⟨(R (R Z1787 u3 3) u39 39),Z6054,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R Z2663 u99 99),Z6900,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3782,(R (R Z7581 u88 88) u99 99),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z87,Z4284,Z7846,Z87⟩,⟨(R u23 (R u7 Z1137 7) 23),(R Z5461 u120 120),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨Z2041,Z6460,Z2041,Z2041⟩,⟨(R u121 Z2954 121),Z7062,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z443,(R Z4734 u76 76),Z443,Z443⟩,⟨Z1387,(R Z5702 u120 120),Z1387,Z1387⟩,⟨(R u108 Z2279 108),Z6731,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3326,Z7176,Z3326,Z3326⟩⟩,⟨⟨Z657,(R (R Z4893 u76 76) u127 127),Z657,Z657⟩,⟨Z1633,(R (R Z5851 u120 120) u127 127),Z1633,Z1633⟩,⟨(R u57 Z2518 57),Z6826,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,(R (R Z7346 u88 88) u99 99),Z3635,Z3635⟩⟩,⟨⟨(R u84 Z906 84),(R Z5257 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 Z1855 108),Z6138,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2691 u20 20),(R Z6921 u88 88),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3840,(R Z7633 u88 88),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4392,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1244 57),(R (R Z5507 u120 120) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2079 u120 120),(R Z6510 u88 88),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3021 57),Z7083,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4782 u76 76) u124 124),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1413,(R Z5747 u120 120),Z1413,Z1413⟩,⟨Z2344,Z6748,Z2344,Z2344⟩,⟨Z3380,Z7217,Z3380,Z3380⟩⟩,⟨⟨Z699,Z4946,Z699,Z699⟩,⟨(R u65 Z1703 65),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6847,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3674,Z7452,Z3674,Z3674⟩⟩,⟨⟨(R u84 Z1004 84),(R (R Z5311 u120 120) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1902,Z6244,Z1902,Z1902⟩,⟨Z2761,(R Z6960 u88 88),Z2761,Z2761⟩,⟨(R Z3984 u76 76),Z7685,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4044 u76 76) u124 124),(R Z7751 u99 99),(R u65 Z28 65)⟩,⟨Z1058,(R Z5388 u124 124),Z1058,Z1058⟩,⟨(R (R Z1950 u46 46) u54 54),Z6370,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u23 Z2838 23),Z7001,(R u23 Z2838 23),(R u23 Z2838 23)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4584 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1322,Z5620,Z1322,Z1322⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6594,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3199 126),(R Z7122 u88 88),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z549,(R Z4838 u76 76),Z549,Z549⟩,⟨Z1497,Z5790,Z1497,Z1497⟩,⟨(R (R Z2425 u15 15) u39 39),(R Z6772 u99 99),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3471,Z7266,Z3471,Z3471⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z5026 u120 120),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1755,Z6008,Z1755,Z1755⟩,⟨Z2632,Z6887,Z2632,Z2632⟩,⟨Z3735,Z7526,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4218,(R Z7800 u99 99),(R u1 Z44 1)⟩,⟨Z1110,(R Z5414 u127 127),Z1110,Z1110⟩,⟨Z1973,Z6428,Z1973,Z1973⟩,⟨(R u57 Z2939 57),Z7047,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4688 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1365,(R Z5677 u120 120),Z1365,Z1365⟩,⟨(R Z2213 u44 44),Z6713,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7145 u99 99),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z631,(R Z4870 u76 76),Z631,Z631⟩,⟨Z1560,(R Z5827 u127 127),Z1560,Z1560⟩,⟨Z2484,(R Z6807 u88 88),Z2484,Z2484⟩,⟨Z3572,Z7308,Z3572,Z3572⟩⟩,⟨⟨Z882,(R Z5207 u127 127),Z882,Z882⟩,⟨Z1818,Z6094,Z1818,Z1818⟩,⟨Z2667,Z6905,Z2667,Z2667⟩,⟨Z3793,Z7591,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z141,(R Z4308 u124 124),Z141,Z141⟩,⟨(R u23 (R u7 Z1145 7) 23),Z5475,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6476,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u121 Z2958 121),Z7067,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z459,(R Z4742 u76 76),Z459,Z459⟩,⟨Z1391,(R (R Z5707 u124 124) u127 127),Z1391,Z1391⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6735,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨Z3337,(R Z7191 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4899 u76 76) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5856 u127 127),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u121 Z2542 121),(R (R Z6832 u88 88) u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,Z7413,Z3645,Z3645⟩⟩,⟨⟨Z917,(R Z5267 u127 127),Z917,Z917⟩,⟨Z1860,Z6162,Z1860,Z1860⟩,⟨(R (R Z2713 u120 120) u124 124),Z6927,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3859,(R Z7641 u88 88),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z4422,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u121 Z1270 121),(R Z5520 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,(R Z6522 u88 88),Z2083,Z2083⟩,⟨(R u57 Z3031 57),Z7095,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z491,(R (R Z4796 u76 76) u120 120),Z491,Z491⟩,⟨(R u84 Z1425 84),(R (R Z5751 u120 120) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2377 126),(R Z6753 u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,Z7226,Z3424,Z3424⟩⟩,⟨⟨Z703,Z4953,Z703,Z703⟩,⟨Z1723,Z5972,Z1723,Z1723⟩,⟨Z2592,Z6857,Z2592,Z2592⟩,⟨Z3690,Z7465,Z3690,Z3690⟩⟩,⟨⟨(R u84 Z1011 84),(R Z5325 u124 124),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1909,Z6260,Z1909,Z1909⟩,⟨Z2769,Z6969,Z2769,Z2769⟩,⟨(R Z3996 u76 76),(R Z7695 u88 88),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4012 u76 76),(R Z7709 u88 88),(R u1 Z16 1)⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z5360 u120 120),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z1921,Z6310,Z1921,Z1921⟩,⟨(R u126 Z2807 126),Z6980,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z287,(R Z4508 u124 124),Z287,Z287⟩,⟨(R u121 Z1279 121),Z5551,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),(R Z6532 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),Z7102,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z4807 u76 76),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5773 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z6758,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3437,(R Z7240 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),Z4993,(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨Z1735,Z5984,Z1735,Z1735⟩,⟨Z2605,(R Z6864 u99 99),Z2605,Z2605⟩,⟨Z3707,(R Z7472 u99 99),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4062,Z7757,(R u65 Z33 65)⟩,⟨Z1074,(R Z5400 u120 120),Z1074,Z1074⟩,⟨Z1956,Z6398,Z1956,Z1956⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z7021 u99 99),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z4616 u124 124),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1336,(R Z5641 u124 124),Z1336,Z1336⟩,⟨Z2171,(R Z6634 u99 99),Z2171,Z2171⟩,⟨(R u126 Z3208 126),Z7129,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z558,(R Z4852 u76 76),Z558,Z558⟩,⟨(R u126 Z1535 126),(R Z5800 u124 124),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2438,Z6784,Z2438,Z2438⟩,⟨Z3524,(R Z7273 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z840 65),(R Z5051 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,Z6024,Z1760,Z1760⟩,⟨Z2644,Z6892,Z2644,Z2644⟩,⟨Z3753,(R Z7547 u99 99),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4240,Z7810,(R u65 Z65 65)⟩,⟨(R Z1124 u88 88),Z5427,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u71 Z2012 71),Z6442,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),Z7054,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4716 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,(R Z5695 u120 120),Z1375,Z1375⟩,⟨(R u108 Z2222 108),Z6719,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7160,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4881 u76 76) u124 124),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R Z1600 u79 79) u87 87),(R Z5833 u124 124),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u108 Z2493 108),Z6813,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3591,(R Z7332 u88 88),Z3591,Z3591⟩⟩,⟨⟨Z897,Z5231,Z897,Z897⟩,⟨Z1825,Z6122,Z1825,Z1825⟩,⟨Z2674,Z6912,Z2674,Z2674⟩,⟨Z3805,(R Z7598 u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),Z4344,(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u23 Z1186 23),(R Z5496 u120 120),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2058,(R Z6494 u88 88),Z2058,Z2058⟩,⟨(R u121 Z2963 121),Z7073,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z472,(R (R Z4748 u76 76) u120 120),Z472,Z472⟩,⟨Z1397,(R Z5730 u124 124),Z1397,Z1397⟩,⟨(R (R Z2318 u46 46) u61 61),Z6740,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3357,Z7197,Z3357,Z3357⟩⟩,⟨⟨Z683,Z4927,Z683,Z683⟩,⟨Z1659,(R Z5865 u127 127),Z1659,Z1659⟩,⟨(R u121 Z2551 121),Z6839,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3656,(R (R Z7437 u88 88) u99 99),Z3656,Z3656⟩⟩,⟨⟨(R u84 Z947 84),(R Z5296 u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1871,Z6182,Z1871,Z1871⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6939 u99 99),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3868,Z7650,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4022 u76 76),Z7739,(R u65 Z20 65)⟩,⟨Z1023,(R Z5371 u124 124),Z1023,Z1023⟩,⟨Z1925,Z6354,Z1925,Z1925⟩,⟨(R Z2821 u120 120),(R Z6991 u88 88),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z292,Z4534,Z292,Z292⟩,⟨Z1302,(R (R Z5584 u120 120) u124 124),Z1302,Z1302⟩,⟨(R u121 Z2123 121),Z6548,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3089 64),Z7108,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z535,(R (R Z4812 u76 76) u127 127),Z535,Z535⟩,⟨Z1481,(R Z5778 u127 127),Z1481,Z1481⟩,⟨(R u126 Z2394 126),Z6764,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3451,Z7248,Z3451,Z3451⟩⟩,⟨⟨Z798,(R Z5001 u127 127),Z798,Z798⟩,⟨Z1743,Z5992,Z1743,Z1743⟩,⟨Z2611,Z6875,Z2611,Z2611⟩,⟨Z3713,Z7502,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4102,Z7766,(R u1 Z37 1)⟩,⟨Z1079,(R Z5406 u124 124),Z1079,Z1079⟩,⟨Z1962,Z6410,Z1962,Z1962⟩,⟨(R u64 Z2887 64),Z7038,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4660,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1340,(R (R Z5650 u120 120) u124 124),Z1340,Z1340⟩,⟨Z2180,Z6654,Z2180,Z2180⟩,⟨(R u64 Z3220 64),Z7135,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z570 u44 44),(R (R Z4858 u76 76) u127 127),(R Z570 u44 44),(R Z570 u44 44)⟩,⟨(R u126 Z1542 126),(R Z5810 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6788,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3551,Z7285,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5055 u120 120) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1764,Z6032,Z1764,Z1764⟩,⟨(R Z2660 u99 99),Z6896,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3776,Z7568,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4260,(R Z7826 u99 99),(R u65 Z69 65)⟩,⟨(R Z1128 u88 88),(R Z5440 u120 120),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u71 Z2023 71),(R Z6452 u88 88),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2951 121),Z7058,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4728 u120 120) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,(R Z5699 u120 120),Z1384,Z1384⟩,⟨(R u108 Z2269 108),Z6725,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3320,Z7170,Z3320,Z3320⟩⟩,⟨⟨Z652,(R Z4889 u76 76),Z652,Z652⟩,⟨Z1606,(R Z5840 u120 120),Z1606,Z1606⟩,⟨Z2507,Z6819,Z2507,Z2507⟩,⟨Z3613,Z7342,Z3613,Z3613⟩⟩,⟨⟨(R u84 Z903 84),Z5248,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1834,Z6130,Z1834,Z1834⟩,⟨Z2683,Z6918,Z2683,Z2683⟩,⟨Z3830,(R Z7613 u99 99),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4364 u124 124),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1235,(R Z5504 u124 124),Z1235,Z1235⟩,⟨Z2074,(R Z6502 u88 88),Z2074,Z2074⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7079,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z484,(R Z4772 u76 76),Z484,Z484⟩,⟨Z1406,(R Z5744 u120 120),Z1406,Z1406⟩,⟨Z2334,Z6745,Z2334,Z2334⟩,⟨Z3375,(R Z7204 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z692,(R Z4935 u124 124),Z692,Z692⟩,⟨(R u65 Z1692 65),(R (R Z5869 u120 120) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z6843,Z2576,Z2576⟩,⟨Z3665,Z7448,Z3665,Z3665⟩⟩,⟨⟨(R u84 Z998 84),(R Z5308 u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1898,Z6194,Z1898,Z1898⟩,⟨Z2755,Z6953,Z2755,Z2755⟩,⟨(R Z3974 u76 76),Z7662,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4036 u76 76),Z7745,(R u65 Z25 65)⟩,⟨(R u23 Z1038 23),(R Z5380 u124 124),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6362,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2830,Z6996,Z2830,Z2830⟩⟩,⟨⟨Z296,Z4570,Z296,Z296⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5596 u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2136,Z6566,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7118 u88 88),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4825 u76 76) u127 127),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1490,(R (R Z5786 u120 120) u124 124),Z1490,Z1490⟩,⟨Z2407,(R Z6768 u88 88),Z2407,Z2407⟩,⟨Z3458,Z7255,Z3458,Z3458⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z5018 u120 120),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1752,(R Z6002 u99 99),Z1752,Z1752⟩,⟨Z2620,Z6884,Z2620,Z2620⟩,⟨Z3719,(R Z7513 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4196,Z7789,(R u1 Z41 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5411 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1969,Z6418,Z1969,Z1969⟩,⟨Z2897,Z7043,Z2897,Z2897⟩⟩,⟨⟨Z387,(R Z4668 u124 124),Z387,Z387⟩,⟨Z1358,(R Z5661 u124 124),Z1358,Z1358⟩,⟨Z2209,Z6686,Z2209,Z2209⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7140,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z4867 u76 76) u127 127),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1553,(R (R Z5816 u124 124) u127 127),Z1553,Z1553⟩,⟨(R u64 Z2464 64),Z6794,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3568,Z7298,Z3568,Z3568⟩⟩,⟨⟨Z864,Z5204,Z864,Z864⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z6058 u88 88),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R Z2664 u99 99),Z6901,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3783,Z7588,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4294,Z7852,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R Z5462 u124 124),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z2042,(R Z6468 u99 99),Z2042,Z2042⟩,⟨(R u121 Z2955 121),Z7063,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z452,(R Z4735 u76 76),Z452,Z452⟩,⟨Z1388,(R Z5704 u127 127),Z1388,Z1388⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6732,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3331,(R Z7177 u88 88),Z3331,Z3331⟩⟩,⟨⟨Z663,(R (R Z4895 u76 76) u120 120),Z663,Z663⟩,⟨Z1635,(R (R Z5852 u124 124) u127 127),Z1635,Z1635⟩,⟨(R u121 Z2535 121),Z6827,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3641,(R Z7355 u99 99),Z3641,Z3641⟩⟩,⟨⟨Z909,Z5258,Z909,Z909⟩,⟨Z1857,(R Z6142 u99 99),Z1857,Z1857⟩,⟨(R u84 Z2696 84),Z6922,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3841,(R Z7634 u88 88),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4396,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5508 u124 124) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2080 u120 120),(R Z6512 u88 88),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3022 57),(R Z7084 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4783 u76 76) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1415 u20 20),(R Z5748 u124 124),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2345,Z6749,Z2345,Z2345⟩,⟨Z3413,Z7219,Z3413,Z3413⟩⟩,⟨⟨Z700,(R Z4949 u120 120),Z700,Z700⟩,⟨(R u65 Z1704 65),Z5960,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6850,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3675,(R Z7461 u99 99),Z3675,Z3675⟩⟩,⟨⟨(R u84 Z1005 84),(R (R Z5312 u124 124) u127 127),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1903,Z6248,Z1903,Z1903⟩,⟨Z2764,Z6961,Z2764,Z2764⟩,⟨(R Z3986 u76 76),(R Z7689 u88 88),(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4046 u76 76) u127 127),(R Z7752 u99 99),(R u65 Z29 65)⟩,⟨Z1067,(R Z5389 u127 127),Z1067,Z1067⟩,⟨Z1951,(R Z6374 u99 99),Z1951,Z1951⟩,⟨Z2863,Z7007,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z319 71),Z4590,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1325,(R Z5630 u124 124),Z1325,Z1325⟩,⟨(R (R Z2161 u46 46) u58 58),Z6600,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),(R Z7123 u88 88),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z551,(R Z4842 u76 76),Z551,Z551⟩,⟨Z1498,Z5792,Z1498,Z1498⟩,⟨(R (R Z2426 u15 15) u39 39),Z6773,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3472,Z7267,Z3472,Z3472⟩⟩,⟨⟨Z811,(R Z5027 u124 124),Z811,Z811⟩,⟨Z1756,Z6010,Z1756,Z1756⟩,⟨Z2633,Z6888,Z2633,Z2633⟩,⟨Z3737,Z7529,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4220,(R Z7801 u99 99),(R u1 Z45 1)⟩,⟨Z1112,(R (R Z5415 u120 120) u124 124),Z1112,Z1112⟩,⟨Z1974,Z6430,Z1974,Z1974⟩,⟨(R u57 Z2940 57),Z7048,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4698 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1368,(R Z5684 u120 120),Z1368,Z1368⟩,⟨(R Z2214 u44 44),Z6715,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7149,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z632,(R (R Z4873 u76 76) u120 120),Z632,Z632⟩,⟨(R u23 Z1564 23),Z5828,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u108 Z2485 108),Z6808,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3574,(R Z7309 u88 88),Z3574,Z3574⟩⟩,⟨⟨(R Z887 u20 20),Z5218,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1819,Z6110,Z1819,Z1819⟩,⟨Z2668,(R Z6906 u88 88),Z2668,Z2668⟩,⟨Z3795,Z7592,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z4316,(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R Z5479 u124 124),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6484,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u121 Z2959 121),Z7069,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z461,(R Z4743 u76 76),Z461,Z461⟩,⟨Z1392,(R Z5715 u124 124),Z1392,Z1392⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z6736,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨Z3351,Z7192,Z3351,Z3351⟩⟩,⟨⟨Z679,(R (R (R Z4901 u76 76) u120 120) u124 124),Z679,Z679⟩,⟨(R Z1655 u128 128),(R (R Z5860 u120 120) u124 124),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2544 121),(R Z6833 u88 88),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3647,Z7415,Z3647,Z3647⟩⟩,⟨⟨(R u23 Z928 23),(R Z5275 u124 124),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R u108 Z1861 108),Z6164,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2719,Z6931,Z2719,Z2719⟩,⟨Z3861,(R Z7645 u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z4492,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u121 Z1271 121),(R Z5529 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),(R Z6524 u88 88),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R Z7096 u88 88),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4797 u76 76) u124 124),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u84 Z1431 84),(R (R Z5752 u124 124) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2380 126),Z6754,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3425,(R Z7227 u88 88),Z3425,Z3425⟩⟩,⟨⟨Z704,(R Z4963 u120 120),Z704,Z704⟩,⟨Z1724,Z5974,Z1724,Z1724⟩,⟨Z2596,Z6858,Z2596,Z2596⟩,⟨Z3691,Z7466,Z3691,Z3691⟩⟩,⟨⟨(R u84 Z1012 84),(R Z5337 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1911,Z6294,Z1911,Z1911⟩,⟨Z2770,Z6970,Z2770,Z2770⟩,⟨(R Z3998 u76 76),(R Z7696 u88 88),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32116 ok32116)
