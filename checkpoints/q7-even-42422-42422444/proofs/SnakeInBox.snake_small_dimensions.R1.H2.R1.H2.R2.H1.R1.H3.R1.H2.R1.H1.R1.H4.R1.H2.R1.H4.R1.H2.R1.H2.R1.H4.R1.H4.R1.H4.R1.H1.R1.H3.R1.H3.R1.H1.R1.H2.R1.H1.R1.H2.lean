import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s31992 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12214951990) (lf 7231952429390097743908) (lf 286725)) (node (lf 8633859947400709554314) (lf 1080962874132135988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634004080183119200394) (lf 1103509461182251016) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906480301) (lf 7453151215494289850380) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980976582794) (lf 9150404801462079504412) (lf 7453367412465659838520) (lf 7527046286980976582794)) (node (lf 31339638464533) (lf 9150611981338590085174) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364884) (lf 1130496975293464602) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986667575) (lf 6493929535256949604372) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458901) (lf 123157516910646) (lf 12416458901) (lf 12416458901)) (node (lf 105015911276715) (lf 1117019159478976576) (lf 105015911276715) (lf 105015911276715)) (node (lf 8523620447) (lf 1130514568956166192) (lf 8523620447) (lf 8523620447)) (node (lf 3227925) (lf 6789149499130388987926) (lf 3227925) (lf 3227925))) (node (node (lf 15100813457) (lf 15301853284) (lf 15100813457) (lf 15100813457)) (node (lf 117111747289283) (lf 8855491114249139077204) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400242012188368994) (lf 6272568599774962565128) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3490125) (lf 6494019610548032061466) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1089541) (lf 102263910039610) (lf 828753596270444582) (lf 1089541)) (node (lf 103915728511117) (lf 8855446060660679245876) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 1130514566540247052) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407411994831) (lf 6272586616372495335436) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1204243) (lf 9150485866255372320796) (lf 8781532989073698357310) (lf 1204243)) (node (lf 9002857885867424645268) (lf 102263037624378) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603593) (lf 1103483074513403936) (lf 48934106603593) (lf 48934106603593)) (node (lf 1121531563521933496) (lf 693635712381304852) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120409073885339) (lf 14227767360) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 954873080621727816) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 1103492972131467326) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260709) (lf 792716003695263766) (lf 3260709) (lf 3260709))) (node (node (lf 15235113123) (lf 837764097147093036) (lf 15235113123) (lf 15235113123)) (node (lf 8412670170696942895236) (lf 1117012562812010586) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243941) (lf 693629115311538184) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359067) (lf 8191210137324945391642) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221601413) (lf 1117019160754192486) (lf 8781478934883053535274) (lf 13221601413)) (node (lf 12819226791) (lf 7896044233139708969014) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192777) (lf 1103489670777962516) (lf 62128917192777) (lf 62128917192777)) (node (lf 132506990739632) (lf 7010501415318493364236) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 46732801187861) (lf 98967589650476) (lf 1044942872669519940) (lf 46732801187861)) (node (lf 105015642841255) (lf 954873077803057216) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224275530) (lf 1103489671851704356) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 8523735103) (lf 7231979442191768993812) (lf 8523735103) (lf 8523735103))) (node (node (lf 88521223397525) (lf 131954818023496) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356228129) (lf 8855473093253559795784) (lf 35738356228129) (lf 35738356228129)) (node (lf 6913024067) (lf 1130525565817438282) (lf 6913024067) (lf 6913024067)) (node (lf 3326257) (lf 882787995705966614) (lf 3326257) (lf 3326257))) (node (node (lf 1026915284114751620) (lf 918828890439909420) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 126458200178882) (lf 9150666049822886068324) (lf 126458200178882) (lf 126458200178882)) (node (lf 132506789404873) (lf 792708307113869320) (lf 132506789404873) (lf 132506789404873)) (node (lf 3228009) (lf 8560027928508030550048) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1155085) (lf 774704902110019612) (lf 8781505959779352690736) (lf 1155085)) (node (lf 131953275011216) (lf 1116992771199598646) (lf 131953275011216) (lf 131953275011216)) (node (lf 14698602707) (lf 1130504671606538262) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 828739303156154380) (lf 2056371) (lf 2056371))) (node (node (lf 7822230220957683957892) (lf 112162266251316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1405189058262908980) (lf 1008923970718318656) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 9224371956382669815962) (lf 134701315194918) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 7453178242589612261398) (lf 3318163) (lf 3318163))) (node (node (lf 270363) (lf 125358687682646) (lf 270363) (lf 270363)) (node (lf 1728707) (lf 9150621000632472748108) (lf 1728707) (lf 1728707)) (node (lf 1603336999258325028) (lf 6493884492663606050824) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522875) (lf 7231844337501482516506) (lf 3522875) (lf 3522875))) (node (node (lf 1035927981531652258) (lf 7527091336166825705524) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128106595131529) (lf 1130491476527284232) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407411962027) (lf 74772696924168) (lf 131407411962027) (lf 131407411962027)) (node (lf 3473779) (lf 8781695102167609573408) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1161964990027153412) (lf 1138814) (lf 855774095059959844) (lf 1161964990027153412)) (node (lf 1417261) (lf 8265042163909842763828) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1103464381473275916) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 8559955859918876213260) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695889) (lf 837755301054070812) (lf 8560172056890246201400) (lf 1695889)) (node (lf 1387139475112755220) (lf 9150666024534118629430) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1761367) (lf 1130507970409906202) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 675621313334919188) (lf 16577781975) (lf 16577781975))) (node (node (lf 87970997764232) (lf 131953610063926) (lf 87970997764232) (lf 87970997764232)) (node (lf 9224227824150620029098) (lf 1117024657037197376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025195735) (lf 1130525564072607792) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211543) (lf 8781397859094644441110) (lf 3211543) (lf 3211543))) (node (node (lf 2885984291) (lf 15436071014) (lf 2885984291) (lf 2885984291)) (node (lf 125907840344261) (lf 1080980467258097748) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726957799) (lf 675614716265152520) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244369) (lf 765696604954247194) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630585349) (lf 119856096297024) (lf 8781478932684030279718) (lf 4630585349)) (node (lf 8707709976289488486564) (lf 1026919679543509044) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472097464460) (lf 1103509461450686476) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1076488969238724782) (lf 7231817308207136849932) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10134659219) (lf 8265096193911231774748) (lf 1044939574134571070) (lf 10134659219)) (node (lf 31339772698647) (lf 8265096210403906191418) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882121) (lf 1103492970118201376) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056379) (lf 6789122476433113088020) (lf 2056379) (lf 2056379))) (node (node (lf 981886983818403978) (lf 15301640256) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 69823350956087) (lf 963880279876485192) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288929) (lf 134702925807678) (lf 6510288929) (lf 6510288929)) (node (lf 3227943) (lf 7010591492808599076886) (lf 3227943) (lf 3227943))) (node (node (lf 55528894275589) (lf 1080958476085624876) (lf 55528894275589) (lf 55528894275589)) (node (lf 15503794371) (lf 8634112177562782056544) (lf 15503794371) (lf 15503794371)) (node (lf 62129454243913) (lf 720650713075810312) (lf 62129454243913) (lf 62129454243913)) (node (lf 3539291) (lf 909811793030365210) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122313) (lf 136348771008632) (lf 882798991359115306) (lf 1122313)) (node (lf 1450033) (lf 8633913996089433210934) (lf 1450033) (lf 1450033)) (node (lf 1513271053890756680) (lf 1103509461987557396) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1666396739890462770) (lf 6789149493632830849036) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10537312403) (lf 112161729380396) (lf 1044946171204403274) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 1080973869248479296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350219) (lf 1103503965503078436) (lf 122610379350219) (lf 122610379350219)) (node (lf 1040481) (lf 882786896194338836) (lf 1040481) (lf 1040481))) (node (node (lf 121506572230805) (lf 123158993305676) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362543153) (lf 9150666034429723279432) (lf 4362543153) (lf 4362543153)) (node (lf 15369789603) (lf 134706147213392) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 909809594007109654) (lf 3473717) (lf 3473717))) (node (node (lf 1368103) (lf 8412724198492798189612) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 1080990362862747750) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 7231979435594699227144) (lf 136904835899593) (lf 136904835899593)) (node (lf 3441003) (lf 7010591498306157215776) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1207006484530044932) (lf 8412490002516081475612) (lf 8560199074089963962416) (lf 1207006484530044932)) (node (lf 3959873587) (lf 9150485880549023481910) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 1103492969447112726) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056518695862450) (lf 855760900920426508) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12282159251) (lf 125356405981236) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 1117012562409111616) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 1130504672948715562) (lf 14832853149) (lf 14832853149)) (node (lf 3227913) (lf 8559982887014198624278) (lf 3227913) (lf 3227913))) (node (node (lf 221207) (lf 123159932829786) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 1117004866230616140) (lf 1613893) (lf 1613893)) (node (lf 125909316706469) (lf 5534689829625983565832) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178821) (lf 738675006653104154) (lf 3178821) (lf 3178821))) (node (node (lf 1342130966025822242) (lf 819754096684089396) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1486237360156401730) (lf 1130500272620437512) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 9224444023324234301610) (lf 1044909887320686600) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3449251) (lf 765702101975515172) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 1116987274916986924) (lf 90165859713060) (lf 1597573)) (node (lf 26941055082509) (lf 7896161325630509187124) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1103472078054785036) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648386740367253610) (lf 6493929530858903093260) (lf 1648386740367253610) (lf 1648386740367253610))) (node (node (lf 113261375783050) (lf 1080949679992602652) (lf 101160975990840) (lf 113261375783050)) (node (lf 99517816152213) (lf 954865381221597242) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967038163) (lf 134700509823002) (lf 14967038163) (lf 14967038163)) (node (lf 2039929) (lf 6051225691885624573972) (lf 2039929) (lf 2039929))) (node (node (lf 101165808386184) (lf 119859250413626) (lf 101165808386184) (lf 101165808386184)) (node (lf 9224227823600260169882) (lf 8265060189303468556360) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008928926708973774) (lf 1103489673193881656) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162395) (lf 765694405930991638) (lf 3162395) (lf 3162395))) (node (node (lf 11208532131) (lf 136355548954736) (lf 11208532131) (lf 11208532131)) (node (lf 125907571875973) (lf 9150593984532266614870) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257831) (lf 6051225685288554807304) (lf 15638257831) (lf 15638257831)) (node (lf 3391829) (lf 792718202181648410) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630683653) (lf 1117002668079775816) (lf 882796792335859750) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 1053941277307781172) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972619) (lf 1103469879568367636) (lf 14966972619) (lf 14966972619)) (node (lf 62129856716849) (lf 8781343810401557757964) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403111059) (lf 9150593952646429409308) (lf 8781695118660283990078) (lf 10403111059)) (node (lf 93696104730989123407855638) (lf 981886981804605498) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769417) (lf 1103503965234642976) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007277) (lf 720657310145576980) (lf 2007277) (lf 2007277))) (node (node (lf 18143888236565) (lf 16643981376) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341879) (lf 981894678385999944) (lf 8523341879) (lf 8523341879)) (node (lf 123709958095008) (lf 1130534361105285182) (lf 123709958095008) (lf 123709958095008)) (node (lf 3195179) (lf 8781478923887937257494) (lf 3195179) (lf 3195179))) (node (node (lf 125905692565667) (lf 7896107278036934131756) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430101699) (lf 1053965466563592288) (lf 14430101699) (lf 14430101699)) (node (lf 66527500738633) (lf 7231871349203642138632) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391845) (lf 999883785980543002) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9731907717) (lf 10469507100) (lf 7231952435987167510576) (lf 9731907717)) (node (lf 167133284139057) (lf 954863182198341686) (lf 167133284139057) (lf 167133284139057)) (node (lf 6107603027) (lf 1103469879702585366) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 8560054939110678544396) (lf 2007251) (lf 2007251))) (node (node (lf 117110136283283) (lf 126455380754476) (lf 8781695136252470034526) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 1053954470104891456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066955) (lf 1130496976098770982) (lf 122610245066955) (lf 122610245066955)) (node (lf 991297) (lf 999880487445594132) (lf 991297) (lf 991297))) (node (node (lf 121506840682637) (lf 117661971955796) (lf 121506840682637) (lf 121506840682637)) (node (lf 5570601027) (lf 954875279644983372) (lf 5570601027) (lf 5570601027)) (node (lf 15772442819) (lf 1103509466953613406) (lf 15772442819) (lf 15772442819)) (node (lf 3408183) (lf 1071939182068891670) (lf 3408183) (lf 3408183))) (node (node (lf 161635054829607) (lf 1008900882987483180) (lf 161635054829607) (lf 161635054829607)) (node (lf 57730333810761) (lf 1117021358905032810) (lf 57730333810761) (lf 57730333810761)) (node (lf 1117024664621449416) (lf 882780299124572168) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3162479) (lf 855771895499833376) (lf 3162479) (lf 3162479)))) (node (node (node (lf 112711552868493) (lf 774704906270769180) (lf 1071953475720118320) (lf 112711552868493)) (node (lf 12148170899) (lf 9150539923744552026166) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 134700241453078) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007221) (lf 999876089399148556) (lf 2007221) (lf 2007221))) (node (node (lf 117659959222418) (lf 12080627764) (lf 117659959222418) (lf 117659959222418)) (node (lf 34638576050203) (lf 1053965465221333056) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832804045) (lf 134701583564842) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 7231844335302459260950) (lf 3178765) (lf 3178765))) (node (node (lf 778263) (lf 14630764634) (lf 778263) (lf 778263)) (node (lf 55531042054213) (lf 9150566961834990714964) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229124) (lf 7010429355525432049672) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342661) (lf 6272640667264605274138) (lf 3342661) (lf 3342661))) (node (node (lf 129204361732267) (lf 837768495193604148) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206509478091) (lf 1103489669972656136) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726117) (lf 5903624713299868942348) (lf 15906726117) (lf 15906726117)) (node (lf 3383707) (lf 7231916400593078714404) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335443) (lf 98965375664180) (lf 792724799788285990) (lf 1335443)) (node (lf 95119232770189) (lf 9150548929844295155764) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1103483073171226636) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090831) (lf 8559964867118130970636) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10805715081) (lf 8265042150715703230492) (lf 8560289150480558047288) (lf 10805715081)) (node (lf 9002857885867424759972) (lf 1026922976333267002) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068439) (lf 1103472079396962336) (lf 135804653068439) (lf 135804653068439)) (node (lf 66527500640313) (lf 6789095454835348815892) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6107389979) (lf 136351925076026) (lf 6107389979) (lf 6107389979)) (node (lf 12685058221) (lf 8265096218100487585864) (lf 12685058221) (lf 12685058221)) (node (lf 122610177982670) (lf 134702523154488) (lf 122610177982670) (lf 122610177982670)) (node (lf 3490077) (lf 7010555464011580047382) (lf 3490077) (lf 3490077))) (node (node (lf 11476983971) (lf 6863008545114027376684) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 9150593986731289870426) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 7010456377123196321800) (lf 16040911015) (lf 16040911015)) (node (lf 3539285) (lf 8560117997202043240474) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074084997) (lf 1117012563684425818) (lf 7010555475006696325162) (lf 11074084997)) (node (lf 16040468655) (lf 837769590544482358) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 1130496974890811412) (lf 16040845519) (lf 16040845519)) (node (lf 132507124990184) (lf 7231844329804901122060) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14161240211) (lf 1053928083168247836) (lf 999906875724660804) (lf 14161240211)) (node (lf 105015777091735) (lf 1026922978078392378) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900407449987498056) (lf 1130496975964553252) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1941693) (lf 747678907372978196) (lf 1941693) (lf 1941693))) (node (node (lf 10477894764999764770828) (lf 117661166649416) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819316910) (lf 1008916276150272072) (lf 12819316910) (lf 12819316910)) (node (lf 1859683) (lf 1103509465208782916) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 8191210135125922136086) (lf 3178801) (lf 3178801))) (node (node (lf 125905692565637) (lf 8412634126500250615852) (lf 125905692565637) (lf 125905692565637)) (node (lf 117661570236610) (lf 8855473108646722584676) (lf 117661570236610) (lf 117661570236610)) (node (lf 132506789404901) (lf 7231889363602151653384) (lf 132506789404901) (lf 132506789404901)) (node (lf 3539301) (lf 7453223284083444187168) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1155211) (lf 126454307012636) (lf 8560118009296671146032) (lf 1155211)) (node (lf 131953275027628) (lf 1026920777310011446) (lf 131953275027628) (lf 131953275027628)) (node (lf 14430150867) (lf 1130494776001740822) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 7010591487311040937996) (lf 2023635) (lf 2023635))) (node (node (lf 12147925125) (lf 11543756844) (lf 12147925125) (lf 12147925125)) (node (lf 66524279136309) (lf 1008922871206674496) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675210) (lf 1103489671985922086) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162371) (lf 6272586621870053474326) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939732) (lf 131955623329876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624713411) (lf 8855446073854818779212) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 5682227753418909384712) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359035) (lf 8781695096670051434518) (lf 3359035) (lf 3359035))) (node (node (lf 100067236438178) (lf 1080958477025542188) (lf 100067236438178) (lf 100067236438178)) (node (lf 12101532535098123517960) (lf 1103464381204840456) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1630363545429098538) (lf 8781532959386884407304) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3482023) (lf 882793493800976416) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112711552966797) (lf 9150395794262824747036) (lf 855785090176237624) (lf 112711552966797)) (node (lf 12550824099) (lf 981884782781349942) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522401300) (lf 1130534358420930582) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523800663) (lf 5903633724897170210836) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805764233) (lf 112162400469046) (lf 10805764233) (lf 10805764233)) (node (lf 105016045559979) (lf 1080989262411497536) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826911) (lf 1130534359763107882) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 6125057705276382412822) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293661) (lf 15033417824) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926681115941660810297348) (lf 1008922873220038740) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 8781316786604770230280) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244363) (lf 7453232287984164061210) (lf 3244363) (lf 3244363))) (node (node (lf 102816082649251) (lf 963869282075672628) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410416439491) (lf 137997836746760) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175177933) (lf 6493920523659648335884) (lf 16175177933) (lf 16175177933)) (node (lf 1116978478823964700) (lf 8191147092427720228900) (lf 1116978478823964700) (lf 1116978478823964700)))))) (node (node (node (node (node (lf 286739) (lf 1138752) (lf 828752496758816804) (lf 286739)) (node (lf 8633913991695816810634) (lf 1116991671687970868) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058124478226456714) (lf 1130534357481406472) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8855504637150434525356) (lf 666609716033650700) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7527046286980775231620) (lf 819740902544556060) (lf 882806687403638840) (lf 7527046286980775231620)) (node (lf 1387139475112869924) (lf 1026920779055136822) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1098995421161226388) (lf 1130500273828397082) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130791) (lf 7010438369321756573716) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416360585) (lf 125356540198966) (lf 12416360585) (lf 12416360585)) (node (lf 105015911276699) (lf 1080992560946430016) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451415) (lf 134701986218032) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277077) (lf 747680006884605974) (lf 3277077) (lf 3277077))) (node (node (lf 123156108116112) (lf 128658296356966) (lf 123156108116112) (lf 123156108116112)) (node (lf 125907840311491) (lf 9150639019429028773972) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400238713586335782) (lf 6493929528659879837704) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3539277) (lf 7231889373497756303386) (lf 3539277) (lf 3539277)))) (node (node (node (lf 872488965) (lf 1116994971498381370) (lf 828753596807315494) (lf 872488965)) (node (lf 103915460010125) (lf 9150593965840568942644) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472097464516) (lf 134699570298892) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131407411994799) (lf 6493947545257412608012) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1543675923) (lf 8265060165114212745244) (lf 909831584239665214) (lf 1543675923)) (node (lf 1499191) (lf 7822320309438543102010) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 1103486373048336416) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905574121656) (lf 8559982885914686996500) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 120409073868947) (lf 14362001472) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244535) (lf 8043744296414825070664) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338081) (lf 1130514569895690302) (lf 6510338081) (lf 6510338081)) (node (lf 3309861) (lf 8191147084731138834454) (lf 3309861) (lf 3309861))) (node (node (lf 8338730055520019054755) (lf 918828887084367916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172895966150788) (lf 8634103170363527299168) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755045) (lf 8781343808202534502408) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440987) (lf 882790194729222170) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074183301) (lf 1117021359777448042) (lf 7231979454286396899370) (lf 11074183301)) (node (lf 16040452263) (lf 8043618185729653817398) (lf 16040452263) (lf 16040452263)) (node (lf 1513262256791060552) (lf 1103492969312894996) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 811091) (lf 738667310071709708) (lf 811091) (lf 811091))) (node (node (lf 10182836931262867980292) (lf 100067101294636) (lf 1071964470836396100) (lf 10182836931262867980292)) (node (lf 105015642841239) (lf 963880277192015936) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224275482) (lf 1103492970386636836) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 69826438225983) (lf 855765298430066708) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88521223397517) (lf 136352864600136) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 9150620998433449492552) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 16442392656) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 882787996242837526) (lf 3375413) (lf 3375413))) (node (node (lf 1026919682161262724) (lf 7896161321232462676012) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1646665) (lf 1117018060370149476) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 7231952413996934955016) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309929) (lf 6789149504627947126816) (lf 3309929) (lf 3309929)))) (node (node (node (lf 42334217805837) (lf 7379472334386467536924) (lf 882802289357127728) (lf 42334217805837)) (node (lf 1466419) (lf 100064014368822) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 1103486372377247766) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 8560117989505461846028) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 116560312827956) (lf 1237015) (lf 1237015)) (node (lf 1405189058732695606) (lf 1117010363385823296) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 15101305051) (lf 1130534359494672422) (lf 15101305051) (lf 15101305051)) (node (lf 3547567) (lf 693636811356061718) (lf 3547567) (lf 3547567))) (node (node (lf 270359) (lf 131955757547606) (lf 270359) (lf 270359)) (node (lf 1859779) (lf 9150639015030982262860) (lf 1859779) (lf 1859779)) (node (lf 1603338648727093284) (lf 7453115184498247565320) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3350935) (lf 720660608143589402) (lf 3350935) (lf 3350935))) (node (node (lf 1400875) (lf 8043600170231632674868) (lf 1400875) (lf 1400875)) (node (lf 127556839309448) (lf 1103472077786349576) (lf 127556839309448) (lf 127556839309448)) (node (lf 131407411765419) (lf 999873890375827464) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506547) (lf 6789149506826970382372) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1138821) (lf 810742500255236140) (lf 7453367401470543560740) (lf 1138821)) (node (lf 26941055131685) (lf 8412616116499787612212) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 1130485979237498892) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574823) (lf 8781316788803793485836) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433739) (lf 900805692213428252) (lf 8781532985775163473976) (lf 1433739)) (node (lf 103916265447603) (lf 1116992771602710582) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106587159) (lf 1103489671180615706) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781943) (lf 675621313871790100) (lf 16577781943) (lf 16577781943))) (node (node (lf 101165808402580) (lf 136351656640566) (lf 101165808402580) (lf 101165808402580)) (node (lf 9224227824150620029082) (lf 131949851967552) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025195727) (lf 1130534360165761072) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277079) (lf 6494019608349008805910) (lf 3277079) (lf 3277079))) (node (node (lf 3422855203) (lf 131957099724906) (lf 3422855203) (lf 3422855203)) (node (lf 112713432342661) (lf 1117009264277127252) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 675614716802023432) (lf 16040927463) (lf 16040927463)) (node (lf 3293521) (lf 7010555466210603302938) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1409392645) (lf 123154631229504) (lf 855775194571587622) (lf 1409392645)) (node (lf 8707655931444491223180) (lf 8634112153373526245428) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 1130534357749841932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 7453178237092054122508) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 9150539909450900865052) (lf 999903577189843006) (lf 10403094675)) (node (lf 30239992635415) (lf 9150539925943575281722) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 1130514567882424352) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056429) (lf 7010483405318030360596) (lf 2056429) (lf 2056429))) (node (node (lf 8043618171440365453450) (lf 15435874368) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8523358271) (lf 8265123239698251857992) (lf 8523358271) (lf 8523358271)) (node (lf 6510223393) (lf 138001460691006) (lf 6510223393) (lf 6510223393)) (node (lf 3260711) (lf 828744800177422358) (lf 3260711) (lf 3260711))) (node (node (lf 10773132750418740527108) (lf 1116987273641459756) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14430101705) (lf 8855473106447699329120) (lf 14430101705) (lf 14430101705)) (node (lf 66527500755017) (lf 6272631650169745866760) (lf 66527500755017) (lf 66527500755017)) (node (lf 3318163) (lf 8781559990880253329434) (lf 3318163) (lf 3318163)))) (node (node (node (lf 17716813828) (lf 94568469331996) (lf 1044928579018358826) (lf 17716813828)) (node (lf 62126769446957) (lf 9150422830154240180278) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716473473078755400) (lf 1130531059751780372) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 2023669) (lf 6789167508031340363788) (lf 2023669) (lf 2023669))) (node (node (lf 12147925139) (lf 116559775957036) (lf 127550328864848) (lf 12147925139)) (node (lf 9076653869361651925158) (lf 1117002666804314176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350171) (lf 1103509463061299236) (lf 122610379350171) (lf 122610379350171)) (node (lf 1040449) (lf 882786896731209748) (lf 1040449) (lf 1040449))) (node (node (lf 103914386186381) (lf 125358016593996) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362477601) (lf 1080973870188331080) (lf 4362477601) (lf 4362477601)) (node (lf 15772475619) (lf 134705073340504) (lf 15772475619) (lf 15772475619)) (node (lf 3506485) (lf 8781559988681230073878) (lf 3506485) (lf 3506485))) (node (node (lf 56628540137507) (lf 8486511174787770613804) (lf 56628540137507) (lf 56628540137507)) (node (lf 57730333745221) (lf 1117019159881777254) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803273) (lf 855758701897170952) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457387) (lf 828750298272432160) (lf 3457387) (lf 3457387)))) (node (node (node (lf 112709673787525) (lf 8486276978811053899804) (lf 96762929479728) (lf 112709673787525)) (node (lf 12282405043) (lf 9150503894947532996662) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 1130514567211335702) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 882782498684698636) (lf 2040053) (lf 2040053))) (node (node (lf 14429642899) (lf 126455917625396) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 119855223881792) (lf 16711622837) (lf 16711622837)) (node (lf 15101305045) (lf 1130507971483648042) (lf 15101305045) (lf 15101305045)) (node (lf 3260681) (lf 8781343815899115896854) (lf 3260681) (lf 3260681))) (node (node (lf 516123) (lf 128657491050586) (lf 516123) (lf 516123)) (node (lf 55530236715075) (lf 8265105231896812109908) (lf 55530236715075) (lf 55530236715075)) (node (lf 130307766132933) (lf 5682263782215928414216) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195205) (lf 738675007189975066) (lf 3195205) (lf 3195205))) (node (node (lf 1342130966965354539) (lf 837768491032854580) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1486246156249423938) (lf 1103483072902791176) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 9224435015574619766954) (lf 1071931485487562760) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3187075) (lf 765702102512386084) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204363) (lf 819754097556504628) (lf 999889283538616356) (lf 1204363)) (node (lf 97318390292645) (lf 8265096207105371308084) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495239061920104516) (lf 1130493675819008012) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1648386740367253606) (lf 7231799293808627335180) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 9731940489) (lf 1116978477548437532) (lf 1044936275599687736) (lf 9731940489)) (node (lf 103916265447589) (lf 963872580610555962) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134423) (lf 134700509888538) (lf 14430134423) (lf 14430134423)) (node (lf 8121032793) (lf 6125012668180596998164) (lf 8121032793) (lf 8121032793))) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 8412634141893413404744) (lf 12685107381) (lf 12685107381)) (node (lf 123160269373654) (lf 1103492971728814136) (lf 123160269373654) (lf 123160269373654)) (node (lf 3277083) (lf 8560054944608236683286) (lf 3277083) (lf 3277083))) (node (node (lf 11476967587) (lf 16107159664) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 1008923972731666518) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911075) (lf 6125012661583527231496) (lf 16040911075) (lf 16040911075)) (node (lf 3424597) (lf 792718202718519322) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630814725) (lf 1117004867103031372) (lf 91265371340838) (lf 4630814725)) (node (lf 11879702699) (lf 9150666023434607001652) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 1103472078591655956) (lf 16040714443) (lf 16040714443)) (node (lf 62129454063665) (lf 6051252709085342334988) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 1008892086894460956) (lf 909834882237677636) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 9150593969139103825978) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12691792317210438565960) (lf 1103509462792863776) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2007261) (lf 6493992585651732906004) (lf 2007261) (lf 2007261))) (node (node (lf 18143888236557) (lf 1032256) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309487) (lf 8634085142770878251080) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709958095008) (lf 1103492972534120516) (lf 123709958095008) (lf 123709958095008)) (node (lf 3244331) (lf 7231979443291280621590) (lf 3244331) (lf 3244331))) (node (node (lf 125906229436579) (lf 7822338316140471222316) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503843523) (lf 9150666047623862812768) (lf 15503843523) (lf 15503843523)) (node (lf 66528037642313) (lf 747672310303211528) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424613) (lf 1044919782925336602) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13490004101) (lf 109961632350236) (lf 828759093828583472) (lf 13490004101)) (node (lf 132503030849709) (lf 963870381587300406) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933443) (lf 1130491477466808342) (lf 5704933443) (lf 5704933443)) (node (lf 2007219) (lf 7010555458514021908492) (lf 2007219) (lf 2007219))) (node (node (lf 10537312389) (lf 128654404042796) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 1117004865827602496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 1103483074916057126) (lf 122610245066907) (lf 122610245066907)) (node (lf 925793) (lf 1044916484390387732) (lf 925793) (lf 925793))) (node (node (lf 103914386137229) (lf 123159530176596) (lf 103914386137229) (lf 103914386137229)) (node (lf 5570650179) (lf 8855401037858544992332) (lf 5570650179) (lf 5570650179)) (node (lf 15772442787) (lf 1130534363252768862) (lf 15772442787) (lf 15772442787)) (node (lf 3424567) (lf 999881586957287446) (lf 3424567) (lf 3424567))) (node (node (lf 1324114369164140578) (lf 9150611975841031946284) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 48933703852041) (lf 1117024657439916144) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925227) (lf 882780299661443080) (lf 1925227) (lf 1925227)) (node (lf 3285391) (lf 855771896036704288) (lf 3285391) (lf 3285391)))) (node (node (node (lf 95118293049477) (lf 6715425576528734748700) (lf 7231979461982978293816) (lf 95118293049477)) (node (lf 12550856883) (lf 954863185017077814) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522516036) (lf 1103503964563554326) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121147479) (lf 1044912086343942156) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805764245) (lf 102266795671606) (lf 10805764245) (lf 10805764245)) (node (lf 1414164371814629418) (lf 1080987063388209216) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832803997) (lf 138000118448170) (lf 14832803997) (lf 14832803997)) (node (lf 3195149) (lf 720658409657204758) (lf 3195149) (lf 3195149))) (node (node (lf 778303) (lf 125359358771296) (lf 778303) (lf 778303)) (node (lf 55531042086981) (lf 981901275455766612) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229092) (lf 666607517010395144) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490121) (lf 6494001596149522546714) (lf 3490121) (lf 3490121))) (node (node (lf 102815948431523) (lf 900818886352961588) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 1130511267736879112) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726093) (lf 6051198665889813790732) (lf 15906726093) (lf 15906726093)) (node (lf 10470121500) (lf 7453277329477995986980) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 1597587) (lf 100064886784054) (lf 7010591501604692099110) (lf 1597587)) (node (lf 130303739125925) (lf 8265123228703135580212) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793849485) (lf 1130507969470382092) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192090799) (lf 8781325796003048243212) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879456905) (lf 8412616103305648078876) (lf 8781695115361749106744) (lf 11879456905)) (node (lf 9002857885867424759956) (lf 1035930175722225722) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577650839) (lf 1103473178908606496) (lf 16577650839) (lf 16577650839)) (node (lf 136905775456441) (lf 7010456383720266088468) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10404369013426366930962) (lf 12483280954) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12685058205) (lf 8412670170690432434248) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 1103503966845255736) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 7231916392896497319958) (lf 3522845) (lf 3522845))) (node (node (lf 12013854883) (lf 819749694476828716) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167502018) (lf 1008926171754922074) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 7231817306008113594376) (lf 16577781927) (lf 16577781927)) (node (lf 3408215) (lf 7231979445490303877146) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221568645) (lf 119856096591962) (lf 792726998811541546) (lf 13221568645)) (node (lf 11745452199) (lf 7379535399074901999670) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 1103478675661520916) (lf 53331750395977) (lf 53331750395977)) (node (lf 1085498367919587504) (lf 720652911562194956) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7748434236364146507923) (lf 9150666010240467468316) (lf 1044942872669454404) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 8855473085556978401338) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987481672) (lf 1103478676735262756) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1810621) (lf 7010528441314304147476) (lf 1810621) (lf 1810621))) (node (node (lf 1279039888305635348) (lf 123158724870216) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819284142) (lf 8486529204579442917448) (lf 12819284142) (lf 12819284142)) (node (lf 6913040483) (lf 1103512763743715396) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 8560145016600784257046) (lf 3211569) (lf 3211569))) (node (node (lf 125906229436549) (lf 8486421102795223040044) (lf 125906229436549) (lf 125906229436549)) (node (lf 126457663258818) (lf 9150621013826612281444) (lf 126457663258818) (lf 126457663258818)) (node (lf 136904835916005) (lf 765686709349597192) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359079) (lf 738678305187987488) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1269899) (lf 131951865233436) (lf 8781478938181588418608) (lf 1269899)) (node (lf 1080961229026328720) (lf 1035927976698970166) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698586323) (lf 1130496975025029142) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 7231952416195958210572) (lf 2023603) (lf 2023603))) (node (node (lf 14295408773) (lf 100067638165556) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023607) (lf 1080980466318344256) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675162) (lf 1103492970520854566) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 6493947550754970746902) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939724) (lf 136353669906516) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161584323) (lf 9150593979034708475980) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727339076) (lf 5903588682303826657288) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3391803) (lf 6051252716781923729434) (lf 3391803) (lf 3391803))) (node (node (lf 126455515504802) (lf 1116987274044571692) (lf 126455515504802) (lf 126455515504802)) (node (lf 15638012101) (lf 1130485978969063432) (lf 15638012101) (lf 15638012101)) (node (lf 1630363545428901930) (lf 909801896888844296) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3359091) (lf 87966836457504) (lf 3359091) (lf 3359091)))) (node (node (node (lf 6346382602072256233604) (lf 6863008536317934354460) (lf 8191210153817619808312) (lf 6346382602072256233604)) (node (lf 12550824083) (lf 8855446061760190873654) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 1103469879971020826) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800631) (lf 6051207677487115059220) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416458903) (lf 116560447045686) (lf 12416458903) (lf 12416458903)) (node (lf 103916399648939) (lf 1117018059967332416) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690034775) (lf 1103483075587145776) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326221) (lf 6789140491931134230550) (lf 3326221) (lf 3326221))) (node (node (lf 10805813393) (lf 126459138850916) (lf 10805813393) (lf 10805813393)) (node (lf 97926681115943860034904068) (lf 9150611997831264501844) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892455) (lf 5682272789415183171592) (lf 1892455) (lf 1892455)) (node (lf 3293515) (lf 747682205907861530) (lf 3293515) (lf 3293515))) (node (node (lf 129205167055019) (lf 981883680853590068) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314800843) (lf 134699301928968) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177901) (lf 6789068428839538032652) (lf 16175177901) (lf 16175177901)) (node (lf 85771236130844) (lf 8560081973902582349860) (lf 85771236130844) (lf 85771236130844)))))) (node (node (node (node (node (lf 548883) (lf 14362435670) (lf 828752497295687716) (lf 548883)) (node (lf 8633913990596238000266) (lf 98964502741044) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634058123378647646346) (lf 1103463281961631756) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 666609716570521612) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 837755296893321244) (lf 882806687940509752) (lf 1187979)) (node (lf 1387139475112869908) (lf 8855473083357955145782) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9003002017000365523092) (lf 1103483074110750746) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130775) (lf 7231799298206673846292) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416458889) (lf 126456051843126) (lf 12416458889) (lf 12416458889)) (node (lf 105015911211163) (lf 1117021358502264896) (lf 105015911211163) (lf 105015911211163)) (node (lf 8523604059) (lf 134701986283568) (lf 8523604059) (lf 8523604059)) (node (lf 3326229) (lf 747680007421476886) (lf 3326229) (lf 3326229))) (node (node (lf 1335331) (lf 131956831289446) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 1053958869493825620) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777123) (lf 7231799291609604079624) (lf 131407277777123) (lf 131407277777123)) (node (lf 3178833) (lf 7453250302382673575962) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409359877) (lf 102263910547514) (lf 8191183122324250886182) (lf 1409359877)) (node (lf 130303739076749) (lf 1008905281033994292) (lf 130303739076749) (lf 130303739076749)) (node (lf 990904631520952460) (lf 134699570364428) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080995317913600174) (lf 6789095450437302304780) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1812111379) (lf 8855355975473992138780) (lf 104459510874174) (lf 1812111379)) (node (lf 34638441930791) (lf 8265042167208377647162) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348809) (lf 1130507970812559392) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056427) (lf 6051252713483388846100) (lf 2056427) (lf 2056427))) (node (node (lf 837755303000948874) (lf 14630469696) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4362592315) (lf 8265105225299742343240) (lf 4362592315) (lf 4362592315)) (node (lf 6510288977) (lf 134702925742142) (lf 6510288977) (lf 6510288977)) (node (lf 3162407) (lf 8560081966206000955414) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 1008900880973955116) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167501956) (lf 8855464099248444571744) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731273498697) (lf 6051252706886319079432) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473755) (lf 882790195266093082) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221666949) (lf 1117024658312331376) (lf 855777393594843178) (lf 13221666949)) (node (lf 16040583343) (lf 8264979114614571089974) (lf 16040583343) (lf 16040583343)) (node (lf 1513271052884082760) (lf 134700107169812) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 811059) (lf 738667310608580620) (lf 811059) (lf 811059))) (node (node (lf 10182981046450943836164) (lf 11543248940) (lf 1071967769371213898) (lf 10182981046450943836164)) (node (lf 105015642742935) (lf 1008916274136809536) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224209946) (lf 134701180911652) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1040505) (lf 855765298966937620) (lf 1040505) (lf 1040505))) (node (node (lf 86322065875085) (lf 13422805064) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592289) (lf 9150639012831959007304) (lf 4362592289) (lf 4362592289)) (node (lf 15772459235) (lf 138003608223824) (lf 15772459235) (lf 15772459235)) (node (lf 3391797) (lf 8781532967083465801750) (lf 3391797) (lf 3391797))) (node (node (lf 8412526040113556504708) (lf 8855392013067104190508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 9150639029324633423974) (lf 48933703852101) (lf 48933703852101)) (node (lf 136905372803301) (lf 828737103596027912) (lf 136905372803301) (lf 136905372803301)) (node (lf 3342697) (lf 6789194540624220913696) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1206988891270258692) (lf 7527046286976412385308) (lf 882802289893998640) (lf 1206988891270258692)) (node (lf 3691421747) (lf 7822320307239519846454) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1130507970141470742) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 8781478918390379118604) (lf 1859763) (lf 1859763))) (node (node (lf 5838921751) (lf 117659824472116) (lf 5838921751) (lf 5838921751)) (node (lf 12416639157) (lf 117656200593472) (lf 12416639157) (lf 12416639157)) (node (lf 14832853205) (lf 1130500274902138922) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 693636811892932630) (lf 3178761) (lf 3178761))) (node (node (lf 516129) (lf 136353804124246) (lf 516129) (lf 516129)) (node (lf 14161633475) (lf 1053954471447314508) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425541) (lf 630578719991365640) (lf 128108474425541) (lf 128108474425541)) (node (lf 3547567) (lf 720660608680460314) (lf 3547567) (lf 3547567))) (node (node (lf 58827831877675) (lf 8264961099116549947444) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 1130496974085505032) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234498250) (lf 1044909887320621064) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3539315) (lf 6789167521225479897124) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1204357) (lf 819749699509993516) (lf 882795692287361060) (lf 1204357)) (node (lf 26941055131661) (lf 9150485879449511854132) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 1103466580496564236) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324327) (lf 6124994649384040972300) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695883) (lf 1008892084880932892) (lf 909828285167910968) (lf 1695883)) (node (lf 101716973740181) (lf 900822184887844922) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775720983) (lf 1103492969715548186) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577650871) (lf 8559964871516177481748) (lf 16577650871) (lf 16577650871))) (node (node (lf 101165137297544) (lf 12214845494) (lf 101165137297544) (lf 101165137297544)) (node (lf 9224227824150619963546) (lf 136347898544192) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025162959) (lf 1103486374658949176) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293463) (lf 7453250300183650320406) (lf 3293463) (lf 3293463))) (node (node (lf 6644080675) (lf 136355146301546) (lf 6644080675) (lf 6644080675)) (node (lf 125908377215173) (lf 8855419057754612645974) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407277777063) (lf 8781325793804024987656) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342673) (lf 7231916395095520575514) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630618117) (lf 136348770959424) (lf 8560145025396877279270) (lf 4630618117)) (node (lf 8707709976289488486540) (lf 8855473082258443518004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472097415308) (lf 1103464382010146836) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856913489) (lf 693631313797922828) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 9150548916650155622428) (lf 1044939574134636606) (lf 12013707411)) (node (lf 34638307581975) (lf 954865384040333370) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 134700912476192) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056413) (lf 7231844334202947633172) (lf 2056413) (lf 2056413))) (node (node (lf 981886983751221386) (lf 15704342592) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823216705591) (lf 8634058121173113978952) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025212065) (lf 1103503967247908926) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326247) (lf 828744800714293270) (lf 3326247) (lf 3326247))) (node (node (lf 10773348923200854310916) (lf 94566456229932) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503843529) (lf 1035951068054077536) (lf 15503843529) (lf 15503843529)) (node (lf 66528037642341) (lf 6493992579054663139336) (lf 66528037642341) (lf 66528037642341)) (node (lf 3514795) (lf 1044919782925271066) (lf 3514795) (lf 3514795)))) (node (node (node (lf 145140366778372) (lf 98966515908636) (lf 1071950177185234986) (lf 145140366778372)) (node (lf 167130062790700) (lf 837769594705231926) (lf 167130062790700) (lf 167130062790700)) (node (lf 1728595) (lf 1130534358286712852) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 7010528436916257636364) (lf 2056437) (lf 2056437))) (node (node (lf 14295408787) (lf 123156845821996) (lf 1071978764487606352) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 109959619084352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 1103512761596231716) (lf 121510733439179) (lf 121510733439179)) (node (lf 991345) (lf 909808493958610964) (lf 991345) (lf 991345))) (node (node (lf 88521223348365) (lf 136353133035596) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 1117002667207360584) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 134705744511064) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 82469278318614) (lf 3522869) (lf 3522869))) (node (node (lf 161631833481250) (lf 8855446056262632734764) (lf 161631833481250) (lf 161631833481250)) (node (lf 48933166948361) (lf 9150666053121420951658) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992019110461640) (lf 8781505937789120135176) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506539) (lf 8560118000500578123808) (lf 3506539) (lf 3506539)))) (node (node (node (lf 95118293082253) (lf 8855211860285916020764) (lf 1044931877553176624) (lf 95118293082253)) (node (lf 12550840499) (lf 918834387998048310) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369429) (lf 134700241387542) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007269) (lf 8560199054298754662412) (lf 2007269) (lf 2007269))) (node (node (lf 14429905047) (lf 131953475846196) (lf 14429905047) (lf 14429905047)) (node (lf 136351858475188) (lf 1026943867054456896) (lf 136351858475188) (lf 136351858475188)) (node (lf 15101305037) (lf 1103489672254357546) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 6789122477532624715798) (lf 3293449) (lf 3293449))) (node (node (lf 778267) (lf 131956025983066) (lf 778267) (lf 778267)) (node (lf 46734412161093) (lf 8855401042256591503444) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132901) (lf 5903624711100845686792) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227973) (lf 8560027925209495666714) (lf 3227973) (lf 3227973))) (node (node (lf 1342130966965346338) (lf 8264979113515059462196) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1486246157188956235) (lf 1103486371437723656) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 9224444022773874507946) (lf 5534689831825006821388) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3219847) (lf 8560054952304818077732) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335435) (lf 98965375156276) (lf 6789167522324991524902) (lf 1335435)) (node (lf 103915728511147) (lf 9150539922645040398388) (lf 103915728511147) (lf 103915728511147)) (node (lf 1495237412451287052) (lf 1103473177566429196) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1648386740300103782) (lf 7453160222693544607756) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 10805715085) (lf 85770363207708) (lf 1044936275599753272) (lf 10805715085)) (node (lf 101716973625493) (lf 981886979388473402) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577716439) (lf 1130525562596212762) (lf 16577716439) (lf 16577716439)) (node (lf 8121032761) (lf 6272586620770541846548) (lf 8121032761) (lf 8121032761))) (node (node (lf 6107144219) (lf 128655343566906) (lf 6107144219) (lf 6107144219)) (node (lf 12685107373) (lf 9150503904843137646664) (lf 12685107373) (lf 12685107373)) (node (lf 123160269373646) (lf 1130514569493037112) (lf 123160269373646) (lf 123160269373646)) (node (lf 3375389) (lf 8781415873493153955862) (lf 3375389) (lf 3375389))) (node (node (lf 12013838499) (lf 16644030584) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 1080981566769725526) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007335) (lf 6272586614173472079880) (lf 15504007335) (lf 15504007335)) (node (lf 3473749) (lf 7010591495007622332442) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9463472261) (lf 1117009265149542484) (lf 1071947978161979430) (lf 9463472261)) (node (lf 11879702695) (lf 1080962875072053300) (lf 11879702695) (lf 11879702695)) (node (lf 1827023) (lf 1103473178103300116) (lf 1827023) (lf 1827023)) (node (lf 132507192107185) (lf 6789122472035066576908) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161207443) (lf 8855464061865049227292) (lf 909834882774548548) (lf 14161207443)) (node (lf 101717107957927) (lf 1008908579568877626) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449987498068) (lf 1130534359092019232) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2007229) (lf 738671708118220820) (lf 2007229) (lf 2007229))) (node (node (lf 15944730714125) (lf 112163608428616) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015844192430) (lf 8855446071655795523656) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101313184) (lf 134703328395332) (lf 15101313184) (lf 15101313184)) (node (lf 3309867) (lf 855766397941694486) (lf 3309867) (lf 3309867))) (node (node (lf 99517413499013) (lf 7896125292435443646508) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503909059) (lf 1080987064327864416) (lf 15503909059) (lf 15503909059)) (node (lf 13282196226605860044872) (lf 747672310840082440) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3457381) (lf 1071941381092212762) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13490069641) (lf 123155772080156) (lf 828759094365454384) (lf 13490069641)) (node (lf 132503030833297) (lf 981884780365217846) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704933395) (lf 1103472078725873686) (lf 5704933395) (lf 5704933395)) (node (lf 2056439) (lf 792710506137124876) (lf 2056439) (lf 2056439))) (node (node (lf 12147990677) (lf 131952938975276) (lf 12147990677) (lf 12147990677)) (node (lf 1515577) (lf 112158642372672) (lf 1515577) (lf 1515577)) (node (lf 122610245001371) (lf 1130504672680280102) (lf 122610245001371) (lf 122610245001371)) (node (lf 925761) (lf 1071938082557263892) (lf 925761) (lf 925761))) (node (node (lf 6936696433977169445004) (lf 125358553464916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11880144581317376901187) (lf 9150548943038434689100) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 8634112179769926238370) (lf 5460866824533992112136) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522871) (lf 1071939182068957206) (lf 3522871) (lf 3522871))) (node (node (lf 127005875298467) (lf 1026915281496997932) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874249) (lf 1130480481410842632) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076604459) (lf 8191237149027105013768) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309935) (lf 8191210140623480274976) (lf 3309935) (lf 3309935)))) (node (node (node (lf 112710479093893) (lf 810733699129049116) (lf 7453340390867895566392) (lf 112710479093893)) (node (lf 12282388643) (lf 963870384271835190) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522515988) (lf 1130525562327777302) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121147447) (lf 1071933684510818316) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659209) (lf 12214337590) (lf 10134659209) (lf 10134659209)) (node (lf 1414164371814629402) (lf 1117015860944044096) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832738461) (lf 134701583630378) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 8560009908611962896406) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 126458870415456) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 8855446078252865290324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003056068993060733092) (lf 8191020976244990836744) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162443) (lf 6789149501329412243482) (lf 3162443) (lf 3162443))) (node (node (lf 129204227498147) (lf 918833285130879028) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206375243971) (lf 1130514566271811592) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726061) (lf 6124985642184786214924) (lf 15906726061) (lf 15906726061)) (node (lf 85771235622940) (lf 792723699739787300) (lf 85771235622940) (lf 85771235622940))))) (node (node (node (node (lf 1597603) (lf 1116992772475125814) (lf 7231952430489609371686) (lf 1597603)) (node (lf 103915728511141) (lf 9150566944242804670516) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871693) (lf 1103489670241091596) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192058063) (lf 6051225687487578062860) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879587985) (lf 8633977032190565351452) (lf 882809985938522174) (lf 11879587985)) (node (lf 9002839869819446395028) (lf 1080966172667019322) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 1130496975696117792) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905708437736) (lf 7231817312605183361044) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 102814874558611) (lf 13422362688) (lf 102814874558611) (lf 102814874558611)) (node (lf 12684992669) (lf 8634031099575349706824) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018385) (lf 1103509464403476536) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195173) (lf 7453277321781414592534) (lf 3195173) (lf 3195173))) (node (node (lf 15235080355) (lf 819749698637578284) (lf 15235080355) (lf 15235080355)) (node (lf 7822338331541218279556) (lf 9150612001129799385178) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266394278) (lf 7453178234893030866952) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227993) (lf 855768596964950042) (lf 3227993) (lf 3227993)))) (node (node (node (lf 10000375941) (lf 1117015862219309152) (lf 8560081977201117233194) (lf 10000375941)) (node (lf 12819226795) (lf 7527109351664846848054) (lf 12819226795) (lf 12819226795)) (node (lf 62127843418185) (lf 1103483073708097556) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124990128) (lf 720652912099065868) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1220629) (lf 1080949680932519964) (lf 1071964470836330564) (lf 1220629)) (node (lf 135802102669479) (lf 1053944575842664506) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 1103483074781839396) (lf 1794139) (lf 1794139)) (node (lf 1126034063100707004) (lf 792714903646765076) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1279038238836817932) (lf 125357748158536) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015844192430) (lf 8855464086054305038408) (lf 105015844192430) (lf 105015844192430)) (node (lf 7181475939) (lf 134703731048522) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 8781505945485701529622) (lf 3244337) (lf 3244337))) (node (node (lf 810742502000967812) (lf 8633995055385167888428) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 126458200129730) (lf 9150639028225121796196) (lf 126458200129730) (lf 126458200129730)) (node (lf 128108608659657) (lf 7231916385199915925512) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408231) (lf 738678305724858400) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1400971) (lf 136349911810076) (lf 7231979457584931782704) (lf 1400971)) (node (lf 1080961229026328720) (lf 1053942375476887606) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916739) (lf 1130500273559961622) (lf 14295916739) (lf 14295916739)) (node (lf 2056419) (lf 7453313345080875483148) (lf 2056419) (lf 2056419))) (node (node (lf 14295670933) (lf 12080119860) (lf 14295670933) (lf 14295670933)) (node (lf 66524816023605) (lf 1117009263874179136) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029609626) (lf 1130514568285077542) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195139) (lf 7010456384819777716246) (lf 3195139) (lf 3195139))) (node (node (lf 8117414155484147122316) (lf 14228111444) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235326147) (lf 1008918475173527628) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727339044) (lf 6051162634893771505672) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3440955) (lf 6789122479731647971354) (lf 3440955) (lf 3440955))) (node (node (lf 126456052375714) (lf 6863008549512073887796) (lf 126456052375714) (lf 126456052375714)) (node (lf 13490495625) (lf 1103466580228128776) (lf 13490495625) (lf 13490495625)) (node (lf 1630361895557480490) (lf 909801897425715208) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391859) (lf 999887084515426336) (lf 3391859) (lf 3391859)))) (node (node (node (lf 7526974222789667537028) (lf 819740898383806492) (lf 8560145035292481929272) (lf 7526974222789667537028)) (node (lf 6863008549520194945170) (lf 9150593966940080570422) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510330671253) (lf 1130491477735243802) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798679) (lf 6124994653782087483412) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416376969) (lf 117659958689846) (lf 12416376969) (lf 12416376969)) (node (lf 103916399648923) (lf 125352782102592) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701915) (lf 1103489672657010736) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178773) (lf 7453223278585886048278) (lf 3178773) (lf 3178773))) (node (node (lf 15100813469) (lf 131956697071716) (lf 15100813469) (lf 15100813469)) (node (lf 117111478853827) (lf 9150621005030519259220) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616103) (lf 6051207670890045292552) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440973) (lf 747682206444732442) (lf 3440973) (lf 3440973))) (node (node (lf 129205167022243) (lf 1008905279020466228) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314768067) (lf 137997836812296) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906676941) (lf 7010429357724455305228) (lf 15906676941) (lf 15906676941)) (node (lf 11543863340) (lf 8781442902787499622436) (lf 11543863340) (lf 11543863340)))))) (node (node (node (node (node (lf 548899) (lf 16644137080) (lf 8560118002699601379364) (lf 548899)) (node (lf 8633913991695749628042) (lf 7822320306140008218676) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478159274122) (lf 1130484879725854732) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929895) (lf 8191020978444014092300) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433745) (lf 9150422815860589019164) (lf 8191237175415384080440) (lf 1433745)) (node (lf 1387137825643986964) (lf 8855491097756464660534) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1098999269653250196) (lf 1103486372645683226) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130743) (lf 7453160227091591118868) (lf 16712130743) (lf 16712130743))) (node (node (lf 828750302433935496) (lf 128655075131446) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 102816351084699) (lf 128651317035072) (lf 102816351084699) (lf 102816351084699)) (node (lf 8523604055) (lf 1103503966308384816) (lf 8523604055) (lf 8523604055)) (node (lf 3162391) (lf 8560036930209727168534) (lf 3162391) (lf 3162391))) (node (node (lf 2617548835) (lf 136354877866086) (lf 2617548835) (lf 2617548835)) (node (lf 117111747322053) (lf 9150666041026793046100) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257891) (lf 7453160220494521352200) (lf 15638257891) (lf 15638257891)) (node (lf 3211601) (lf 765696604417376282) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483101701) (lf 116557561364544) (lf 8560118003799113007142) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 9150611980239078457396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062962225558880396) (lf 1103503963892465676) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1080995317645164718) (lf 7010456379322219577356) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5570256915) (lf 9150503880653881835548) (lf 999903577189777470) (lf 5570256915)) (node (lf 34638441930775) (lf 918836587021303866) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769431) (lf 1103489671583268896) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056411) (lf 6272613642368306118676) (lf 2056411) (lf 2056411))) (node (node (lf 981870491076804746) (lf 15033172032) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 69823350956091) (lf 9150548940839411433544) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332287299617) (lf 138001460625470) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211559) (lf 8781442895090918227990) (lf 3211559) (lf 3211559))) (node (node (lf 55528894341157) (lf 1053936877918748716) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430052547) (lf 1026943868799320160) (lf 14430052547) (lf 14430052547)) (node (lf 66528037642343) (lf 720650712538939400) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490139) (lf 909811792493494298) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221798021) (lf 131950724497520) (lf 882798990822244394) (lf 13221798021)) (node (lf 8781505959783715651750) (lf 8412553067204515938358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1513271053890756684) (lf 134700107235348) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 679987) (lf 8560027917512914272268) (lf 679987) (lf 679987))) (node (node (lf 10182981059645083369476) (lf 109962706092076) (lf 999910174259609674) (lf 10182981059645083369476)) (node (lf 135802505322647) (lf 1053952271081603136) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558295504352788506) (lf 134701180977188) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1040497) (lf 7453367392674450538516) (lf 1040497) (lf 1040497))) (node (node (lf 103914386186389) (lf 116561923440716) (lf 103914386186389) (lf 103914386186389)) (node (lf 35737953509409) (lf 1053952272424058952) (lf 35737953509409) (lf 35737953509409)) (node (lf 15369789635) (lf 134705744511056) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 909809593470238742) (lf 3424565) (lf 3424565))) (node (node (lf 1026919682631049348) (lf 9150539918246993887276) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729796874309) (lf 9150666050922397696102) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388489) (lf 828737104132898824) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359083) (lf 792721501253402656) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1207006483456303108) (lf 7822194192156302082076) (lf 8560172052492199690288) (lf 1207006483456303108)) (node (lf 3959857203) (lf 8265042165009354391606) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 1103489670912180246) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 7231979437793722482700) (lf 1728691) (lf 1728691))) (node (node (lf 1252047979033059346) (lf 123157382692916) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 136901614297269) (lf 1008926169741606976) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853197) (lf 1103483075184492586) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 8191048005539336503318) (lf 3211529) (lf 3211529))) (node (node (lf 778273) (lf 14362329174) (lf 778273) (lf 778273)) (node (lf 15235375299) (lf 9150666036628746534988) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425509) (lf 8559919828922833928200) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457347) (lf 6125057707475405668378) (lf 3457347) (lf 3457347))) (node (node (lf 1342104577746755618) (lf 8855256909476329340980) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 58829979623499) (lf 1103478674856214536) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444023324234498218) (lf 999873890375893000) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3252619) (lf 7010528450110397169700) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 1053936880133685292) (lf 8191264186018032074788) (lf 1335429)) (node (lf 24741897609229) (lf 9150503893848021368884) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 1103469879031496716) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648379043718709350) (lf 6272568601973985820684) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 1695919) (lf 1053928081825726492) (lf 8560199078488010473528) (lf 1695919)) (node (lf 103915996995749) (lf 918836583665762362) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104422856315822162) (lf 1130514567479771162) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1117028512710705334) (lf 8781325800401094754324) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 101165808402568) (lf 12482773050) (lf 101165808402568) (lf 101165808402568)) (node (lf 9224218816401005428890) (lf 7822338331533634011208) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245099727) (lf 1130507972423172152) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326231) (lf 765694405394120726) (lf 3326231) (lf 3326231))) (node (node (lf 2886000675) (lf 15704506474) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853765) (lf 8855446079352376918102) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 5903651732698609958920) (lf 16577798375) (lf 16577798375)) (node (lf 3375445) (lf 7453277323980437848090) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483200005) (lf 9329164352) (lf 882796791798988838) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 8855491096656953032756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695947) (lf 1103466581033435156) (lf 1695947) (lf 1695947)) (node (lf 62129856913457) (lf 693631314334793740) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161191059) (lf 8855446047466539712540) (lf 1071961172301512766) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 963872583295090746) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426865737) (lf 134700912541728) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056381) (lf 720657309608706068) (lf 2056381) (lf 2056381))) (node (node (lf 1286173) (lf 16107044928) (lf 1286173) (lf 1286173)) (node (lf 8523341883) (lf 9150566955237920948296) (lf 8523341883) (lf 8523341883)) (node (lf 15101313244) (lf 1130525565012131902) (lf 15101313244) (lf 15101313244)) (node (lf 3162411) (lf 8560117995003019984918) (lf 3162411) (lf 3162411))) (node (node (lf 99517413499043) (lf 7822320301741961707564) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503909065) (lf 9150639026026098540640) (lf 15503909065) (lf 15503909065)) (node (lf 62129454227529) (lf 6789149491433807593480) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375461) (lf 1071941381092147226) (lf 3375461) (lf 3375461)))) (node (node (node (lf 17717329929) (lf 100066027552796) (lf 7010591507102250238000) (lf 17717329929)) (node (lf 167133284016172) (lf 918834384642506806) (lf 167133284016172) (lf 167133284016172)) (node (lf 5839167571) (lf 1130488178931875862) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 765688908372852748) (lf 2007267) (lf 2007267))) (node (node (lf 99516339626131) (lf 125355869110316) (lf 1071984262045827160) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 1008918473160097856) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733373595) (lf 1130534359360454692) (lf 121510733373595) (lf 121510733373595)) (node (lf 991329) (lf 81369766690836) (lf 991329) (lf 991329))) (node (node (lf 103914654638221) (lf 13691240524) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033730115) (lf 9150539935839179931724) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 134706147213400) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 999881586957221910) (lf 3359031) (lf 3359031))) (node (node (lf 161635054706722) (lf 9150593961442522431532) (lf 161635054706722) (lf 161635054706722)) (node (lf 57729259970569) (lf 1080992561886003306) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425608) (lf 7453367386077380771848) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539307) (lf 7231979448788838760480) (lf 3539307) (lf 3539307)))) (node (node (node (lf 112710479126669) (lf 9150359765465805717532) (lf 1044931877553242160) (lf 112710479126669)) (node (lf 12148170915) (lf 8265096208204882935862) (lf 12148170915) (lf 12148170915)) (node (lf 46734814781461) (lf 137998776270870) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007253) (lf 1044912086343876620) (lf 2007253) (lf 2007253))) (node (node (lf 118209782145171) (lf 136351522422836) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 1035951066443415616) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 1103492970789290026) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 7010483406417541988374) (lf 3326217) (lf 3326217))) (node (node (lf 516119) (lf 136354072559706) (lf 516119) (lf 516119)) (node (lf 55530505183301) (lf 9150548947436481200212) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474179749) (lf 6051198663690790535176) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260741) (lf 8781388854094412939290) (lf 3260741) (lf 3260741))) (node (node (lf 102816082665643) (lf 9150422829054728552500) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 1130507969201946632) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177963) (lf 5682263784414951669772) (lf 16175177963) (lf 16175177963)) (node (lf 3416479) (lf 7010555471708161441828) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597579) (lf 1116991672963498036) (lf 6789194543922755797030) (lf 1597579)) (node (lf 97318390292621) (lf 8265105214304626065460) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849541) (lf 1130496974353940492) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192090855) (lf 675616915288408076) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879456909) (lf 7822320292945868685340) (lf 1071957873766629432) (lf 11879456909)) (node (lf 103915996881045) (lf 1008908577555349562) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038103) (lf 1130534358689366042) (lf 14967038103) (lf 14967038103)) (node (lf 8120901689) (lf 6493947549655459119124) (lf 8120901689) (lf 8120901689))) (node (node (lf 50031738724379) (lf 131953878499386) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107357) (lf 7896161336625625464904) (lf 12685107357) (lf 12685107357)) (node (lf 123160269340878) (lf 134702523088952) (lf 123160269340878) (lf 123160269340878)) (node (lf 3440925) (lf 6789194535126662774806) (lf 3440925) (lf 3440925))) (node (node (lf 15235063971) (lf 9150395803058917769260) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 8855446081551400173658) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577847527) (lf 6493947543058389352456) (lf 16577847527) (lf 16577847527)) (node (lf 3490133) (lf 828746999737548826) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000343173) (lf 116557561708628) (lf 6789194546121779052586) (lf 10000343173)) (node (lf 12819243183) (lf 1116991672091082804) (lf 12819243183) (lf 12819243183)) (node (lf 1958095) (lf 1103475377126588436) (lf 1958095) (lf 1958095)) (node (lf 132507192074417) (lf 7010483400919983849484) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013756563) (lf 9150611967044938924060) (lf 107758045757508) (lf 12013756563)) (node (lf 105015777091751) (lf 9150611983537613340730) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691900403601495457864) (lf 1103475378200330276) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1941725) (lf 6789149498030877360148) (lf 1941725) (lf 1941725))) (node (node (lf 18143888187405) (lf 116561655005256) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819316918) (lf 9150593976835685220424) (lf 12819316918) (lf 12819316918)) (node (lf 15101296800) (lf 134703328460868) (lf 15101296800) (lf 15101296800)) (node (lf 3326251) (lf 855766398478565398) (lf 3326251) (lf 3326251))) (node (node (lf 125906229502117) (lf 8265060173910305767468) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909071) (lf 1117015861346893920) (lf 15503909071) (lf 15503909071)) (node (lf 13282196226605860028488) (lf 6494019600652427411464) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3506533) (lf 7231862355198526914592) (lf 3506533) (lf 3506533)))) (node (node (node (lf 109960827576452) (lf 125354795368476) (lf 8191183127821809025072) (lf 109960827576452)) (node (lf 97318457409680) (lf 1008906378532094006) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107619411) (lf 1103473178237517846) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 8560081960708442816524) (lf 2023651) (lf 2023651))) (node (node (lf 14295474325) (lf 136350985551916) (lf 14295474325) (lf 14295474325)) (node (lf 35737953558581) (lf 981901273039798336) (lf 35737953558581) (lf 35737953558581)) (node (lf 120410684874907) (lf 1130507971215212582) (lf 120410684874907) (lf 120410684874907)) (node (lf 794689) (lf 5903651740395191353366) (lf 794689) (lf 794689))) (node (node (lf 8117288054694580748428) (lf 126458065109076) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 9150566957436944203852) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 5534653800828964536328) (lf 1876069) (lf 1876069)) (node (lf 3277113) (lf 8781650060673777647638) (lf 3277113) (lf 3277113))) (node (node (lf 127005875364007) (lf 1053936879261270060) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 1103463281693196296) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630363545429098570) (lf 8560172030501967134728) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3342703) (lf 882793493264105504) (lf 3342703) (lf 3342703)))) (node (node (node (lf 112711552835717) (lf 8264952078723155656732) (lf 855785089639366712) (lf 112711552835717)) (node (lf 12282388627) (lf 9150566945342316298294) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 1103509462121775126) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800679) (lf 5682272796012252938260) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416376981) (lf 109963377180726) (lf 12416376981) (lf 12416376981)) (node (lf 105016045559987) (lf 123153758814272) (lf 105016045559987) (lf 105016045559987)) (node (lf 8265136760400524181660) (lf 1130525563669954602) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3260685) (lf 8781370837496880168982) (lf 3260685) (lf 3260685))) (node (node (lf 4362346525) (lf 136354475212896) (lf 4362346525) (lf 4362346525)) (node (lf 97926681079912863791333380) (lf 9150593983432754987092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 8559955857719852957704) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195211) (lf 7231871359099246788634) (lf 3195211) (lf 3195211))) (node (node (lf 129205167038635) (lf 954862082686713908) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314784459) (lf 134699301863432) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177957) (lf 6272559594774731063308) (lf 16175177957) (lf 16175177957)) (node (lf 918820095219302428) (lf 792723700276658212) (lf 918820095219302428) (lf 918820095219302428))))) (node (node (node (node (lf 873787397950750852) (lf 100064887291958) (lf 7453313359374526644262) (lf 873787397950750852)) (node (lf 97318390243469) (lf 8412724202890844700724) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 1103492968776024076) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192058031) (lf 6125012663782550487052) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 792721505079361672) (lf 8855337961075482624028) (lf 882809986475393086) (lf 792721505079361672)) (node (lf 9002857884217955877012) (lf 1116994970222854202) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 1103478676466827296) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905708437688) (lf 693635711844433940) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 120407060603027) (lf 13690830912) (lf 120407060603027) (lf 120407060603027)) (node (lf 851282596235411612) (lf 9150539933640156676168) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 53332690018337) (lf 1130534360702631992) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227941) (lf 792716003158392854) (lf 3227941) (lf 3227941))) (node (node (lf 12013887651) (lf 837764092986343468) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 1080983765792981082) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 693629114774667272) (lf 1908841) (lf 1908841)) (node (lf 3277145) (lf 855768597501820954) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074117765) (lf 1117018061242564708) (lf 8560118005998136262698) (lf 11074117765)) (node (lf 16040452267) (lf 7822257256844736544822) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192781) (lf 1130507970007253012) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124957360) (lf 6789140486433576091660) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 29139004465157) (lf 1116978477951549468) (lf 999906875724726340) (lf 29139004465157)) (node (lf 135802102669463) (lf 1116994970625966138) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 1103486373316771876) (lf 52232909840411) (lf 52232909840411)) (node (lf 8523735135) (lf 8560117993903508357140) (lf 8523735135) (lf 8523735135))) (node (node (lf 1279039888305586188) (lf 126457259802696) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356228145) (lf 9150611991234194735176) (lf 35738356228145) (lf 35738356228145)) (node (lf 7181492323) (lf 134703731114058) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 7453367393773962166294) (lf 3309873) (lf 3309873))) (node (node (lf 1026919682631049378) (lf 9150503889449974857772) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 126458200178888) (lf 1053967665586847844) (lf 126458200178888) (lf 126458200178888)) (node (lf 136905372803303) (lf 792708306576998408) (lf 136905372803303) (lf 136905372803303)) (node (lf 3539303) (lf 8191093047033168429088) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1663115) (lf 10470015004) (lf 855780692129726512) (lf 1663115)) (node (lf 131953275027600) (lf 1080963973643763766) (lf 131953275027600) (lf 131953275027600)) (node (lf 14295916691) (lf 1103483073842315286) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 828739302619283468) (lf 2056403) (lf 2056403))) (node (node (lf 99516339626117) (lf 109963242962996) (lf 99516339626117) (lf 99516339626117)) (node (lf 1405158271937331252) (lf 116556688949312) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9224362949183415074970) (lf 134701315129382) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227907) (lf 7231817313704694988822) (lf 3227907) (lf 3227907))) (node (node (lf 8117414157133615890572) (lf 123159664394326) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1663171) (lf 9150611993433217990732) (lf 1663171) (lf 1663171)) (node (lf 13134550210374361710628) (lf 6272523563778688778248) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3506491) (lf 7010483408616565243930) (lf 3506491) (lf 3506491))) (node (node (lf 126456052433063) (lf 819754092523339828) (lf 126456052433063) (lf 126456052433063)) (node (lf 15638012041) (lf 1103469878763061256) (lf 15638012041) (lf 15638012041)) (node (lf 131407411962059) (lf 8560199052099731406856) (lf 131407411962059) (lf 131407411962059)) (node (lf 3424627) (lf 1071944679627096096) (lf 3424627) (lf 3424627)))) (node (node (node (lf 7527046280383705464964) (lf 8264961085922410414108) (lf 8781505964177399201848) (lf 7527046280383705464964)) (node (lf 1482805) (lf 1008906380545622070) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 1103472078994309146) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986798647) (lf 6272568606372032331796) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805747849) (lf 119858981978166) (lf 10805747849) (lf 10805747849)) (node (lf 103916399583387) (lf 1080990361923141696) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701911) (lf 1103492971191943216) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195157) (lf 6494001593950499291158) (lf 3195157) (lf 3195157))) (node (node (lf 123705863938193) (lf 136354743648356) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907571876035) (lf 1035944470984310868) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808365607) (lf 6124994647185017716744) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457357) (lf 8781397861293667696666) (lf 3457357) (lf 3457357))) (node (node (lf 6862972516324592599178) (lf 1053941275965259828) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8043708269824413548682) (lf 1103503963624030216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676909) (lf 7231790286609372577804) (lf 15906676909) (lf 15906676909)) (node (lf 12080734260) (lf 7010591500505180471332) (lf 12080734260) (lf 12080734260)))))))
set_option maxRecDepth 524288 in
private def p31992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aa410b8202a3f7064c0de51f9847218e28fbc6ff01851cee8d3873aa3bf01748ef51f586fe437a8f9c19122dd47c603291ef809a47b637486f4a3d71b3c59c5179813a45e400c873f00b6198432a91af05a608d40ed809104be1874355863893af45e4055815e934f275c36589a6946308cc10349ff94621b2c4ff51df8d4a1aa48ef475b8fde1d6a8f4c78d0ec61bea8f3c7350f561be28f2c097043e095a8f1c6c7160d46fe02c8097043e46fa8f0c32718f9477e0cc823b040d477611a81d8a3b7003401a815f0255476611a9182a3af05f429b4bb18dae2ec28e9c6a523a6263a8eacc890e7e31928e9c6cb12591e463f78790a3a3099c142473984ce0bd2397c72f0e7209325e7c6d5179d473e1338282a39b016c35286a9040a00648bc51cb815604b28e1c05b0d4e1aa48e151c980b61a9c3548023004a306c61f91c381560514095518d84d20cb417a4c8f812a463237fc6ff0fda1b9a46ad16d0db6300c46c88d52385320664085d5191d471e01c8c2aa38b04642828c94a3871b1446b51b3887214528a9c0932365447e055917899f332ac0b18c6a98fb099c63e473b8e76313c0b08c52993b32740b0816319021cfc62d4cb98c12448488f4c178fd61cba609ccb91826305a394c7e70e512356352865d0caa236467c88d30b3a16fc30488d4997308441068cb88dd31f9c3744c7d8506454c17a47598fe21d6239dc16302d231f2398c7310e76093a609c20b182547063f686f29a8b46a46a251a18c9246843d751bf807e01ea8dec18f235607a48dac7270fda1cc28d4c4352351447e66e911f235546ce02c803500f546ae0c781cea3531a9c8c751a5847a081a8c7c4970a311cfe02d918e8e771fb439d46e18dc21cfa641cc83232f05a462e518d80b205348c647078fd61c1a8c8c3a9003d45be12082b703b11c4e3e9871299f31a9446988d90c1a2342615c3df00ad1b6e36d8c2b0d5e1aac35491af045232d611e8338989b0a8c19b4725a34a1c92601c6a923511b6e8c89197196a46e464b916f054630ac10c8cf918061b6c392919319c60b148d94c03a2de46ac6019197196a1aa433086550dca012c8da8025189a0ce408091bb84820b3a8dcc143234d46de012804aa36b03cc0258025189946ae3548337232e32d408291ab0cc2195407c82cea357464401f805922fe09040c8809100ae0eb40ed519d8fd61c928c8cc2b235e333e35786ab0d521a94116823100ba08f4667517f8d5245fa667c193040d30ae8cc8cf9233a46ac8d78d0b041a30ac04a919919f246ac8d78d0b233a083461580590416333c01f807b0286325c8c891b382d231e28c8d19d233233e48d591af1a16083461580590416333c01f919100f546c635386a522414646685820d185601648c88d530d4e05f488c51af8d5246b611b8338a357465c65a51a984820ce28d3c6a90d4e04a602d8128a34b1fac37251a38fda1bfa8d0c7f10fb5466635486a500ba4662882c05f2209467e140802f0355467646c919b8d9623128c7c6a90d4e463a8ccc23d0405071e0be8514837f06fc00781c6a32f1aa4353816102c6325c63c919580b6463a8c9c18f0399464635486a702e205b463c8c97231f02c4096518d807a01ea8c5c8d70d8a23628c4c6a9230f021c19e51858482460e0c881d8a30306440ed517f810e0ce28bec03b00ad45ee008801d037945e635486a722ef016c0965175886a14628b9c435093945c621a852ea2df1aa419b516d8d5245ae12283388eab19bc1c384f108fd1b8e3718754a2a7454c3ac51698cde1a7a8b3c19b033a19a28b2c66b0b861a728b1c0ed059d458608b813a8e8b1fbc3a2515f8ce209ac14d515da216007a8adc03f0381456618b80d522b11d3e3f8874ea2b319ac13682eb0535455e2e58638a2ab19bc22c84f301ae12028a9c7f10e854546337826d01ba0a6a8a7c45108e91f7e3ef8648a29b1c5c3c9c7e90f25452e26182f522931e9c3d6875e8f431fc43d051478cd616fc34e5145813a095a8a1c66b0b961a728a0c1810a6d44fe354830b061a09e4100513d8e2e1d1e3f48746a27718dc34e51398032006c2aa513789ea01bc0bf815aa26b068411f8200a26708f40ff513184760802897c5f309ce0fdc211512d8cda15c435b847ea257113c2395129801a006c1ce5127832a064c88e51258616447402e8193047a0802891c497092202ea870c35f21c1448602f842f06be101a88fc24f0e4a1ce63f58738861f1aa418a830ea23b1aa4187511b8112145288cc435092e144288bc49d0cd216541e0511587761a241dc470b8fa61c2a889c42f22230eec2c7c5870b1e19a2887c31304da0a62886c08d003d442e0ca81970cd14426344842f0775441e21783b8a20b10c420351038d3a1a0c34283c0a20318e432090ff847243f621c8090a1f713b421450f98cae198c24e50f78d061a8287ac4ed085943ce4d68315154143c64d58315153d43be30086bc8d4719ac35150ed8ba21734341869ea1d7026c02b50e987c2015a873c09d04bd439606581af003d438e11c8626a1c3017c21783fea1bf06ec0d9801ea1bb13d435e50db847e080a86cc19903fd176e1f385da8f631fbc3d850d789da1af2263c3e7098d2dd605c812696db2db45ba84a3171d2db625384ad16d9117e22e845f003d43560cc823b03c1434e27d84570981) (ReplayFast.packedGroup 6 0x154400f4bdb8be61af2558c5ef0c81055e2fe86bc82ab055c35d815494870c6447fc60104511cfe342869c8e230a948c946f38c02108a36dc5150a2e118426f464da35e04b2197c7eb0e2104b6330865518261cfc3268bdb059a04b46918d011a2a31ac906833f11e904b68e9812d065e477c5588cea865f04b466b8bdb025a343c609811323aa0aa43538a432372198432a873f059a474c5f088ff07ce23e2096cc130e7e19345ed8a432372198432a82cd23a61b6c8ef832f0d4e1aa402d812d00322f840ec86f304860a9c67485d51a3d0cbe35786ab23be08b43548c6118ba302c62d833f041a26b4197899e8db7304c33086550e7e2f6c16691d3148646e435686ab0db610a43794be18d5a1aac2144bdb9826071c521810517de1cfc0e3816f17b5290e6098113148647540b18ca49487304c0b7873f02ca314a326c64d046a304c02d86a70d52290c096801923ba076c2c89178948719345218d2323be33ac8e98ab18baa32546984a438c9a08d45f0809b1826290c12f86ab19c632543264a3180360e8a326cc1300b61a9c354812d0032193439dc6a50d5228c2326cc130c9a46e4089873f0cc2195416981c70d5a1aac39d91d517de348c66b8c1b020a343c1548d270852481239dc09d2372474c39f8ab10d5a1aac214873b02de31aa558c05b122b08e448b46f399e6245236dccab0de51936609864d194a044c0b191d48c9b304c5f086db0136016c35286a90c9a08cc103825f0d56308431c464d98261cfc330865505a62f8436d864d156233dc355863919a133de04d8c2b148700dc5214cd181361cfc35786ab19f20982558cbe101361aac01c90eb156231661ef86389563016c35386a923963342521c05b0d5e1ab435386a923b51cee48a8ab107ce1cec521464d97c2040c04d86af0c9a198432a8cf7053e316401a82ed18561a7262cc6af0d5a316267bcbe10206026c355803919a2338e615863899a31abc3568261043e31660af91a68e770ab466885d519c51b6e11c8c130e7e198432a82d317c2474c02d86af0d5a1a9c35586a50d521cec67b820708520064095815f02061b6a39dc23918261cfc330865505a62f8404d86af0d561cec62c825719f308bc8e1810a99e70f9c5214cab854e0ab466a4a439486293a62cc23917c2026c357864d0cc21954081829f04be44ec176473b98261cfc330865505a608e48e986ad0d561cec8f284290db731646558d150db60d0447a4c59922a0f9c0b78c5918a631841a082a5149d1cee5f082390e7e040c8f286af0d5a057c39d4be1838e05945f04ce5803a0e8a573cb9b0d962b9a66ec191038132e600883ba993b026c11a825e992b10dc6a04c8980ba436a641c23f0c51320601c80569487290c1938a6c98eb10d40484c4f8d92225261fc0351873170402b4a4981fa0b4a521c6a70d4a1aa45248a4307ce28f2610c09b001e30aa609d197189e3222488c87b06522212379cc59054a318236dccdd054a34520e3c6a50d4e44840e386a70d4a1aa461f805b025a00648d286a70d5230fc02d812d001a006439f86f3038e474c48886db190631d48dc8ccf11aa304c0de827f187217541068c2098731a9c354805b025a02848d3812f223e30e4640802523ed1c0e3e9870298eb474c64e85d519f130fe0e386a9196a071c354916b18e92446354916b038d1bce8d781c78d4e1a940e3920b1222071c8ea8c890d4e1aa402d812d015630fc8d3812f239246dc37387ed0de6058c6528d272372306c63cc40d00cd25ae3188444838f24443538c790e7e469c0b7816512d6314c21a81c698f32444627c16f12d646a46274ab1956231e2641cd0119ca17546854c818d4e1aa402d812d015646dc61c4c7592223202558c5d518b525b60488097013a057a4b5c16f02e631d439f8c94922f10dc048491595624852488c9151906465c48b86db180625b435386a50d5224444b8896b0c1a07942ea8cb892db465c4b6922319e525b690c89150d4e1aac48b863d232e1b6c641863112d9320e90c811302da320c8d48d08922f45b4353843702d605a448b4c658b021f743de4917922e463c63252258b2218e290cc6a9235a465e0b59219122d1dde3f687769a5f017411980908807017c2014c6f84aa024248bc16b02da34ba48ac917122a13e40b48c6e922f24540b586ab0d52489c6989225235e18f48d491970c62046448b5227a2da489648a816b243346a40b48c64a4131a9c352840780be101a4c5c985131618344c951fd846a02426a2c3c9088531be6a28c6ea38b022404782569aa7146c2244d418486482248ac6a70d4a448448a4cf7846647f248ad21902da354c6a0816b1a5e488c67b85d502261a94354898f238a2452911c6a919694886044825e9a631b6c698521f804601a290ec2d301f60b2a90dc6e90e6548660b69219048a05ac697521982da1aa40b583391a5d325e36b8aea9903474c6408c96a42f1ba43c447ef8b22076a3eec7ef0fba1922902c40d11f123ce19388f295631a9c354920506460ca455852158d4e1aa452a8aeb065a2a52909c6e90e7948461ab83b8a41f009c0254ce999d60a9c674520d9a460a9c68a520ba242348a904c6a50b3218a2903c5210891481635386a914f20c9c52147358f561cd2901c2390c511db63f3876ca403064c11651ff8c6e097a8fec0590d4a)) (q (ReplayFast.packedGroup 6 0x13ac23f52ab8d0e171435052a988c2136a953c0ab02494a9622d8754a54708f419d52a188b611fa94fc5ef0d794a761af83baa53717ec2e652998ab61ecc3e45297850e19142b043a58bee19021cdc39b00220e9294ac3590739495e2e29256a5271d3414152918cca15da947c5090a5d4a36175869ea51717142b892898cae1a72943c4e508b61202942c26d22391e463c887b10ab6190c23952838b8e15c2940c68d059949fe22c8482a4fb027493dd1010a5d0d6e33185730ae2011c1ad839ca4f311642405277872615da93ac68d01da0b32939c1f7061d49c62a285e4a4df139c1fb84d8a4db13a4934526b8d1a03b424e52698242136a896c38d2259499e2a4801ea4cb15242a3801ea4c7116c26c52618cae15da637c25318dd497e18a86bca4bb035c240413d818204f292dc7590e2949660fb85e6a4af15142b9525583ee0c22929c1930401177629e85dca4a308f4182833ca49f016404a8090a49b00340de524b8d721aec2114fa189ce137a79cc04100f90a5614a804303853b9e77381691e713b9e7738edd02e23e82773c16f02d605cc7735249809a0f4c7724f3982da05ac79c417f886a124491d84d302fe1442923c6710cda070a922c54b0bc9490e277815ea48300d403e523f8a1e118426c523d8162049291dc4d316e948e605b826d024948de04d90e9807643a263ec6692216007c2a381c485571f8c0c78025236e028c37286e70db2467460b91a3232646ac0f6867f05520aac156854118fa0bd4063875d08a61f023f0c18f0fc148d623084e30a121362919c0ab02820492918c1bf063606fc0e0826f053548be1ab8497181548b6016841100d148ae1e886990b6944962f89124a453049409480b909b11cc610581890e612f86013804c8b2f154c5f045938b26165c33452278aaa19a2911c6b90c71486627986bca42b0d8c1b08668a41b0c6c14c520b89da108a902c7a3098147de11b9144a3cf061c9078725039900be052802ea3b710d41e051d587b60eea8e9c23704ad472e01183c90822472602691ed00cd470e377878d089146e62f985eaa35f125c28b51a98a8a15c28cbc33906760c5c8cb51a78472095a8d2c2a30675465e139911ca31f0c742fd822ea2f3152c2f5516988b21d528b2c6190121454605480f0a28f15ec1dd402f805e0a04061513b86ba0e8289ac4391a1d44ce2be862f0c1d43f612290fca26310d424b83bea24b15142f5511f80ca030c38086f4a22717bc2f5510f8c561732884c41100cd441e011804aa2070e842fe90faa1ef162c1e050e58af6342a86dc087067543661ab839c9a8300741cf4d3187a6013a693d10b0381348e33586bc9a3f11c40624d15a24e06f2687c2450c4d342e1ab83c08fc3083401187e09a13125c0784d0189e21af267cc6e9009933de21b8cf386ae0eea675c3d312d51cbe36f87428457063c105872f0daa1cc2113c22b0d72089a398c73103d133a61ab83db07411e163c28442844700fc04a822319c7053c03d4cd7848a0cea5f7c3db22211fc617783348fbf008c03287df0de91fb6374804e8fd70d5c1d047e9a3ce07a2397c20b03121cba126c24f0daa09323f3c14f02a21af21aec35d06b619a2112c03f044a108403f47e5844a2fba3f1c027041606243f0c1e90e661f7e374804a85a31ccc394919285930b2432d82d085c71a6417147d9a21212723ebc35f22251f5606c90e48fa719ac88147d18d52449239fc66b0e7d1f063f487de8ea71fa43a947b38fd21eca004c7e700111eb63f387c08f3b1f9c3ce471f8fce1c7a380c7e70e011b663f586d88eeb1fac3e847658fd61dd23b0c7650ec11d363b2874c8e371d9438d47a78f5a1e9a3cbc7ad0f2d1e063d687808ee71eb43b947198f5a1c621aac7d906a91f2e3ec87ca8eff1f643bf47b58fb21ed236fc7f10dbd1f1e3f887c68f771fc43dd47638ec61f5a3e2c7630f891e363b1878c8ee31d8c3b847ab8f561f523e1c7ab0f851c8e3d587228f3f1f4c3cf47578fa61d5a36ec7ed0db91dae3f6876a8e3b1fb438e46498fca19223edc7e30c911d9e3f086488dbf1f6c32443558ece0d52004c6df00111b7636e80088db31b640044cd18d064592655c68522d132961899150992b017489a4c6b80ba44c2630c05d2265317633590f687ff017c1ff408380b2020a03fc05900fd15ce3368572853b19c414e429f8ce20a7a200c05f0801101602f84048bcf1a942f3420780ba081a0ffc05d03fd080602e8200840701741014c5b80ba4362102c05d04090c2e354830a8d3b19ac34e44818cde120226dc6a709b517ae35285ea89bb1a9c26e44df8d4e137a26cc6a709b101f602c807c80f7016403d408180b202022b8c66d0ae115e633685788aeb19b42ba45778cda15da243c66f090d120e337848288ff19bc23f44858cde12122f4c6a50bd117b635285ec8bcb1a942f2429b8ce20a6a150c67105410a6633882988d4319ac350469f8cd61a7a188c6a906210c36354830c86131aa41844b7580b62dd2093c05b024d049602d81248257016c09544e18d4e1382326c3e50c991cee02e873a98a71a0c8a34c218ce2443a60dc35f220d2ff601c90ea838f071c5fe4bf9838e2fe25fac1c717e92fce0e38bf297d3071c5f44be5838e2f925eac1c717a9304e1ab8c0b886a0ee25f7c2230d791cbe39781e897c3) (ReplayFast.packedGroup 6 0x10d439a8351020208940a7806104460c0408280230dfe0aac19780a70e3e103437c804d07a615fc790471f80463c747438f49046e04d41e9875a8df31bbc3c686e72382008c033812f026a060c745851b07a6110a053c0230cca0a8c66b8301014e3c4478a8f0d07a618c4206804d0dbb485c22240a78546199c32d849d19ae10d413182d50642029c120819b0df1029e10680230dba3a3c0538e7c8dbb008c09a86dd236d1be61128cd7066a0bbc37c92d8865f0a8c39a814f0dfe0aac333865b01f61274080822500c2088c19d82a319ae10d41a880fb0202098c16a8321048208dc78f8e891e1e3c0c09a832e8557199432d866701f6127466b843506a20404112806104460c0415580fb0cce196c24e82251dca335c7758665086a0d44080806104460c04770802324921034377833b0f1a08dc6758eda8dff053c011865b0cce03ec24e84350e6a0d44151822519ae04040b486ff0e3e103419d823700961b9c37686ef23821b843c68067025e060c28d844307a63ed47c9471f82d2008c3328cd7086a0d44112806104460c047d58fa907a6013437686ef0dc21e3438f833a8eb7095c10491f08e3f08dc7c28f8e8dff0a8c08086670cb603ec24e8735029e05a43328cd7086a0d44112806104460c0415546dda3da0192155ccd71f4e3e1c7d7833b0baa090411b8f7b0fc23e42111c50905560cdc18b8182829f053c0b482228c9300c468f435180ba08f40484301a242438417bc5f30bcd08ae1e9804c8447053c333865b01f6127439a8101020a088c12091a48447313417b83010546089466b8223055608ac11b91a4855714240c184e902b9088e13c827b05ee0c04177822519ae10d43298661091201649278351046e088c6be802100821d6c32482ab0d7919266b58d951b42364c6cd8d910146063c238820b03ce1ccc380871f0f3a002406281ad025e0dac0c1851b09650aae21a84890556383c28d817d0c92012c37286eb0dde305c3cf878d0dba063c0f38209041602047b48f6f1ed6102467546dd9d2a3e247c183cd08e212ca324cf711efe3de47b385d50fc50aae02c86ff1c1a14242e98183025e0aac74980a30c910aae4e282ab0dba3e0a4e2ce950fc63a4236ec04b0dce468c05182ab0db91d6e02c8f811b2e3dcc74b8f931f1a063c05183cd009a1b9460b86d903da0d3c2e98e0d1f1d1bfe20e90e08dbb03142388f888c9300947be8f770a830f342388541009908ae7108e231bde35647188e1f1c560aaa112c303066d053e15186670cb603ec24e84350202053c112822b1c2215fe11b833a8a831bfc0624223844600fc32986610cce196c8858059066e09ec6be422b81f6041432d8667093a10d492782371b0600941518cd71e4e08f478582411dfe098c16a8321066e0c0c76d80a504550d462968151030508ae0c7804b0dca467436c91ab069a15042bd867f0afa0eec1588f250ea20f6c3ee83511e3508967408ded046e493a0a7c2a30cce196c07d849d19ae1cd421a8101020a194c131866105aa0c8419d8241047a08ac73e8ded1cfe35a4747814f03060cdc29682f7060608920a7c2a319ae3a3c21a865304c6198416a83210286053c0a882259cee029c11286bc814f012c05386e6844b009c0148e7b044a3a12053c18f00961b948ce91ab0af619fc2bf857d05623a343a887dd014e1b741a6835107760f6c742422b85461cd4115833686a702dc8bb432f804a46dc0c786e50dce305c8ce91a3235619fc15887510dc61d143ad832f0fc607b48e780c3014a0bd2197c5d30a7e448419785d51dd6192405283530db10cbe7708f490c92029423680c48457335c13c827b06060bdc18082ef0cb6199c07d849d086a0404082833b011609046ab822b1e2a360476c80a5138a46dc0c185150dca04bc25e832f02352716788851b1e1e0f4c31891c3236d08ae333865b093a35f44e2822a9afb10d43298661003e0d7c707817d0a5a01ec877807c845700fc70d87330dd246dc6bf822b1af9386e0f692cd031e3be24e2c65b0cce127421a86530cc2174c7068e0f02fa14b435e8481138a01f40408021008200fc1048e1b1b0e3bf40c492d6938b108430085f900f6008401f89c51c3717546c68f091dd63d148db818f014a0d3c36e86e6938b3d2c7a48efd1e8e3cfc105863108e22712707c18302a21b6a706c43506be4484200801f0a1201d40c14d579aae386c7078e0d236e063c3728c1703da174c2ea8e1522421324284815d03051cd615190da8df300ac10692db03d61ccc39a86e90df2012c03281351af54b6e10685d322424b6c6c685d51b0d4b6e015804b0dce470490f8065081a04d477052d99d1639fc7448d6907a60834011804d0dca305c0f3818f03b239f2715c5d30baa448471552d7a36e486c0f352d5841a063c0f34f858c6233ac1278409081a08348708f849f6b3ed47c48631041a093a969c047003d4b462a692cf8d1619a2966c189041607a2965c08f0112076c0078056a59318c412852c7816203c2962c435077d4a76217929ca58709ac18d829a98c30c1463042e78d0e0b9c34f4261812e01fa12cc261010e0962960c4f500f2057a95fc8ed11de16b447452bd846e0cf295dc2eb05354ae627585369e0b408c1538f04a56f14ec2ae52b5889e127c23a52b389de14c2958c0d505354abe27586bca55b))) (q (q (ReplayFast.packedGroup 6 0x64c0e0531988b6136a98bc66906ba4c562a7801ea6270d3c20583e8a623162c7c64c6b833231aa987c43109aa1452877c31921dd4c362f9855107ea1792985c84b10ae069c426530984ae17ec12f5307a60e2b642518af4a60f127c2538adca60b07dc1145303846a076a980c04100f54bfe0a1807ca5fb050c09352fb88a211ca97cc15f024d4bde26a8126a5eb06f42bb4e2f826e04c471752f3a50e0e72978c4e708514bbe1108256a5db04dc03352eb8d1a0b4a974c5710cc61212973c5430ae14b960c381cca5c70c5c09352e18f321d3414452df820214d25fac1010a6d19363268bf49acb376c2078d64a5bb150c2b951a58ce2469296dd19d039d363e27892789adb0fdc2f24d5b8c0201e4216428b85160bb26accd591ada35540998d6a9ab335646ad81351b1d356609b81311ab1158e0d38562a5b317e42f78400a5af10241d152c38bee15c2960c029009a0ddc3b586e6a53314ec2ad52958bfe1af2949c68705d21a7a948d213049d49263b58374a3db1a1c34f51d5863a4b028dbc3130d79469618d90dca2f3084c12b514d89d21af2881c81323a143be2ff81b725220a62413c6b5104d3f26331866703453ed618a830a9f5f13a40af4fab830e073a7d4c4f308fd3e9e2218cf999f21e227c9c011002e007422f84829f23102c1f483750edb1db43bc4f8fa21a0eea7c6c43707753e262a585ec9f0f022404386289f0b10647c1c35907fd134e26991768ef70fac30787ab0ef53e0603d807f1eff0c5c86e4f7d89aa43827bdc0b5092603c27bcc4e707de48fa7bbc09300ad3dce0a392a68bbf10cc2ef836708013dc63e587a49edf076c00a80909ecf018c7704f4b88b23d2634686689e2b173434e4f1186e23c3629e855a9e130b949614f0387ee10aa70bc5431c2d3bfe2b98571008e4a5277ec54503e2179a77cc53d2532175a068c27101a20a7a775c31d0c0201e41164ee586fe0e4400f4ee1827e453423b4a31801a28c276dc04101053b6602f805d22f13aae80a901f0baa40a2754d2930f713a6634185c30d413a4e02c805d0bfe06dc1174e8da07e398c10690589d0f017c02c80170016440c2124e178b7a15c2709ce871c2e102c7094e87881a103c7a04e858fb639fe3cb84729cfb17dc35e4e7b89ea10a273bc5eb0bda17bc3134e538c2e18ea720cea91d3204cc6fd4e3d82ea04ea71bce7b0e95389e3da87489c3f09941424e1189d649e2707cea5026637ca6cec20f0416394a6cace41041a3fba5f7c05f00b210a2423c53d0ab920f6335845924f21a1493f86ad17de1a723f9c05f00b613943f9481b850a204e3a687988fe7116c26f4675903619d441e801301e2022c19a8e1110261fca417c5c50d3920ae2c28668905320b43658848902703ec07b8812904f491c11748218bf608b240fc7b50ab519d633a881b904220bc40f83271035200636686c5108d19d673b883d1c7a022c19a8801107a208400980f1010a017c02c8675105248d42728183102603dc4138d9d05b62052413c05b1f3e3e5416d8e1e9027016402d87539b2a383a33ac67504d2038c08b82f50eba1d4c3c982b105b6204c41384eb1cfd209e02c805b1c4e02140c1882b1ebe04dc74d80dd1cfa209a400c01301e238b440088289c1b3b1409a8e689b2b383475581351c6d20a636888289003004c0788d9524f220f441088011cff39fc417c323065a20ba73fce3d022e09a417a875f0f4e1b444138451098614144174e0f9c1e3d7a73ec05900b6114425684751eca04dc7174d9581160cf46ca4e7b8f2e11d26cac0f301ee20f46ca8e778da2206a6cacd951c7b1b443fa4d959b2a2052718cf9f1fa604cc7344e2d80be016c715c46109bd388e011804d1c4347b490f483d9c3620f270fc827095a20aa70dc6d1102b1b144174813902a206c16e8812902b0b6c16c8814907b004c0788e1b01f605f46cb882d0dae20f270dc01301e2016402d815501ee38466cb8806904b04dc0988e2c904320944104e0f9d3604dc7134e0d826204cc6fe4da38da220826d0c1351c79209636588249b2f1a1434f4d9580b20b6c6cb8d951b3b39640998fc89b2f016c7ca8d9586460ca44124d93847606640ed4d8d846a46026c3c04100fd251e4aa894706de24da6c1c19f034219a26c0c6690342447236cc1870db135fe1ab91d49afb061c0d54d7b812e085c03f4d69860a04926abc09d0121347e21b83be989b08cc6264c79a09208cc8324c4d84262d060c981fe967b398c0158ebe938b16c42d68b408fd3169c2d585a316791f8e31f87e18fc21f8c36386cb16111f8e5e986d516191f86366875b8d8a1b44585436388c612541b186688e6b118493447318a7a158238fc3510122016c88e46ff881a102c6ff46f98bda17cc1ff43ed812a380a155c5d50e6108960118c78844712fc1f4414f87a60f247a140a78cca196c33382a3020a040407d849d086a1cd466b822506a2053c03082230602029c1558d9d1ad636546d1802b0baa0fb419d8241046e364c6cb818f041a1fa403443ed881a367a155c105020203ec333865b093a1cd41518cd7044a053c03082230cca10d41a88301014e05a4155432f831e07a2155c43506a2361c6b48d8d1b0235ec01581351b1204662ea840d00ce1bc460b876507d60fb4003811903d9029e332865b0cce03ec151849d19ae) (ReplayFast.packedGroup 6 0x170431c53cd84ca0b5c1414ea9834e14ec13282d71d52158209ec37300c604f245cc03f0105223e45c86cb111d4d2e43886cb10c14d06274831726811e0e4ed86c9139d1df62e28638882b14bc576413d818210543be87830f261c6c23b813d089a044c26d534993821b2c4d152f5803a004497a533d811e02249ec52698a7e18342eb513fa79a175a1fcd34926964cf4635805f24d20c5c090815b011e0fe488684db02ba44fc0cf865901e604049f753f389b64fc632886bca7df0b3c19d53eda61638ba9f5c265050d28a65ad86c916d1287e51486c9143d4fa6119937ca7b3095c9ca53498032006c9a452f586ce0d6497a53bf8aee15cc2e3839ca71300fc03e47cd862a1aa49df93890f9a4f8c69184cf061a447413993d906754f9e06093e5a7ae4e6e368939aa7c74f749f0c99527bf1b2c49853dd8da21b1449953db8f6e1ee43a6879727a60a1a9b8c2dd26e14f66043808f04a61004116801100f94f4e3238476a79b18149e4c59f0c714e9e3cb84788f9b1f349ae866b279a4e3a3e6d3bf27120c5435493c90cd6348c9e684cd099e4f4c58381e307ca4e2c57685dd0f921f343c9878126ee4e9c45986cb11194e9e62980c107ca078c57685dd0f921d1c0f993d9274e249c9c3c6cb270e29fa9d3c1ef04e64e9a9ecc3670aa94dde36b86c9112a2b54060837327b12c1658286cf26ed4f6623c852508254f269e48baea7af22fc3658892a7ab2b4c3658b68a7a71714320821327a315cc2ef8638a79f150c2dc8572a79b138c92f53cb88d2048c26d53c989c614ba9e3c43b082544ae1b9912aa5a31aa413992d0a68f0d7c9a3538989d204849c453bf862a1aa427393bea1a72bac8698ae4a78b091431e525f8d52497a9e1c5ab12f5227e2d685b1113d4f0600d8406a77f1af433593bd8a5e2eba9b5d36b0d961b14574536b95d61b445d0535da6ba1b2c9b5535d95be1b445c54bb3a6da4d72579caf30daa1b4436b8bb295e74ef436786cd15e54ef658486d315e94eee276852e975f2ebc9dcc6cf0da21b1457b4baf975e1b2c36b8bb6975f2c343648af4960b2c1436b8baea76f4edc3689330a76f28dc3658a02a76b08cc10353b38032006c103808f080d4ec600881c2a75f13b469153ad86ce0d642b8536784664d9a9d5c1a1032615ca9d4c0b1024d4b9e2dd92e6a1a313f486853a78cd61aa43348fb50d0e0cea9d2c74705114e8e49782d71211415e16b890c9f8b414c7e2852120ad2eae304860d17554e86304860d14592c5e25384b1162d4e7e00f827b273b1194334539b8d8a22529ccc64b0d794e5e2c48c82a72b10cc31e53938cd61f825d3d323021d2bb657686cb0dae2e9a576cafd0d922bb29c8c6cb0da22afa9b4d35517134da43658a2495b72e2456f86c715b52e2636586d517114e3e9c786cb0dae2de29c7cad90d922b7a9bad38f0daa1b5c9ba538fa71e1b243638af2a71f2c2c3698af6a71b2b943648ae0a7174da451286cb13f9288636a86d71441478e4fe86d314012f3e2ce85c307712ec65d886cb179d2ec68f18b02960f2c1c3658bb0960f2c1c578538989b61944353925ea70f0b5c70f5385808e10b2583c6c9160d4e0e16c8e1ea7030e5c9bfc1b90aed22ee45d80c1170d28d651a86c70daa281251aca350d9628029bec23f0c794dee1cb842ca6f32ad43658a96974b2e9c3638ba4a6ef1b445785375976a1b2c5795373895612b4450537185b229729b7d13d05114b86970847882f305e409d536d8dae2b7c9b5c6c515b94da636b86c914094d9e11f863aa6cb066411d8206a6c71b4c36486d716152c9e25584ad093e2c9a9b0c2ed02154d7e2dc8628a6bb2ddc3628b78a6b34d6428e852719614d6e256849f14314d6665785211a954d5e25584ad14194d5650193318d8a28127c0c6a91f013e460189330904f1ac44134d9d869e3e426cacd9d1b294d4e04e8182a483016492053058bea4c12743c4ed1d0d3c0e2738f029e9719bc7a552b382fa4aca6bec0271af927162d189c4a6a308dc6ab534f8bf219028f8c02323e14d162749344a657066c995531d808e4c72958c31b25614bb601592ec9ab713d46ad4efd8bea3bf239ac4e90e69495e2fb9256987f024c61f4c2b813630aa99ac26d266949c62f892709d270c647494f0981aa3c227bbc0351eed32562f08c9498b708ec62d533da67a4d2c03f534d840208fc119863ea4d3100c200801d06ca49a4102534b801e00449a4c201011e10029a3c42f08014d1609084dca6871ae435b93418242136c333911ca67f1adc297533d810e0224100801d08014cee21c9339847e024299bc6590d394cd61898308a66708d40ef533188e2031a997c019001a070a996c0190d520c441849167062e118409352ef846a025c9774ce3812a338a995c2b503b94ca60c881dca64f15142f885728df31be42f3532584da0c4c1855323a2a204420e9c18f03a54c7e02180e09ecb423c84d85d5207d38be1b987309c1b38347cf4da19c5e36847b24bbb89d6120258dc09d0a6916be2d7931e94171a3434583bc8b5316bc2d485b31775226e5058b1b0182226a990c93d263f16cc4bf493586e60dc449a4b3b8b4216bc2d68b428fd32cfc3f48b3aa2eb12448ba44d38172134a920c09321f921a61e985270891219e049924090cb2194434837310cd4c76109856f2637)) (q (ReplayFast.packedGroup 6 0x1144261540982b2057404a807ea5d703b49755407801e00741ce540581da2c5a9bdca150fa215ca967c66d0a864b3a853c5490a8e429a9abc3830aed2de646d82db11b92c864fe82db13c92b6627a85fd00ea4dea560cb7909622c8253eca7d095629a250ac6650a92434a506cac115b1281e5038a0d144612ac50a4a07a80a4d5c2588a06a80b28242578a12958312c45604a6f94de12bc5335403a7fe500648582d712614ffe16e82d911e94fce16e8920a78f0b744bb535f8862145a59bd35f278d2c9e02d93ee962f2cdc5938b1727e54ff69ec8308a7f7068c0fc8090966f4ff49fd8b36a7fb2dac5bb84a916314fee25184af16494fe602d801521a52cde59b84a117214fce5b784a5163d4fbe185830d00ba4f629f6c05b00ba0c32853c31727b2007c08e90d29fab4fb485385271fa94fb628f851d1fa142ae7e990a50a4242aa9ecc27904f6007a9e4c05b00b205729e3ca7d05ae2bd29dec233040139f63368e7ca74f19b435482790a9219a29d2c4f3062e19b435486bd0bee4dd29cdcb69169a0f9c9e353878b763172955c4f325554e0e2fb8d228fb715c43ed8578a6ef116423f535f85b20b7452b53438b3a4d0621b83b8a67f19b42fe888ea62f1aa400f8279262d4bd61ac8404a56b00f403d52ab81ae121a950c5fb24bd3c468909347027a3c4422d84e509b619bc35485f90d7a0bf49e5805f25421a0c23f8395262d4a8609e845b0eaa4a72933c4e525412bbe365926915dd480e0d388cca3f30e4c23f513f97321b245d050f3807a025c03d50d3a23a0c2c11e82009eff1e848694f11827a2ebc73fc4eb0a5d38be3328308992f0b744994bc38dae22c25dfc5f70a8616e42b84ba38d1219a229cc5390e612d96139833306111216272845b008e010c2424afb8bee4bd23bec5f70ef9276e13983109393272478649d5889e272e1b88f11139339fc3db49b78d7613bc093911c8dbf17dc36f49ab834e23124d3c6cf0da2128c57048b3992e2e6a447c6a91efd21c65a686c9166d1e0e5e186cb15f51e0602383a08dbf4bd499e84068cf3025403d44758d0a19a209ec13d224110562198638827b11d409e933f271d04f623a85f90bf60f9436f8415111e17e435b89ff0cf21e0409e8b650d962b423c0c5f7177e1b2499f8ba28cf317ec4d3441588ea17ec2fc86df07ca19e43c18871082a069c1b98e2f10d61edc3c0879711661b2c364933f111922ce2fc933f26ee22ca468c5cb0d45206e40d8478882b11d42fb86b7082921c623a88710d961b242fc933f159d21c62fc933f16ba1b5c56a486b81824f6c39847c98da22b523d9d3a70f6d1e0e23a85fb0bf21b7c33c87830f661b1436585fb18a626aa3d9c4750cf217ec2fc86df0f0626b42fd86d118a6276a3c1c5f70bf60f944e489b70f0621ac3d988708f0717ec35b83e50182275436286c90f061f243d787c724d214bc4e547c986e614f42fd855b0b3e43cc3e4926911a143ce3a3879308ee191c35182d505091e0e297878293ab17ec4d685fb0d6e1b5c9c149b78bf217ec4e086c9267e26da4e4c5f70bf62754364933f13911f3600791dc8f6749a43e487b327d91b7e35b83f9268519e623a933f27151776132867f0dbd15762bc8573072e499a23ac475268e139c297938e8507099414145399c4e0a2223ad34709ce0fbc3e6855d08ea17749cd8c4f0a6614e433c93d69c6f47e43204c7da40619022eec31709ce0fbc090934109b6199c18585dd06a11f6e33287d088eb4d1c273852f08e919e62e2877d234e190229cc087013a19049af863c88eb017c35487cd268e139c9e5855d18fa19b41f983e527162ebc58386bd0182171471b87db0d9211d4230868525521a8417e82d50cd215242a1801f15de0e5c93485790f9206949d244758d922b145d785c5271a38f422786790942295c23a82650f1e1e6436f874d0a711f6e71b8baf0b8a4e2c060873f15ee2ebc2e2938d1c7a113c95a8a630f321e5c13286810e9a1f6c29cc2870a7206942b94e37975e17149c5873f0d961b5c59c80c1172638f422784a11c6e4e1a71ec2e9255520be342882e98fb0e242e385710cca19b41c485c7085a15c42bc86630cae00fc63e455da68e139c2ae8e3d0a5e313e8798c4f111943ce36586d7116538f6354831702424fca2eec06f02f6056a2aed3470aba177234ac7191c791776273852f160d15763e6934727de139c1f285dd0d2a157489f90f3034e14bc06083e5277a4f64143826514c61b2452b53bd89ce4ef289fc6cb0dae4e0c0d3852f0dae1b2c29e80c1175e4e1c3a487b50f961cc42eb83710c0a455c59c455d8a7a03041f293c921e6069c9de868727f61d243da87cb227e15729ecc53d0e921f2c2eb86050f6a1cc41b893f90d9249a457793d915894fee14482d50d3d4fe657b853d0e921d2c3da87970aba4ad42cf873f271943ce35482ef1356348c87986c90a5e26929e4c6cb0dae14bc4bc53838a5e274234ac4e70829177606083e50da21b1457e853d0bba26b40d393830c0a175c34a87c8a70714f406093830e921ed49e4855ca7074e0c48645dd8a7a1b14368869109ce0fbc4d681a70bba1a563a387b305121a542ae45dd84e614f402f83e50e2e1f242ee85d703c618145d785330c7a05d49a8813b02260c429fbc5bf0d414fd617486a0a7df139c297938aa7b3) (q (ReplayFast.packedGroup 6 0xc6c067545f81da50bc940945d8482076aa2dc143028a0442a2cc2450c51515e21a83baa8ab0b4c1764abf957e0c8c54554538a8a17dc93885eb03265102a28c26b1e91513e1fe9270a89b0b6c4864a699f1a18fa533cf71175d29965328a67095a29a2067d0df2876033aa0ac68b286e19a252ed41514b9033e067829a94770c9c51d544b804a01323bdc5d50ef5512648e82dd11bd50ce486891b064624ca479d43311e623d2a23c5f7040a510493853f3a7e6238a551c4b11545511682f9009041641129cec68d2739510e2b98665053151062f5861b03fd50fe067801ea87b15142f591fb0ae550ee1378271003d50de13a9436a8733e1c31e50dda1ba179aa1bc277003d50d6314863ea8670ca4196890ea863090c0ed516da2da04b27d9d04b215a0bc47d94a9f85ba239252eca9f065a2982068c0d1053e09bc00f4a5b94ba183452d53c7a78e239a64bc8f1192e2652a14c68d08ca09dc33454278d92249a560d429284e2b02a17c68d22c550b603c8e7aa85703b41644af581aa0a82520c3270652290253eca7d14e12b2e2568a3e941b28345658add09562bd2506ca0d095e12b45625429969a2e2c2558bb6a84f12bc2568b389f9741e482a83431f95509619f83411f8d508e548832d14a1505619483271495502657484fd15e94fe605680af0cd14fd62fa86a50d794f360bd8090a74b1a1c9fa505791e2415c49950dd863a151433685f50d4a17ac21993a50ae20d6486e914d07fd437618e85f50d4a43729d2c5f5063a4f34114863727494f369e685f50ade4fe49738baea7f34f342a285f50bd610cc9fc8627280317145d753f9a79a186c9ba53c7a78e249a9fbc46909b54e9618e822f045201b411c825e9387270c9d253cd8cda17d418e86a516f14e96a0088ee96f313bc35e49c3a7fe2de24d8c23304b526be4d784af094626c24d7c9c3095226ba4ecc9d90d961b1c4d449d993b21b544d6538d8d1216729c1c12109bd4c5610887dea60f13bc29b52fb8d9628da936c1a711ad48161ab83bca2b716945e351378b6216b44a04ae786e62b9a807cb4b0d962b22805cb4d0d962b2a7bfc3d517c53dc627791d69b031ddc3c34b9b811214625c9c31727f2034c090913701220fbc285934495cf0dc458a4ae189e612022ebc19322b513162eb8f710989289634486690a9b153498a49758bf20e1c211488fa60e2b823e0c01d0381191e32384c28e6b2ba416b8a768e5f4c2431f467b84ca19ec3e040d381a62eba301c5f9085914f63d0940a8a73168c4ba450f8bf2223a263c68327ed104e409847687f3069c46c40d3898e2bb426384130e6a45641fc80d3160e4dd4573938b227e480c28784f30a71143e68a9375160e4e3c1cd845106e60f9c39887af0f42130427c8f1106e60f9c0df900a87f3456439a84130cd6131c18b86a90a1e13cc35e860307f22c1c68a8ae70a264e2c1f38f11037e14f4340c6cb12f114f65708af71356140c807450fa2b21cd420983f9160e4e3c68a8ae708a20f9c949853d27162b9c28786cb15c2295c28186808a1f143c57b44138cd6131c18b86a90d921b5c20984f30d7a1cbc30183f915d62b5458389ad07ce456450281a7144a14e665582d50a71289636486d7135a28140d38aeb271a144c27d8f11037e403a397c41309e60c5c354872e88271b5c3648735271e28948ac8aeb15aa28145839375135a104c1b983e70a7a069c5668561227e3dfc3d74a2587f21cd618b86a909ea1cbe863937487f3034c1fc4681a4da4812287cb9b13a214f453f8b93144a069c13284570d021cbc9e640d38e6a048428784e90d521b6c18b866b08c204843428d8109d238b49a384e902420c5c1f980d327b12eae5d59415176949b613286810f8144fe34291428a734ddc93c8369017a14e25c6c4fd09fe2e32863c5f91a45176629e85d887f313a40908317218e196433390d3223a003c635940907f2145ca0b808905d201fc16780f302b536063548d8121a50fe6274812107f21372863c4e9024249b4853d35f09bd034e069807502b92bbe9e68e27108d28561b892fb28151f6e0d382828f4b48541e044c7898e2eba36fc49d086a1452263c6df267e4e9418b86a9160e4dd49c7938309d22b9c2288d1507ce131c8ac93750b8a17dc18b8a150fb5131e08984c70f4a1f2c6298aef12f1345656786cb16b922ce1b690b7216a1034735477f85ae249a36fd3a5271e1dfc99f8d15175e1b5c3648b0726ea22cc56a86df07ce104c56691f5271a144c24f84fb218d28a62b8804703791dfe9d2877f22b22eca3bfd4230da61b3c364933f22b228a45e9913f214e1dfaa11c31704da04843e880d5053d507604485169a2b0c5c09084e91a2a505c333934709bd4dee23190dea3eb172439f50a78b8e0c5c13693f9283a429c2fb937b250647d42b954218862100a8fac11d23e9507e2318668a83b037c0dd829ea5f71e8c3c992faa8373b942b8541984ae1902a0bd11d25460c2a68acbaf05d247b45d747db8fb634542b9526987ce49a2a0ac6071759504e466824b124d50462188400a50717dc941537b8b8e17dc9bd87db04f209ec772540f83264ef2a06c5430ae94e6e2fb93ce960b17dc2bc477f88a21b243678b05169a12ac1b6939b0efe11ca68ac0471a29104e22883e709560db421d847308261dfe3bf8794a817) (ReplayFast.packedGroup 6 0x127293dc03b0fd525b6336866f0fd5258e359853692c319ac5d749558c761f8242cc4370c71201635986b110ad16b6a4286388a73167c359866d0cd61ac429c952112ca20144b084ad0b5a257c4b1914124f5215e320927d0a6d14e64aa896d095e12b429c89550cda19c446f8857018223a41d785a311d5215e33688570b460ebc42c48df91be030442945398d66475c336893b12e60ebc29c496d92aa167c05e866d0cd619c4477897f01822174a9285a1130e16944a183ab0cd6201c3588e370d6225b432055258cd6255433888ef0182217405e83af128612ac4bb817d2a4925b635986b512d9549635986b50cd619c40af8f7702220424a91c0ed05d9255e1cd8bf092ab19b4335866f12aa256c2d885a3126e0ebc4ab55218cde25428a0c6b3228113161f384c4aa3f17d42a585e6aa3b07dc0fe81c0aa37409c79782ad20f90d961b284d1080d54669fc801eaa2f07cc1874d41801e3502a8ac5ff0ae5544e1e49064a3f313c48fc547ba8f6007aa42c43929094d161fb9344aa231184537550f8cda1f9c21085ff1b0d54363198250aa17007400a800f062e4ff2a84c66f0d4e139435e550789c613bc093476d8d6e1aec1164377869e0fac3b68376a8ef00d4a3b5505a1ba0d64096550381ee49e2a7dce1109d640de022847e85e70cb413482f29ebb152c81b497ba9f625ec09a8f5caa031b5c224424d84221ca439e824ca9ff17f42bc40af815602bc26d54fd8c2e4912a7dc13712f553e612081d8a693083c2079348a4db08fc1034f6189e2121a758c36f0ab538e671c8c7b026e303271cc1350262303a714ce29026a04c471c4e299c5204dc7b04ead8022015a71ace051d4204cc7584e259d3a04cc756497b9c6a04c471245a192f625fc4c885a1130d26164bf926d11dd25ee4c2897d0b4e25ea4c2c5a30b5a2612032c02300c90a568858294a9ef360c0ff54f5886213547c15229860a48a2a79c4311f0553c625e8126a9df1b144b354ed82ca3b72a75c023009953a605a80f0a9cb0034a7254e784d20bd2a72c01b073d538e00e801b04fa0d72a70c7710df5537e01c81c3037a42ae2ff85709fab3f5485554dd8a8616ec2b954db833208ec0ec54d9885e0d7c1e0436786ce137c26d857529af0d64a0854a78be2529aa6ac6b90c81534e1fb8fa0a9a3090c0ef49f58a1614ba4f0c9f5149e0b744f049f585b60b644fa54cf8182387aa66c0ed021d3396948804c838b011c67281c4a9971a1435054c9a876007c065829aa9770c4c14f507385ca09ac83994baa98f037424143678cc6136c26f83672821531621883fea987199c32d849ca9834e5430c85e4a97f0ff426c54bd808e2a92a5dc2e528bd45268a484c2a9734fbc058801ea96f12fc7ba54b58bf2180412c54b3828a049a3fec05d00b2089c3fe54b18b2235fa3d2d32b07821e9400e82bd03b952be1549192a95b017411d8090a957080c0ff81a10bc952a605892f68a8300942a054a78a8a179a98cc4e5263152961569078a9470c8c39c54a18bc61002a4fc38d2505527627284d8a937078c2ec5255862a4952a4cd25903ee38ba92cc5f524b1525e1c69266a92b1664a1854938386070418c826b05ca0a6a81bc5ef206d2bd618d8af4a8df13b429b538389d24e0a92ec4f324b925d62788974a70318049c052778bfa49da982c31526093c0e2f98f0297d3138c5f453f789d24fda996c5ff28dd4936189924ca22f485488b442784f24cb2212c4270d6e1092a48c3c9291f00a4026548da072034aa45c0c123a1522618c86bca90f01141ce54858472355a63ecc7d0c71520e9e7825aa903016402f842aa8ff016c02f84dea8fb515c24e547ba86e4e72a39d47314c60b6450249e393c627ec16c8a5493c70b7416d89e2a8f3196432d80ba964f0c5c02d805d0116465c5934a3795162c3416b8a36a8ef024c03f54758a8e0e142b85425a84a417c1a38fd296432cdc590547385b60b744f454718cca195c1664feb88a211da560c5f70a8a3bfc7f54a7d941a1b2c56044b1896229f2a37c549036215ca9d5d3ab040d519e30b861f040d2afe55f8b0ca83f007c08e93eea17f1a34a0f41bb845e08c41298206819f06ec0675073832250ba81dc61b279e18f25f4c50925512f568038e63041e40fa46acbe911aa2f5281cc6a9062e2de281bc6170bcd3faea2994669fcf016c02e911c9fcb42fc84f4e4ba06e3f941088e4a9c9b41cc84386c3211536566ca90391c9a08447f34aa580be2a9272ac31b01aa05ec0af4e4f8d4e51ba722ce45207639541078ff69c8b391410582111c9d3916722820d1fd526661948327133151bea1b8f48a8db02140458256a17f42fc36190c2a8d70c8c4f4538da71a306a9fbc11f27ed3d262308f48a87b4e341dc49d78d7a275c0ad53cf846608e42f350558a8a17dc9e78617189a179a730d0051cc2084482a51998a8a466272cd04f1cb208447ff51998ae650f4729c0470ae12f962fb85b91ca523568cc88d5041a2f92884c02d221151a60c98204945319940ca8a28a49b09b414d4aa980324932552c359003d2a8e5518aa5095e2aa2551c4ad1545519e93885f70a8a5104007801d277d51962fb8638a8c7025ca1c5461847a081aa28c5d503d14376904812c94df0d941ff4a658a8a4372258ca6f096229929bdc66d28a219b49ce937a819f))))) (q (q (q (ReplayFast.packedGroup 6 0x5576a948538aaab54a4aae4917801a55546158916aa5319acaaf9529094625daaafc66b0cde127c253895aaabb14e46228c310a4e257aaadc5990c71556633586711a8634649ac93c6aaaf123429c491784a617ec12a86390026245aaaad5552aa603a45ec801304a617ecaab8639290a05c45ff5557aaa603a45ec80130032192c32995570b82076c16982cf26a204045fd8bd7086a14e42468bfeaaaf554c336866b0b9e03a400986b30c96194c335866f0b220b4c9a883b7086a2fec2978b16aaab554c0748bd902c62f7a5eec16917b9554e335867105da270c5f5555188620242aa7d1e9088932a620681371951237e46f8936aa9b19b435a866f045e209c3c0554b9b2636341175547aa8e20a412a82530bf6245c31c5547aa8e351a413c01d0022209aaa3d547078e0f146a655478786551c7bb95491a720f545f85549808225b2aa3c5fb0c720f0c359866d0d6a19bc12a954707365514214822f086634baaa3cd3907a234daaa2c6b30cda19bc1cd804708520d641d05543885a30749a3921f081a34caaa0c4cb025128a651481beaa7f0c9c1948a44aa7b2b94a9dc6d70d9224caa9cc0b702492b96340892694770ca451d4aaf94e62ab41918ade94eb2abc53a832315c926ae46e89ab125154de3658928a297045c8a55535aa6a2b3436b8b38aa6b1b2c3648ac4aa6717bc31c8617258a125434e54f3813645f270dc417099253ca414ce1b105154b622c8ba2aa47017c02e9112a90302340458628a8ab017c02e805b061a0c4435d866709bd38d62fe94549b43368471a545589e20e4ca40518f871a4dda7c4c05900ba463a7adc00b002a070a759c20f041a3aca414c08d002e167c3e988289d23017c02e8f889043016402e88209c1f383c7484ea59c663d6c09a8ea4a7ff17f45f74d6180ba016c139830e9abf022c042825e9abb357c9ff8d5d041635829ffc20d041e36b29e4cdf30ab237fa9bfc51709c6137a9b9c08b010a18fc9b6d3090c7139de046808b00be017473b52858d061a726dbc05d00b60c541864dab80ba016c18992849abf357c6d582111b6d1896046808b0c4a314c314455d8bfa15729adc6bb0d720e242e3842d0af246fc9a75331a53a10a293bc01d003609f293ac5fd0ae1480e2fd8d22a2c7006c23381251f4132ce11b8090993f0c545b581f327f92dae00f812327dd2c3e2a2801b03ee09ec92c9125061e10cc09183fe95f3017402f9124873317fc1cc937e95c707dc18a9305159308bc4fcc09700f922b62a481b124ed1fd6610924d0086547238fc52f0d6e18e20bdc71f0fea0b740bd80bd115a248a3fac17b017a19ac3fa8ae3115b0b543358671138603b408547f58e3e0a0429c8cc70fea05ec38f89f9017a1acc35a80c1142222b40af4a118cd62172456c66d0ce22c3a3fac17b0a721fd238fc17b12c61c7a3facd05068e32ba38fc66b0ce24da20bdc7f502f602f438f866b0ce206049b4417b915a05ec4fcc66b0cde256a456c0c10cd625840be93e48feb05ec33588ac82f705ec3688671266105ee4fc82d5017a19ac358867105ba1b340bd892f0c8228644e180ed16d505ee36682dd13f219b4358817b0b3e190457c85b1159105ee16e866f12420b749ff8a11017a0b7406087f505aa192c329916324ea09040bd8c9e8feb1acc35a93c90fe905ee0bd8850993f27e429c86b1012210dc31e8d4d176719b433585d0972303044274b6b87be043254fc37311c122b6456817d16d528463628ae493f319ac50889f91433259416e892293f319ac3388a19153e27e2508c09d017a1c7e33586710ca60b544e192750e3e284416a866b0ce2270c0c180ed01320432508c2d50d66192c32986b50cd619c432893c902f6270c93a916324d6090463a4a078cd619bc3388a0714212dae5d98b908a7314e44b04a178c96194c335867126a247f4a2a45398a7219ac337935c8a73285c29c817d0cd64f9a50bc6710cd64eda503d35b142d14e605e8539022219ac3388a0705d925ce9018972940f02f429c810901da281c3358b6b095a2ece36b8ae296d702f429c810901da281c35985370cd6269c5c84b0f843e06fa503c0bd0a720424335811112c6281c337936c940f19ac33786712a462daa29cc53912c62eca29cc0bd0d661ad42388a070a7232cc58786b30cd619c429b8c9f0cd619c49b94cb399660f84653537387c22c6469a4c9f9a8e2c6629393c6961f14e45878471193e54cc58783df017a1acc35a8a079eee057c29b866b0cde19c450380c126e622c42578b18993f19b43378cb3194e00ec6744b0f8a721acc33786b12a5a54d465983df1eee303c64f9237194e32b421683c508222c3a64fcc0f034a1ad433786b1193e08c410888caaa6b258ca9485272a6a03f468b5535aa52149ca97c16318d954b629c952f2a5a32f407e816318a954b629c952d2a67347407e816318ed54b6338866d2a5954c6338866d0072070c0c981bf0d6a1ac47bb8bfd045954be336867119663264a96c1bf0072070c0c9952b8d6a1ac41ef8c2b1eee08b2a94c66f12a546868d0855aaa4f0f341e98d3496332c640608898aa4b12cc36784b68bbb14ec2ee55218cd62bca456c66b0ce222b238fc64b0ca61ad4328926b22c61434120871f06712dbe9d49416915b2864335866f16de03044564bb38cd619bc5d9527d81f6) (ReplayFast.packedGroup 6 0x4f42f183db0c7120160978409026e04d44028ca91c724bdc6b48cb102e6328a402c05d0cda19bc3bd8c8b19260e6c29c952907b620123bdc05d1ad2060c3bd8126982b04bc359866d0cde19c43288d111a260d6409e83a303ee011461e8135024a3212518c7250bf61ad403981a5045e112c12a82091462305465b8c2323e2309c6b48cad02663242613cd2502ca32b260ac10101e6309c60a8cb7825e47c46114c158cde19c407080451829309e32586530cd619c416689c329b6317c6868cd3055a479a60ac6b306a2060c611852f1c4610c46644a31988a1c942fd86b500e60694117844b04aa082402e866b0cde19c461191f1025e04dc09a8cad192235a409381830ef6345c140817b11de238c2518d428ef71acc32586530cd619c417680fb05a627d48fe472580e619b433583c32a8e173c2bd877b0e4a164466f4827a33a1b94907477b8cd619b41e195470b9e01cc3bd920f07a60f241e1866d0cde082437391c1243e10241cd8d368ef715ec2c88c150e4b483c378c7251f5501ce336866b0bf601cc518877b104e0f0caa383c90c6e1bc42e748278ef601cc5188213104e17ec3158c27196e34f460e86dd292134f62fd8a310cda19bc0238d3d19d218e269ec073146219b402385fb0d6619bc1098827074610a42198916996f19b43378409196e33c602383a2996f10240248c1d0816307c6788433196e10047ae8f8c99e3193c2f39346996f18dc1f14c278ef601cc5188213104e19c4024844b0d66193c33786510bf60824613842d1c4610342088d3323e204bc98f813d1882179c31b83e311bd309e336866f008e47ba3bdc0731462084c413866d0cde17ec104877b2a9a011c1e183a30812388c611477b984e28c410980730d6619b433585fb0c560f0caa385cf0c6e15ec7ae86f1184633c4216877b1a91309e0398c230412388c0398c23081201cc5188213104e112c1048c27196e332669e840f1a6932de359866f0ce2194409e812f23e1309e01182130412174c7ae8d8d19be33c40c781e92436013209ed411080a04f409284da946333140398c11184e08247118411198201cc60880230bf61ad4117805d146218ac65b83db0c72331ca428cc9199b1474aaf4cb7984e01cc608866d0cde0824315839b0812553c90f4c2780e617ec35a822f0d6619b43378255078633141e48cc1073610a42178d2e80e7087c613807307860f248f24073984e087c10b8a310cda19bc12985fb0c564b5c0398079199a18dc6748cb7198133366668638a5af309c10f82171462094c2fd862b25ae01dc0208cc1196e333621b924e996f32dc32785e7199a4d1c6619543869e481a96bc25500fa309c10f844b0c564b5aa25c03d01c1237e337867111bd4b5e3378671081201e422280e10f1230cc374944aa40f102cab385d51a771e1c3bb83ea984f087c6624a318cda19ac2fd8a31184e0f0caa386370b9e34ec10f91e5aa92330269dc6f1198a0f4c66346f187861acc3278209042655142f38d35085a33b469d95430b224d1c3788cd91a66305c0c79450984f28c4336866f04a608246138cc51a6a479410980471846209c8f7d2d71c45309e518844b0cde19c41048c2723de481c6538c1d23e204bc09b931f1881481e02382130cda19bc41383a30812481cab6c7ed0f11481e3158444a3df19bc3388c99198230448f8812f026e30cc8b9c04501c1309e518821f1982010464c844b0cde19c43159173009a009461980e1028a309a8b9c6ef0f1a21a46634a3184a60824315802922e628c410f8cc50792013437486ef0f1247bcab38cc2a3df087c662862b0f1a481c66491ef21c2102422251ef89aa309e0b08c7e94630824129917300520da435985fb0c5610b45188c2318220f241098827009a1bbc3c69207184e47bc21c9567183e0ffc26a81611819559e2058444a3df193c2f39411088a102c60f4a31889619b433582090c5628c41e195470792173c31b8cc51a9215ec1098cf11eba1dee9a3877b1a7928c601491ef146233128f7c0290cde19c402691f10dce04bc09b91c1263e48b462251738052326465691e50792303c518d1ef24591dee1a7840f0ef5245e33686b50ce209542fd8c6f1a5e1c1e02c8f5b045d112e3368671265e45cc05480ab089631540b48c7e889719bc336956f1462003400d83a10d6645cc338866b2ace040429b83c308120bb415180a9122e0284315956d17c254a437286ef0e0e1e340738c5118da149c225556fa2e602ac054956f191605a4633556f8ce219acab382ed054645cc08080a9122e0284359956d079a2f8437286ef0e0e1e3429b952901ce3144315886918d955b68b980ab0152324c0b48c70aacf45cc05486710032192c329866b04a617ecab689c3059e55a40ed54498ce25124ab3556da2e602a448b82550ce219b49978cbd004e55b4024810eaadb18ac064956b8306346428d955f1a2d55a6a4a9224aacf19ac4a15173a2e6245c02486710cda4cbc663955501d20434ab1d56318e155961e48d42aac70a8c0b791e71a520adc67055558cd619c417689c31a3145ce009864b0ca25554075917318dd555648b825504a6004c35982092aaa14dc29784351aad557e1e98cf908915556335866f162e0f0caaa86710ca619ac328955f017603a407d89c32ac3557461e555f830604bc0a191f1180a)) (q (ReplayFast.packedGroup 6 0x331466084111821112e328849c828f051c35e42df97ce0d0c5f642cf95ba224c0608a028503126c334418ba86e4a020bdc68d0939056ea128fca828b1bfc76440c7818e3b342078e02818f10442058e00805f33e4ab34003800600bc0638bdf02b6040407d8bd717f62f6429c848d028a2ffa0adc003018e2fac48b843517ee2fec359866b0ce214bc5ff851d278d031e0ad95550ce219ac0ad89c305da00bc65080f918be031c61e8539091a051468d415b818e00bc0ad810501fa30c46578c510a7212340a28cb082b7056c151802f02f603e44b1844b195d05ee12a815b00ae003c7bb864b0ca61ad42fd82cf292a4894aa5415b8bf60f7c0bd40c7805e1acc12a8103006e03fc02b8537194232bc06383ab122d00be001866b0ce200bc15182ed1386554c0ad80f50315056e338866b005e0a8c4e182ed187a05d435985372aba5552017c1750d6614dc14082df005e03d40ad866b0ce255844e180ed018d112e335866f280a12c20adc1750d6614dcaac8145886a245a017c1750d6614dc14082df005e112c32586530cd619bc338825504a617ec085803701c219cc7c4815b042e05141878703059a270caaa8d1719ce3214686852705e22912381c175021600dc02b86510e06077c62c90fd24d60632381cc3f2ab5056e33986b30c96194c35a82550bf6552c117815b18720664a6d8639059a0c14a3342df82ea0b7c0874281805e05d4001844b0d6a19ac33885fb05da0aec1408bd902121c0caa581d52ad11c0e3378671289605145ee4281820600bc338866b05da0aec140816318590a06338866b005e0bb415d8175050217ec29c84890d6619ac3378537162e31640c6c437031919ce33686710322070a0c6d4950b3200741e0402f805e063416fc00302ea19ac3388bfb12c62fdc29393c717d603dcaae8bd6831b00bc0ba866b0ce203d407e8963031a311c61e93c70a4e31120c6c175005e258c07e866b0ce206349e3866b0ce21b2464b42b7893e256a0c6d55d1a3100be0018073005e0634081828102ea1acc35a815f0cd619bc29b952f0a4e058c6048c2d026e14e445484a311610a060b18c70831b192c329866b0ce20b3c4e1818b82c6317a017c02f0bf605ee31c8437122d04f62fd8638805f085c001802f00e7058c5ec402f806a54aa001c13d005e19c433582ed00060ae415b82a300e6479c0b18c56827b00bc338866b05da000c15b813d054601cc8f38c9a8007000c02486710cd600bc09e807305da05ec0c581090cde112ca258145031a31440b48c7a831b000c02486710cd600bc09e807305da05ec0c581090cde112ca25814502ca318c0b48c8683170a8c07b82bb23ce30d20bdc13d0ce219ac01782ed054601cc02486b3017a042415d817b0a6e55720bdd1e719c104f6338866b005e0bb4001821700b2112c359864b0ca6095412980fb027a05f40bd830f06720b4c8b891fc82f71acc09389f5142d04f601780fb0202000c09e8c2d26a6050c0b48c2e827b00bc338866b01f60bb4039955d2ac500be338866f0896000c09e817b042e0164039866b04aa094c104818d1386062c04880ed050204bc0a1817d018e33d46238c930312467c01787030e410a0635991710305062e338866f03150636001813d042e094c0c68143190a465c0b58d0c831b04f4039802704aa18acab5418b82f60124086417b829a512a09ec96302f632840398003042e339c0c48027089609542fd820900961b9c377871d0f1a06b40c5813d031a05140b08c84831b0124088418b8c5610240c58d111a2e11141e19548831718ac68b83c9088904f6359864f0cde19c4328862b1e7201f468880110ab2347431b8d170bce0f2409e95671a2505ee0018049089619bc338817b289604420bdc6710cd6270c00182170092194c129945b021e0c3c07680c7195e059419c8d28818f19aca948a19140d000e03981a508961acc35a866b0ce209542fd822f14620b7c00180c7183230940c5817b181e14dc58c417b82fa05ea0c5c66b0ce2213442882dd10b905eea94817b180a03cc0c18c090282062a063c0c7180a1acc61285392a5214dc0be818c80070b7c518872500e6009c02686ef0f1a17ec35a81a5045e112c12a862b025e000c0c68c0f10d230920c6c0fb0ef630240c5c1691819031e07b81011812058c6074003825e0b7c518872500e6009c02686ef0f1a1b9c38e91a30bf61ad40d2822f08961acc329866b0cde19c432882090c5630644e1944903160da4ab3842d183e000c60280e1001e004409e85e30c721704a2f94d8800719b4338919f0502000c4748a9f018d062e097866b0cde19c460e9173180a467c140817b000606340c580c711de113c33984a31d090b7e518872500e6009c02686eb0eae1b9c8e086e5233a17ec35a81a5045e112c33586710412388c8f8922d081210340978805182a270ca2482a31916309c14082df0da223ba645c6710cd6270c15185fb0d6a0694117844b0d6619bc32880e100220114699813d0bc618e42e0954b25ca3362402c2550e4a08248f8812f146201cc013804d0dce47049168e230bf61ad40d2822f089619bc3388805184e038407b8101008a329c0b18c66984f1c9410491f1025e28c4711840d081201cc013804d0dce470491685fb0d6a0694117844b0d6619b433786710ca23104621839b06b2) (ReplayFast.packedGroup 6 0x322a163cc7b058e37f2648cc8718f637f405a80b3180e30142c994589917152c3d642c7858e0cea643c0b11bde05b421a8e06990b05b47034407880e100427384da98f702c40b58dee98e3081c7da820098bf03a462f4c638b2a166c3344c5f80320762615cfb518d60c42596c3c30a3a1e3454f8c2a948f4a746aa83d30a3a2cb46fc8a47185738241ed8afd1bfd291e027842f0dde1e34224862b0c5a291a596c42f1aaa0f4c28e8b2d1bfe35fc704804f242e2a7a596d29d1aaa0da41f18afd878614740b6816702e637bc6f88dfd00b65244377878d18ae0d7c21793511bf22cb41d7842f00521474aaf862b0c622bf2596c3c10b1626b470542818502301c60288051c0e0674702851d1c1606646fb801d001e2cb41dd94b1078637fc599830108c2459c24d8c1982e237b2599ce01018e315c2ea834f1a752cb67058df7011210bc1d58e010bda175428280571aa9141628e83d3166648d45a3850516590a0600e83c129b21eb41de84351c02382c60c8df51c0e05c40b98ded050237f260cc4351c0e061460c8e090c5a0b146aa81ad02ce37c2162c57d039e1cb43c68763058930661e183df07b638146aa8dff0dfe14740148fa6904f153c2bd8605003a00640078c07180a317c6f680f11ef60edc34483af1b06442c8b3943d1bee37cc6fa8c2b1aaa209c60c4c5f802a05c40b1816f1c0e37c46fe843526a1285e6988e048e2337dc6fe86e5233a285c3888dfa942f37f40b78ded02ca285a522ca4518b3059c7034a459bfe149c62c83df148a355470580290c62557a62cc3c30a4e2a7c7044a458786149c0ba843704920f7c2c58d7f1aaa37fca4886ef0f1a315c02f8a4498af031c2214c51886e08e45f6800b105230ac704478798a206b46f8835f1c020d5c6ff83610036301470180c71c0a149c1e284430f0e1ddc989816302c212f46f68def2262125c07892d122ed31460d68df1086a0ee424b8c3f82c637b261ec3d31c0930d637494909863178c3144b35855a4b92523d0e31c1523de2a585e30b39231e35b86408f8b244c36b890e84b7084c12d4613905202441a88241046e37dc6fa8df9148e14061ea8e02858b10d43098e071c060f542808448850300646038c05033a066c16280f11ef60a023d6c43707811cae1a783ea835b03e40d645b782de37f20d6c1ad0b6e0cfe6fe82e382de37b20d6cdf505c6382c0d68e090afa03e40828e051bda37ec15481d10e5a1f146188e0285c737d43d68df91c0a10dc4638df7031e06b47048829013203e40828ded1bf60aa40e680910e5609143ab8dfd067e0b8a3d6c1ad1c1220a411c843717d9072611c91fe835b02641ef81ad1bea3ab460441ad835a37f40e483df013243a47028dff01f204146f682c9055a23dc1e28e028b6f02643d680570b6e0f7c70447ad801e09040ed85b70b2238222dbc1051bf6026441482410122380c21b8e0b0c5a10d4703859f186a18fc702869907a2147422487890f5a16dc91585570af646049e4835707ba00ec1d083bd1c222cd261ac0991052090404884370b3e4c24541c639193906b61ef8a83035930c6316922a985f0f0c1e783bb06ae37fa463c4370132017499c41ad81320d446fb8c811be6061c874805701f204146ff800b002200846f68dfb26a20aa46fc8227039a082c39388c70e3a0ee40d6927f06e2232a541c435150530b604c90e895072a0c7034c27848a4c4421b80170121307e0b181651bda0b146fe4c198312073a60acd530a2d303e24b8e06981b4dfc28c4c0987be164496583ba97db026c0484bdd9be201245b6c11105722c660b28dfc95fb343c7054acb86ba4b4a55fc0870112189a541c17115052ae621b92228aeb00540c88df3119a0664007805707be38240ce83dd0aea4f248fe8df71be637e4113820b119d23360ce81991bee06940448099013637e4113820b119a0f7c1ee8e090aea4f2446748cd833237dc1058e051c0637c4293801d180e30141dc88050a6a23323f8c08900ad079e10587f103cd2a7e31984489533082c12747cd8f9a015a1b2c43106c92a5e1ee917c950703e46f6499d933a37dc8d5872d0ec6183c2e985d51c02296626a9120933b10d46038c05047a0d44182809909a637c40b18ded092e465491e92c709960b1c4ce94f6948f15f48d5872d0ec644cc2ea8e0112d718bc2be8e03085e0d7c52c8a831bfa291c1a88df723561cb43c6876312d6183c20485d308012a0e0b9816b1c0e13546f74a5986be10bc31790e1080e10242e9844522661eac3c54a479c0610bc30282490b3e18fc3178a471bde05840b4816d1be237b4703849729b203ec0c08c5d1c0a4a1c52bcb6d1321291e2be84d51c0e05c40b38ded1be202c45238d691bee46ac396878d0ec611242808612948f021c41493cc948b37c404f816521fa37f2518c04f1aa92866224851d1c09285e07d8df0940f03f46fd49f58c5a380a4d6c6311343470c027482ba1fa14ba2c4c5891055267e1ed9310933b0c74036815e9337149c28e8fbe933301ec216497b88b2127248bc97b1c8122c65418afd06462ae2434c86914b20cb454c486986520c9c523484d909a266c4cf832d135921364cc899d06462682402c491092a459a3bdca5d157d1c9652e8725064e54fc1948aca8e4b508c256872194ae0cb454b470395be2bdc2568b0c8963))) (q (q (ReplayFast.packedGroup 6 0x30521bbce0304b606b46aa84971c0a381c1e9851d148e1fb470087890886267c37f42e382de05cc39e42ab8996049a140c2ab1c060a0411d8df70486382c04781ad1aaa0b8ca5885911bfe4a741bb8e0085c70aac14082431c16096c7018631049206b46aa8e090c7e0f544a042ab8502380c1208dfd035a355416381731c0e16dc1d781d701e20b8a140ce0304b609241408e091052024415581ad1aaa38241ea825b0c6609242cc83ad058b18fc4a042818b220a042c884371edd096e0d68d551bf20b147048e0304b637d411a85911009096e3788df304b637dc6fc83b32356467437287119c0606b450b8d5484b7380c6fc82c51c1206b46aa8d2f04b64c74217862b1bfe3804017c029079200ba378cdf907661bc40d6920f1aa915d6119825e84b708cc12d4505846645e21f5c3c9018e00bc1a7804d0c0e1b943b283ea8767380c0d68d55076608cc697825704be10d4109862b1c0e37cc0138ccd1c090ece1628e090392382c2bd83b3253a38040d68d551bee17541bb8dff06ae35fc1de9457011e381c98485e90a0a38121bbc5d500520f24063834f06ee481c2ab910e87670f0c1628e090392382c1ed8e031bfe15d46978df7035a355401483b31bea1c8c02f8091046e1c4402647239c0606b46aa8e01018e0d3c2ea83eb186a1de22bac4351c0e0f6c6ff8e05035a2bf46aa45018e461bb21d9c57b0a010b160d68d55058a15ec1d987868a0308d40d687411aa90ece16288290afa245470542c58aea382c0d68d55076637d41628d2f1bee46ac8ce86e5009e06b42808d5487671ca42ba8e0b105247f416384350766381c3f78021221a075441347ef835a35543f78e028e5306b46aa87290f0f37d411a8741900a380a394c5751c160b146978df72356467437281ad1aaa30bc0d68a30858b06b46aa84351c06381c31682c502da05cc0c78def1bfa37dc1828c4d030e37ca2bac829122906b63c38e090aea382c6288df91c0618cc0d68df10e521e2c3708a07187d1ca639487871c1215d47058c511bf223347018633086e27d402a83ba8e7b303c6f647298f0e38242ba8e0b18a237e4701863310520b1c2bd85991bea25ac39e87410e521e340e78185030e37cc01c801f13eb0d5c1af8dff1c020f1cab3496b8aea382c6288df90f0e38247018633140e25aa466c5751c1610dc3c38e09105202440d68df10aea382c1228b188aeb1e1c7048829058e15d42bd857d1bea364c6fb8e030c5a23346f980390322460400f8087069a0d5c1af899d1bfe38041e19206919b1e1c70485750afa37d42bd89f5010e23340ed49f58f0e38242ba857b1c0618b42be8df51b2637dc41481ad1be226741e183dd1bfe3814293844916661e2c21786e123fa2a646fc499d80ae4b2c65c45758aea06b46f8843518b115d64ce8df50aea06b46f88b19035a37c41208c1f03b126760d68df118b21e1c70481ad1be205940b08dfd1bde27d44ce4a07835a37c41288347140d28660b38c0e8f0f06b46f883df0f0e3162155cdf90c6610dc2178e0b1c02076c0c881991be60aac6fb48058b6e381c6c68df3004e201421b8e0b050238243f7c3d50c5a0134377878d14310a0614087ee8b6f10d42db8235100b321c7b745b7886a301c6028df919160f0424b88051bda16dc0ed4c8b9c0a0f4c00e834d06ae0d7c6ff8e011b2650c46fb8e0b0c62481a643d333013a307c6f8499f86ae2a7c2248e090c62267c7054c859c12162c7054c159bfe00a41e9804918f600bc7008b2d07c64a72596c6ef0f1a0f4c217929d29b235fc6ff8b2d1c0e125c6f682e31bfa31ec0b48c191bdd29162a285768e5b0d5c4cf470f900a076a385c0b70172318a163ca451aaa1c3c2bd870b05460b1c6f6801b180e30143968df5055a37f40b881691c0e37bc21a80b7017249446fb818f039e4674372804f078644442808e088e5b1c2c15182c71bda00640ec85b7848216da387ce0300361c3c1dd83c3058e37b4009872d1c0e29146aa816302de05a46f88dfd1bde4d446fc8c1507b637fca4886ef0f1a31ec22284091efa031a63dc62b0c6244d47054c19805200bc2228e0108123df260acd550786382402786330dda1bbc370878d2a025432522c2c712d737b40d68c0c8e171c2c387c4350e5a381a385ce030e1e1cb470387871aaa006c38783b91c0a305438583d30dd6013a396c2c718311c3e1e1872d0e161bac518872d0e1e1e340d683dd1be2380c7028a4518f637e2396c3c3058e37b46428dfd02e205a47038def016e02e44b58df5182a1cb47014c15858e37b4050848901cd1cb663d8df90036301c60283c10af6164c0e88e0b0e5a18c43c68c1492d709044b54c85858e0b8a63dc2c71bda31ec11b85b698f70b1c6f680130122317e04e8c0d82c637c24b5c01301220b1c6f68019180e30140b8816302d2381c6f88def02fe02dc63181da858f0b1c0478087016237bc05a80b30036004c0b6816102d6381c6f88dfd21fa06b47058d55180e301430984971c12163c1e042c7816237bc05a80b30036004c6038c0518be37d464382c71c1630347008c7b1be2355c6fc816d1c0e125c1e083b9078625ac2c78e0898f702c40b08dee981b02c46f780b3181a448c6424c0d87ca321c0588def016a05b46068e06858f31ec6fe80b50166006c6038c0519220b1c334833b01de) (ReplayFast.packedGroup 6 0x37d62f794c08e57102c3954cd98c9e3362388c6010e212e562fb8b948baf08642eb47cd81361f3246acccf11a937ce2fc920a964f005c5934df18bf2455a6f7c4e524c52cb60a68b2c9bdb05045994de78be246a26b6c5ef29f935a622c94fa9aab09e49fd4d53862e507a6a4c5ef288106ee2fd81ba9a7b17dc9df4bcf8d062f3a213c199084d26de27189b6964f002c5934d3b8d4e3d22598c5ef20752c8e2d893c289ff2c8c59884ff165534ce60d84289a6317942f58437267134960df81c303261db250ec10d0132060a4f1c0951e711cd64f187351439344e22c9155293a049a687c09525fd33e6021915c99d308d46ab4521881614849898d811a8901961068064855701041ac8419073d052605581490555339e26a910499bf08fc2f1925299b3195c332865d15f9333612081de9993037493c4cb98eaa19648a14b098bee2c2265bc4f326ed32b668583e29953036c1c78482994707540d14ca189d64a4ca74915109012f4e1be847e979b180492f481f86e6207c8954bc78cde4aba584c5c70c81207e40f879488f3030423c4a89818204ea542d53318f928be5d08117117d28068208e65041a416a4f3ca2f140228cc16d89e6945f28bc52f82dd151128be16b82d9161128ae5e28a2f0c12182c9b88a2a945f28bc9d0860d05b22a12517d371145d2f165e28bc70c1a2f325e2c6090c162f1251bd473146d2f465e58bd30c0e2f42215c4e70bfa0fcc1c1842a99370b94a6480d922bd324e56f80c11129324633586852a2219a2645c389250516b62d68640990f13c423f4ba38a862e8a642d277242931ee1758d9698bf0a6462cc65b0d3d315e29d88cc98a3116493c847f008a0d5c1cf4c3f84d64dea522c5f1148900b6016837529c2019a61ec3b30cc6534a61acadd185f0ba46cb4c1f837e070c2fd92009833165c8894c158e7e0bb23adc75b132118d631a86bc86ef15141d985fd148a3c0c0c9803f04320dda607c58d29a1252e1c494fe928f384c79f4935926a251c4a54c0d80c208347254c07a42a0ee2602c019003a501c2ae83a0928f251c49a836d127924d649a894697bb02540404bb981824b825cfc04122752e5e2e39326972b171c2b94b6d81320d425aac0a50a812d2628685349677320ca2c8308966f4a9c7154b338156049a596c095164300f403e4afda42a0ef2529c671287643743344a239482294a2d4cb21144505fe0bf85a915fa16c42d58bb895fb16a457e8bc094472cdc5114b198be635b257ec5570b52456a523c553076528c600c800d0381286689088f71eb9285e2fa81f7062a08ba503c5f921ad27d62e285ef24ae011c8d449c58bde4384a7e49ad8d4a4a7a4cfc61b22c925ae18c943b053d23361b9855a8abf389c2af4827808600e40864805803e032ca4947ef856a07548f99505273a2b2a3f6d07d207e0bc47cc47e9a5c60c223c3c05f2aa106160c28e571c8e082c728477989f62e523a0cb97171a2e7a39ec68b05991ca633692948e47379c6f586c31b951c4635384e70dff19c4a4446f1871a120c33192828c2717fc2bb45b78e0203121b3d32706cd0fb62f881fd1dca46a21f5c5f503ee17aa1d9c3f723710dde03d8087225e080219fc3170d5219bc90c42c78c0250b20f3c245012106b605594b2830b061481e820f1ff50616108820d1fd905fe3f489c516762d22072c26d297500060728ded181a0cfc0c28df503ce0b0400083ed01ca37b40b88e0702d237bc0d68d55180e30142db817f18c5079e00087110dca305c0728ded02d237bc19f81851bea0ddc6fc808724a237dc0f391851be5079e0c481e6830b06146f981870002021c19f87110dca46740e682a3182e0ddc6fc81e71bee03946f6925102d237ba0c2c3771bf21c4437286ef233a1e3400080e51bda058c6f883ed02e2381c0b48def067e022404281ad1aaa0b1c6038c0502fe0ecc0c28dff183218cc3188c8518f506160238357003e061488581cf092a43921d9c00101ca37b40b18df107da06b461e8d5486ef03946f68c5f00010cfe072833e85c7021c0ec425b83222b2a072c00104b602746f88a1901c90a062b78ce884b738140d68d5504b60f4c701425b81ca125c7038e05035a35546fc87ed0f12380c28e84430892267c54f86ff0c6237fc7048e011c1652442c58b2c81cb380c16380f1000206b40728df9013a2db46f840e584b6382c0d68d551c0a0f4c00080890492027c0c0804f0dde1e340728a9f133e38246ff858b29b2315a12dce050502096c6fc4281835a355416380f1000202745ee425b835a35541e980010112092404f8181135a039628e85171c0d00060d68d5504b6380c0008435086e381c7058e0507a614744d6400184b60a046fa80011bda05bc6fe81691bde016c0b88e0721fa382c701863106a237dc17183770dca1bb48ce86e1232652bc8d592c9049e2a640728dfb0af608246f994d90782342c368917b1c02109437f82eb16a900061718e03050237d40d68d55058e03c415183770dca46748c981cd03a237dc000857b00ba536468580911c0237fc11f83eb1c150dde1718e03035a3554a48804f1bfe0f0c90842e39c0606b46aa82811bea0b8c6fe83511bee0ddc2bd91ab233a1b9450b437785c637f470181ad1aaa096c1bb8ded02d205c46f78e0700b643f47028e0b07a6184c0278e091afe)) (q (ReplayFast.packedGroup 6 0x3bc05d4277863a03b4048831508f204a435d86b903e20c9487083f5102a179c3118077105609da03bd0e106be4a7403b9436905b1ae4637861f0c791c5e18a939100a51a5e076810b299a00dc070405391021c5c43e86af0d76014c41688810d2e0452416c8790c8e35a441688b128052206357831500a621f438b89df0d760c7423c88791c2202f43238d6904120a143a18759110222544498ae9105a277244ac2850e961c64362889515d645840ba853693bf098c13282671e9628e24eecb0d022e1ce452e88b19e960d5ca1b47178d76014c43c871700a61aec43c87e11c221aec45880f30a6d22c632b864708b21ae424e850d166e221e637864090fb0c6435d805326aa21e67088bf51b2d014e35d80530a5d15e607d85308983045ca45913d151112d693281b90af102fe996941a80a713e423c831d06320c5435d853702ea014c05f887905aa365c51b40bf862a014c35d853702ea13e423c831d06321ae410486c510fa365c16a810101f6041405f888513d62a545488873018211443a1874b0f421c643cb84c1027e11dc1f28061081e43ec54740bf84120c6418e8479022a1aec29b817510fa365c16a8315066e04a427c851b091202fc428422ba292539a05fc8b128462b5c4fb84b5110e045c3cf80bf1f3a3664375822a916322c44ef8a550182209a458c269065a221c23680c1229627ea443ce9b02d23a0a43ed0f11126280c5748add14c2045c544925b231921ce51c94cf13d5014e35d853702ea11e418a84f9063a0c641048c2f00a60b5443986c510f322545508a0515d6324c4134873a1e2224c5018ae9059e209e08b813a902b198c332854b0aa602ec1dd801f00ef01dc1c590f4864b17ac2f4866504ef090c9754053985e1aec29b81810a1a205435d85370a1a060412080ed00a6043208ac31504120454617832511020c5418e84790d7614bc29b850d022a30bc1928129063221cc13b82d510f21b1461a8a0315d20b3c567481581221c5e40a882c864b1aec29785370a1a060408a8c2f064a024436586d110910c9608a8c2f0e2e0c5423c831d064a094c3f0432581161aec29b812901da0604413882b064a28ba413cc2f0d7218f43f042778d7614bc29b850d0302045418a8479063a04a4439824101da043443e805380a600441d3805680a703b418a8277104e014c01a945703ae0b248d688b090fb060419c80912856017400b882918123eca439c0ed030235a4708864702020d5c13b8339012250ac02e882929623eca38bc11501da30bc35d8537030214bc28683150e2e04041208d690c8e0d5c13b80911b46208a13bc08b286e2d72120c31502020c7418c8873235a0ce465a8241285e09dca25931f044d21ce08080ed063a0c6435a86af28e250aca1494ad01c2512c98f800b19d2089a38bc115185e11e418a831d02520c64708871713e2221c36289ef01822aaa38bc0ed1d4205a474541158d7614dc18a8479063a04a418c8209066e1c5c4398d97020203ec708811510fa2774750816b1d89277636589f090f7277443d80c1147d27c64f8888901822ab243ec87d0d96292c1918a2e949727a444180c114e521f67508ec50e2a0c9c191811714f10456094811510f2292c43e89df14aa29440608ace94970cb4517cf9f02d23cda140c047050104560948a91110a27ac54a80c1022a3a82439c3370d7614dc29784f9025221cc9c88881a1e21b14550487390e6220419186d11f3e24463658a2e910321cc0ba888114f227a444181171f3e3e5c09d81010182384455748818d8a0c9c4408a77022e3e7a439c87314c61b14530487390e604047088879065a1b141678ec490f32bac5028adf19262b3a439cf9720f21c54196811715d51c5e23c831d06320c5410482d51b2e1cd438b8911022e21cc43e887505b2224a439c8730da20b5c43c487390e60b744404911922236a44ee82dd149536a636882d713dd244651c89eb05b243c23e2c71512211c5e18a833708f20c740948f9f06320b546cb87168e2b1f1438a8894975b36a407e8ef296bb1a348dd818a8e2f28dc3628a5c8e2b0cb443e464788b24ab209dc13b0e2e1c543a387a10c8e0a12443c6c5110d2cde2c38d7e959f440c8a744798d764a3c23c8bae958b51ac4f84a3b859e474450148b1996a089a446c32329cd1f161938323110511e618e831508f21a142308be90a1228ea23cc6bb062a0c6418e8df711621a149c793752716313c3e280c1227e54d45628d9705aa47443a4874b0f6a1e5c446847908ee12ac321869d105e34542cf88cd15d92236a9a836d111a1b2456a4ac58d961b5c5ae8a6b01824dd434291d10e921a744178c530f6a167c5768c5717592236567836d1589222e44584ab111922c69bb92790e7e22c459b8c51085e0ebc6bf4df78e7e0c5418e8df69c0741dc827863120fd37de35d8df70b7e4a3c9ba4ac788c22b1a6fbce031ef237dc1dd4e038d764a3c89f9374968f1ad43578c6305a52b4e1a18f32958f380c26c4a6b85aa365a51dd23d0939278616a8d9713c1283e5638a3b168d27864f08a0f15a60b5c5354e0388c24aa491e87d89163463c230937724f21cfc6558385166e03dc2dd94570fb121a643488b0916b0c9c39c489f913e22d2700c0b301e137fe09284de9bfb1b4c5b34dfb819a036c00f4df98cde54b26fbc3f322c5) (q (ReplayFast.packedGroup 6 0x119c00f42db909e217416d8850910b00e40e1854329bd1c2e1d490dd07521c2c00f48839c26251c70a84111e8d21de43b829b0d72385a440c633068624ba413c19128ba364c01c9335104e06f243cc3431e6d21de0c88cdd03860c6414d487598ba4e9499448738d320d1c49848559322235c1258930907718c452b438986b20e24a538400906f18c4224482d82de42b23fbc1330fed20ae8af86b90ae11cf66c680f50e79209e0c880391b6e0c5499a93fd0612070c00d854704e617fc05f82e284bb027412e470f98a61c3a2bcc4e308c2365c34285090af2127240cd31f22e615da40ac41f1e71204e1f5843324b11fee0c0809e8fd317d42a981f50bcd1f163e2816902c605bc7af47c58f8a05840b58eee8f8b53b476b47b38fd20c423d4c43329411e9e091846901751e8e1ef8c090b2200744ce808703b51e8602e933a8e2b1f1438a88888f273fa4721820d1fe91e3e27e84fb16511d863378d008ebf515c87c475990f244dc434875285c70b8c02b474785523cea39cc0372a310fe61fc88f08e3b17bc31e47039d660002369c33727b2505a34bc02b041a029409a911e8d2b05547d791948a7b28ac51b45238d6e475a286cbc517a1134e27686410852025c1a244c58bfe171c25a932d1dc913061b987b3119911e626992a72a8212021a2c4292602108a167c6b9273616e4134c21d0c8105e635d86b910ad05de2198f8280ef169429d8eb080a70c7402984c500ee05dc5e18053098a11e40bb807704d20c6418a82cf15664f1c35d8179068a02f43fd43459732045c8e887430e961d6438c8739068a45820bccb99022e0304a4587430e961d6438c8178859f1b5c03b417780ee1b5c23c8053063a0c5418c871d00ee09a44b486af0d6a1aec261891310aa254c5358177098101de029892708f2249440a80770d5e1ad435d831506321c742618053271d01de13484c500a60c7418c831504120b3c62786bb0182453c3c787990f421c6c286807721e1143608b91610a46502a167c6d304d2014c18e831509560b3c3428d970d3a0b5429e850d151a172c54e453d9116172c448450d822e1304a45851f0a7a1d0a167c46b04d213140298479063a0c6410490f11126283408b82cf0f26502c3d187a90e8e1c6c51d8a8905aa05d428642cf898a08248788269063a224c08b846b06320b3c3af873900a60c5452e870280ef30bc535888500ee21cc409914e84d3014c18c826923c60c6413480531441130e39f8c2f0d0a4ddc26194e307b6515a134c05308f20c6418e831504d21a5c34a86d710ed1a5618c831d062a11e4134869700a61a5436b89ec8d2b0c6418e831508f209a434b8053022e1a52387d13f105e1d8234bc9fb10ea045c4f5426980a611e418c826911ce2e2434b89fa89871a1422c870e84d309a489f805308f20c6438e83150d7620bc3b08a1f0f4e27f44f684c314351e9e36b89fb13e627dc2558a148ec31a1422c93771956540c628838128f9130e509845109861ea43b0888d185e27923c9d40916191d7e3ae875f0f261c643d3914f1512147ca05471d8e3a20560298bae82f322d40bc8bb68ff749e45bb471d80a61c5e62993748e1f32aca81849c8d2f13f450246958dae286a286c0ed02161a5c00c80ad075e517a262c05327710bd61ab945684d3014c18c936883570264640413b8e3a06aa03bc0bd110a27ac06092791521014e18e831900a604ec03b86d104d109de21983fe84d302f470893b70d962e2c06088be80ef01dc0298277064609a409d8479063a0c6417a92fb05ae0a143a187591222539a17ac6d100a501de029807702761b2c3688a8a827701dc0298479063a0c6418a86bb102a13145268d9705aa29e444189e9022e0bd48e8813b0e961a5429842f5817a3844525413b89f227a4133888314f2045c6cb82d523a204ec3a18759068a0bd2262c81500a611e418e831904ee23c41348d9705aa217c4b8811729461d743a38285291602f4708895c84ef205418a891a80ef0c6418e847900a61c5c40a86bb0a6e05d4415807718a614bc27c86b9062a045413b84c5106e14340c0882d012113160ba868d08b235a470880bd01e60ed45a394370ff620ec413881884ef1ae408a82d5285616442cc922280ef03b461780770e2e11e418e936b022e4f92120c059044d045619c8237278901de41586bb0d7222043878537022a01dc2cf88290b59045635d853710fa20ac18a86b91c22191c6bf8641235a0404a154077848220ac43e83150d72227c31e916b022a21f435c882b0c8235fc31e86050d7614dc0c08c2f017a05d4387831508f20c743468881025213e4315871700a60c6410482d3285604144588327106e09dc03b8df3098a11c40b78ede898b2e145b98b5116fe14fc26248b19f3a3e6c6cc88951f15227e18c8c2f0d7614dc0ba8479063a20ac38b805318de1b2c41b42418d7614dc0ba870f062a11e418e882b025221f438b805306320824617818104823a8c6bf8e9d113e46b46378e9b064e20da44fce9f0c561ae431e8e97112a35ac08283df184e0b2244ad29129211c3e41586b90e1e094c121863c8e1f1abc35a870f11031aec297487d8d7645c243cd1372642227a41bc7fb109220dc41d881905ba130225ac4b50ae120ae61787e08e2f30bc38b48158d96014a1fac01b00220382192c6650cc6) (ReplayFast.packedGroup 6 0x331a0eacc37188600046209349186506760cc822703aa0ee42ca859b0b32194423084910df214d40bf8b75033a0cec213419d867a3b9a0c5c63f112105fe0aa80d322ed03a63d180a100760f741ab80e900ae022408183bb059a0ee2074c35707ba00ec0bf818b033a075402b808501d2007a0cec0a10f4600ec1ee835702fe062c135896d033a03d407880b329d212043568c62833b0f743e6817f031600ec3d180a1076e0b620c5c3dd007625b41ab87a3014248141dd849b0926023404780f501da078460291670d5a49e20bfc3dd00760d5c3d180a103161f3417290d5240a515c1dd929d19ee29a4046808f03c200640cd819d180a344c2f6845922aa37bc24e833b0d0a30ac25180ff01ba2d24105839302fe12d451b87350a7a43442d444b58fda426483e909b1eca1b0c55e420b9a82219c99684b5041613444e786c513a1134672c8bd514022eac2868ba90b56283a105cfd51f8a21346068e4b041638fa25aca370e6a278429e85a913ce13f421f90cc894745547088a1d02150b961ee818b0f9a00ec3d180a10fe20b661ab826b0b3616644b683b908b2317416680dd019a0b948b3801f154a017402c88291d22089c0c2880b101e204440682d91ec90b966019504859b09ac93c8d8f0d6e4b741cf426b87420e742fe92dc831700ec1ee805706ae0f74505803b12da0214044943707760ee416681d50b2a45fc16040a18072064433980a100ae0b8c04280870112460434587a30b2a09ac1ab9437003e0ee407487ef058245fc0c5426b8d16021401c888505ca09ac07a8297113e326c8bf921486f3128c1bc906e85cb0b94415949286f316cc42e43258bf218f2050c7a301410af60b1816f1fa10a4674c87e0851f13442188a6e849f1ecc8bb41138bf618f2050c0a10206044c994828f01c606441ee945d28e2537c065882701aa049407f87c4822700e4050819107ba22140659191014200e40898cdd0206093c0c883dd110a0a5c148808b1b5620848c191ad0e79093e01c80a103220f7444280cb020621d48c8824f0d8e2004422424f900221220edcdab0671044e1ee8bbf0142040c43a87e081430af499480390322524c38580a081cf0c5418440a181420af499480390322076ca49808f28ba0a3c07183dd0ce61c92050c69903220af4a188d93265200e40ed80872926529c2ab808b05465174981828f01c60f741e181a5091241cc0de82090bfe471c41393a50e72537c25a88b505aa041419290f90142044c52c80e70e121c343bb876b0dc2169c3668379049e05bc8304379a17a3b54862803108e20d3c1bc424f8c66093a366cfe102ca42c22d3c50d0b4e1b344c5863102de42a23d2c7bb0b051b3681e906d20d2419c2ea872a8b4f1b342d3898a8d331a6415e9329007206440ed8087292650c46c994a728ba4c0c14780e307ba471c39c88b5020a20b43d281631f8d1e96317898a8d330af40c8943128ba1a6414747258e720b94a6f865d0f491c2e2e485c70fc11a660b790ae8c0f18245b442bd857a06441ee87a3110a181c34c81d904860bac3f14699857a06441ee87a3110a47cc14780e3113d181e17291d880d3103422191e900d1128e125884a86830cb454e42c1a17e51ea15ec039057a015474c8c390fc10af61ee81910072221443b826b03b2022c385428f87ba064401c87a3057a03d407e82c1110a21dc92680b304d60a3c33a94c9076a03c2160c0fd01ea064401c932903b603a4a49808b24ca128a15ec7a307ba064440282c126064ca46c9945d2862209c9d282bd01fe040ca3894df1e124a9c1a08f551eb23cc477b88731e4d0d061a08f3b1e263ba439282f115362a743058aa0868316846f3850d0682213c79086991e2d0d061a0815b0d323bb215ec7a305824ca40c8943128ba4c0c40283dd0072524c6f38739020a0b94a6f8663090620ec3038725057a3a0474183431cf11c9677a8f3b06863c9215ec04907ba1e8c40282c103224c0c99480392926379ca2e873905ca537c33184832862041441d86072656076c04581bd0bfe12d405d85470cba0af40478d930ce61c94317895910f211c45698ef090f321e45d647259e423c6c23891171e3e339c31687251701213e317892e8c0f24ac4978607125920ee7aa8f451dee3cf47938e8f068611c449047f78c0e263a366c6cd15fe2f2455d91e114591ce6a3884a39056537a160c7a307ba064401c88850582227c0ec808b0946041407f88770e170ea4a1d44a383220f743d188850582227c8ec803903b2022c1d78889011e536c99a8599100a19cc024859b0b2a0ea4385943b21ba11a439c8519021614d4175884f1076222c2518bad1e420d0c44942c183220f743d18885007247cc8c282c110ee3c2407f82970752532402d805900be20a421288831c323bd43fb8ee8916b064498194310c7d227e345889e900b1e8c1ee81910072525431f8d8d23b222145df83a926e62012458cdfb0905227e13582e50599224e7a68f551e6e3d4c79086310d862c2a448c53515e5223600d92f6868322341a083431e2d223679483471e311c967858f270baa3c72234c6a708d1128e28e8725155e29d42518bb691173d447a68ee31e823c3c74486c308e20bc4556488988be531a234c66908cf11a4233483b8a223d4c7a78f2310763d5a427cf351e323cdc41d8f3c88cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x129a30ec31b16f10b3e22f82219bf62eea08ac5f70cda20349a784ed022a08842198c7d264e08744d64221a1f645b41108a06822b20343368bbf0c3a0b3c1c18a07022a437241dc83b0259221e7388fb102663f72442c6191f05220ea088f1091034e241164879a6ce080243bc5491bf521d60448182822b17dc35481148fab4a1c3ea926688cf119c270487389c61af2436c8290b3e17ec4434865803a00440e04863a63210c426f45a39646168c591893c90c352ac2f444df88b613946ff80ab09bd213e33184d88d9f1b3c0ce484d8bde185c31c48458cde19a435684809077193446a482da2e60422415ca490595129e4a884a712a50cce1998090904f1ac432044d38bf2134a1c0c4f1072a120423f83811bf50e56278845d08be37ec1ca84868e7b08a439e822c901f108c5cf8428901b17e431c480ba06e1202402cb1b118e14ba400c6b70a6d1fc6414859f0bf24eec3f7c5ad28dd1fb66b4839f0c8d079e0c081e68fc7040c1f147d98cc616723eac37d1bf51f363ea82988f8f0c54a4c47c587fa0faa3ddc451082647423a9c75320151ece36291ea8eb313fc27e850316491d4e36286d115991886310862301211d1e116910b0e7b00fc0e147399b0608122ecc7af0f8e176239ac4570bb91c9622f84808e1b021c0c14709826a47c2207c40f0e1210342058e5a8e1342042088e5c8e07359420584111ac5103e72f908d081e420a37fc25f044d1ae618e86b88df3025c12f44f389e6475a36dc127166628c407246cd889e19f429d8e848d73180403c822e8b47168c49f469987ce3be21cbc5ef224a0bfca8443778cda0e5c32c8376872f0fdc2a291b903fa534c339912f05fe0e5c1c18b6a8ce7534c091926f07ee17bc1828c190bd243f403592f08bdb07dc71783ea8107020c76d803f14890ece1d9830529a50ece2f983f7076617a42a591348b5349bc9a286630ce50dde2f8869715f215142d485ed06ed1a5e18b914c8ce7139c1fb83b3245213722f6c3b3072e07f417d84688b672c7c5738b3e8b5f119ca5f801e8b57165c33445a989ce2f6a2d3c183174d166e2fe90f485a30b4496a42c781be50fa0ddc5fb00f208bc25a825304aa13d40ae818b058e0fc421883ef0b3606ec0728f108b3700640f991768aeb02742ba45958bf21d8229ec4e3135914c634e8659177513468ce86e50099132e9e98284896b0c7403c86010461128e06a924c884f17441bcc5cd061b1a0c34f43018bf61bfa153c2a7054a3c1a172c74720590b8e334830729ed0b664a1897f0b4a261a166c5fd072613c497442b58b921a72145c6570cb244b211dc66d0d524e9c9cf41d78d7210b2074c1d701d1082e01b805683af16643d1863f013608d49b6419d92e6239a0c2c1851c1d06660cc813502663aba0ccc001026238ea0c5c05b012106167528137026238720bfce63026e3f32074c7a301d231743f040e98b3616643d181050332003c0bf80e90f9a076404783b909221a740c540e982fe199c0cc800f22de01447bb85990f4602840eb82e901d21f847ae9223061206ec12b863e81d305fc3288f770b3203a40c286b90d76082c6359245085a0672105c6bb0d72166492f805326ca306c922418585d2075c0bf8199001e01447bb859901421e8c0c286b704162a0c118420b8b321adc12b8954830b0ba48b78f77020a040c0c241d583aa44dc990897c83ab26442d78942833b10bca888c1a830b197c32886bd030a316c2fa9364830b057c333830b247614c45d7417f8f4607540c2817f23be536c15a8c62830b166c357869d18c60ad4145417f83aa040c07484830332003c8b78f7701fa04142ca859b0b3202843d1940d02fe1aac35b8c630d3a057c15a87cd03b2089c04782ed077209fc0729239093a06745f48301041637cc11d81850eb24f5c3bd8752847721343a9934a833b089c34e86b70d561b6c53e92d91c8a3684436886106f2218a0bfc0e91eee03f42ca85990bce05fc60d91210fb213240ce417f9eee028411785990b2a179c0ea8199001e45bc00680fd020a040c2cd80e90f4604b463182b50f9a076404783b9093a08ec921815f09d205fa11dc12d04760c3409384cb0d7908ee15a822f090609f4a9c827f084a082ea06820b000208ec381884d0ea62194760423b9d763a9c74a81330e29082ea0689351c521c547cd8e6720ba1a5c82141d58332003c8b78051001a002c7bb8105020616542cc80a101d21e8ca0686710d621ad432986b302be082c11d822f06120c04095842d03aa38e49858cc11996331c1e588de84773ddc35a810502061acc0af86530d620664007916f001a03f42cc823b18b631ac185924525ee1f6460d423b8d6a1ac4050823100063272105c6b30ca61ad4358820b04760b3463a84d8859b10bca56420b8b2a166418485e71bfe0676216934683333ddc07e81050206166c2cc80a101d21e8c02b8085010e022404d83b90c7e12240cc801908ca0b8c8b7849d286e43745a380bb18c61ac43598963046210b428a930f024652ac0ea85391a8634a46a68caf110234120ccc0e90206015c04483b9091216643d1809b0c7e021c0428f7701fa04142cd80a1003e066c0cc819d093a082c35385092a42318a105c2270b2a1664a068301084a0b3463186b50d664be410542cd980604b2105c1550ce2075471c85392616) (ReplayFast.packedGroup 6 0x473417145af862a1f322d4c4dd0b5d0ece33983b30b51274604b89d0967f0fac40983fe8ac7389c2b14b3b8206121a4fed26713f91fee02a87fa96730fec78844dd80b6017c26e4b3789c64a3a3ffcb9b16350b7640182dd0ffd2b5e01e8ad69163116445848858a8a17c42f58885294d29fe57f8536918f2e5c53f44df918e4a1c933835909bd2ca69fc881884eb09d4651439187220dfc6a944138182104ca674b258bfe08c2591ce21220d2c3635d8230960318f457fc181133d2bde075868e95d703c40864ae78b1643849384ae3967631bc31f4add83e629f256bca7d1642021c1034ad5a38a18f2569d14528712b3e5a78063138d046673490af208a428c7cf8e0d023242922d5c6a50b551bfe02e8059010a022c37f4ac9802a005c2aa4ac78ce2349a197d1b5065d2af65ee853695774a747c685e891af21744a6806311ad2ad64338d0f0211055e273815687e30fc404848478196036400f45d98bb2211a36dc26d06261b6c8694ab3a216489a10fc03f043d28b62e0863e8b7b16f451649138022476a253c1b312250ade2538977056e2592489d26512252abe6fe8b5a955b07dc4ea4823886a32b22d9c8230b65228e220843d11450d767148e2500010a36146835c9557179c2f4855107fd2a9ea31807a9543267c2f34a9d80be02141a24a939526548a54ac01f07fa3062549c66328fd1c86a6c842286470c8ca9f872086a713a41a94a918292505a546d25315170cec1844a7fa53a33dc2f241e1811e0782303c60716c529d668f8638948312844554861a53a218400e8a40827704ec3734a4f8936043a51ec87d077d0c9e193832d06522a3a193ca3d064e293a0ebc6bb03ad29a6047833a88eb118c23a4323956a2bdc1918a7e948315445344a23944629d2102c5e30409288e511832d14822a4a544cb010d962f2a2d3c0890b4d29f656482289047208c53e8b7a8f074f743c14a838a122b1a51fcaaf28460c9c1948a3e94fb0db41b88b5e90470dbc1b88b4e83cb20440f28822882b17cc87a440789b6138435b8415080d29e636a86cb169529de85190450baa42ba539c6a517b521ce353887294df0ef4a2b94c290c30eec7c6929d011e2182534c5ef1a921792532c127282d298e73b82c094c3429c26d4a5d87f648fa3a0c6330e811fb632383570fd9100e35686a70d561a940969505080528ee7959077055a408250dca3b143521c64388a5d079a0f4c8314a5d9b7e0f146de487190e23702506d0c9141a412a500ca011319295686c83cf94aa0f3c1eb83cb07a2374252bd0fd0c79051694e8f8d24e1031e06381451d8d29461db8a5094ab0f3c52a83cd078a379252acdd707a642ea528c2470121293600d83a0944311fc35b8576829f3d340a78d8a879f28841e783c7079237a21e7cde1079e432a525c4350a65292697a812d199e46249c44a459836347c9384a3b947636cc1e6902e94770f4c1e28db0947300441de4a378bde18e2280c5011af928b660d858b24e128ae2f385e900be165a510d0c1216e0f546e94a1f808a0e822ccc5991a3d2876a83853690e3544c83547b38f6621c250dcdb520620f248194a1587924082509cfe31c92083c80a4a0f941e284ca528f2c94270aa41528f36941f3c14815425184a2484c02547c18f820e82201c42d080528362ea90ce9417084ca074759991e391227fc75909fe1e3c59c4a039b7637ac2ea8ddc8ef336e46ec85d51b9d1d063bc8740940325341f3896e8e832e3c5da85030e811de65c687790e8127f695689fba2ea39fa4f6c11f003d0a7e18c829f1d2606dc877829901b227b24fbc05d00b20214045825f045927ce02e8059045d0a7e0db8601053e27cc332935693e706dc749829f12d619949c047078bf6017438349f1866e04b24f7c6a7229927866a989e1003d22b67bb923704610e5671a88ad072a47e213cc31504f124f6749893c84f309e40f989d596664472254c4a913a927b61c1943a93d7224486f855c9297171c4a549e983e6037a35cd43b053112d625a85750d71279e11793b5046127968828f1093c3047436949df8d4e138c180461d8ce2187234bc3bd06c30d8423f45a38d521a5a0ddc31d03750b662d182d8934f00544d3455d912215723eac7f30fa917b618a85ec85171724145425d846e0972448c54711211cee1618e008d5f1abc35582310e7608ba4eec6a9273d274602c8cb2939f00546aa43ed80ba0fb24d3c00f18092676a2a8b6a932317d4571497d812a543a4b9d3ed297125b62f8919892d317d453249599b6e327a06fd3ed27f9033e06780de90c742dc83286312185137e26f8401254e218a1aec66906ba11eca4341db8116076a4aac6a71c5a1184512426181ba384210fc21f04c1122e24582b092a703fc29b495188be251e2408bd31bf524f62628319127924fe78884dc927b06dc13880cb053d1f3613687cd249909c6332826f04e2244e77292828f4f09ec3d3491195aa0c8c55347d9a68e1f6206fc31b241a0a8406f943a91bf0c6c163943b05351f6626c86590fb12356a26893291032204114481b8182206a466c0950459231e26f92868ec318043b0423b8a861a2422c8d690c8e0e1411d48bf9bf649e245ac6cb1651227e46a950491270c743944891870649d2445c54306ae4d0a444c39324e902fe2ff80be901b023c1e044a7934e)) (q (ReplayFast.packedGroup 6 0xa5e55089aa8527116c4fd428f8d8e24ba138c1b912b1087657d83ff0bee4cf2083c6370426529a057c09d0b8e16e494e409d80be17dc9d6809d080a0ffc0448b6a813b0e9435385f7275a05e402f866d04e24c3c26b84cf051e02745df8543008e50548ec80af0c2e41547ae938d27960fb2057c40108661f6204ec09d051e09c42678179261e1a9c2fb93ad00be19b408393f70242437c6268111238a10042a28de7279e2b042f38047228a2fb431a8f73015d04460dc81b1003d041e1478271099e05e435385f7020e08746918bae820f02741478271099e1a9c08385f7275a04445608292822317dc9d68297247a04949538110852f379c149d1c5080104465548569189a17dc9d6866d238a10041c493cf0c6a4514149810a820f02741478271099e05e498785f7275a017c9e590df263e3c4459c85451bce4f3c5f68eff008e4514057c54500be19b465681111c9e305204ec28f04e2133c0bc930f0bee4eb402f8485013a4f2c93290df003e527c7888193157502761478271099e135c0bc930f00be17dc14b92231c6e10cc2ef8629293e2ff42fb8e37043a313424282bf152a16a405780b1063e0244149809d020d0afe10e81b324ba0c7a14bc271099e1a9c73e428f8bee4f42138c5f7052e15cc14b85f7275a09c435d9223051e10cc9548401109a536214bc5f7275a198c2a29411080d09c6a32843300be31bca3285f7275a10cc200884d2a123bfc353866d0c6a13344f7817904724b0c023805f04ae451404d829700322aa45298271057e211ca3c42bf81520a6c15f82eb15ed0a5e02386a700be19b486f801f22e6442c416880701e23054088428f8d4e135414784c906ce17dc71b8e7d0c72177c10e8cdf00be05e421892c306b2011c38e821d14a60a5c86f825728f21264a0e47fba7b20c4238ec21d086205e42fb851714521c746488a668a67138c26a8b770a6505e62fb86390bbe10cc9618f8300be19b40bc88728e3b0c7c51483108db72b14502461b812a4e22126c5f70b8a2a120e6c187049a07320e7c187049a073a287cab12869125634185bb0d390b1e069820284ab09540c5420580ea064c10282c728d24ef458486da858f19c40c985ef135a0c4c0ff8c4d26f9081635b86bb092a171c03a850f058e22e402e82050ff6267c31e4205946221940c9805d040a313224ac6ad0d6e186c3208639192a09b4338871d0a0a201424884950cd11c763ff85048a1f064c36d9468858f064c2fc82c726360e2c01f90f5084a337c1c8cdf1175d08161368c9b14c901d60c9850f040a17e403a931b058f322c2e385452699081628782051ee2172c5d74205840a4c6c01c804707c6143a102c50f0cda17dc2e382052072186a102c50f0b8e1c746f3819300ba0b1c1c88c4d040a18fa163c71d0a1e171c2fb805d0326379c1bf804718c218e430c8641043e4d440aa82c7037930368e28df48a1f143c5334c09892244424facf8d0c711c7606994688a1f19ac38e85f70b8a186c287948d067e379c4fa839d22b245ea38ec71d037d186e0c981ff189a51a430d85ef0c751c7660481930a0a45640ff94690c361c72604c08722b22d025a3d2730cca0faa037c3f7168e4d14331806e976b19b45da4c05892a12448854c0397aa36049894bdb8b16347a5eac40b1a892f4e8aa8d8f1e712f46479943297971b5c4994a4b9496301a5e4c6d513252a462718a910a6a37b4a0b4bc5811e48824e5c981139625725e1ca8b046e4cd248ec91d0d962512526c00d14992e265c48928976f4cdc241428d8ce20a325dac5fd21ad201e3438bae83cb079442142dd85ba201a56ac3bf1a3e2b52412d3f312b506660cc8f630332209474f4bad9b26517418448af88fe0e146fd455da65a007c0dc855c9147226445188ae919b17fc2a481b10aed0e66331839908bd2226466888090ef442c48946f18bee171ca4f86f128ea21da166c2cd0a9222222f0c03f0cf1081664485e1040a511a166c8911bf60b325d5ccd9240a15c25d4c42f1a610b062b88573008e0b024ebc4f50bfa275a556d3dd25264f823e2c5510f8a2ab25cfd3dd27bd2e669ee93df192d2dae2f78b6a90df271c060886e89bf4a9426f4b8d971a2e3e4c986cb125d2e363638b8b8daa24ca4e5c9671312272c4c74939893e12ac49c4b8992420dc448e4aa18dae067227ec4fd12cd272e2d2899b889e12844e5475f8aa21d7a489cd8314f90fc62fc8aa1133e07ec1f885e48e43266c809452389da1c8429194d928de14bc21289130cf12e1602e805904592e060f9950a96ff4cbc98f424180ba09025bbc09d03152dce01d83a096d7267c31c407589ea01d49c2406f8be643ec2f291b900de1e825aec5f309ea1a9418b93f1168d16a627493f70b512d469e0917696972b5c67c4b498caa4e625a3c3f727052b5e00e93b0932326446a949d183ee2a2a4c8c1fd01bd1e163b287848bdb0e1c4fe43b387ee0fac2f686630765213e1369273167e006c093453d871e121a1fdd30507f6000c29e43fb87f626443328011167d1f36029831e8ce72b5c4f345af86e611da1fdca17132249cc92a930513a2003409395071026142c1fd884e8a9f12f487043e78bde08f4550406380c60f9c736437795f20dda23ac66b08e90ad66d585ae84eb153c13a428b85160ad2261c66b09850dde352837685c7) (ReplayFast.packedGroup 6 0xb1480e8411204602647e185270b52442437d878d08850b1604d90170e1216a4810808919a633541ab83dd28ae0ee46048491204e164c31982c48e373dd438cd4f5203d1c2681085d7a04a175c36ec51d2045190e2d49021204e53ac31986dc818f031c3994635881210443d483592039175e81285d71c920254310c1671f85176e2d49021089220dc54f862b2052409c2c58abe8bb305c478045d7a04216a40448087010a16bc7e180991aae36bc80b8023009a3e9c37784110f1a407441b8a9f20521cb481345a9a042408c1e98daf01323f0c2d485af82ce40922d4d02120460f4c6d783c5203a0f0c04c8fc3245e15760b18f008a7f3adc231901e896b4c6c80a4463825e04cc7ba80ab25ed10ce6258c490d790fee5ae80d2870719ac4aa8bce854f0b5c471429b919a4cb42e49406837722ec519415d955a461208fc66d063a01e44eb84f5063a19b4539807909ea0c742ff8ad91ab639ec5f78383054e05740dd81b10222047408f829b2766023c2198eeb21ce1df453341bb837612d2153cd5b070617fc27a8bef0192157415385c514cd0a9e2ff8d5b070613d45f780c9022212d214dcb51085627b2143c123152909be76c8620831714d4231869d0e7e1a0c68f413f827e24740c580770a6a09bc31b8239228a0f8c21b83570a6a14bc27793bb13c62c6c35d86b71cfe24f46978cf1045d09be9ee852f0d6e19042e593e083174f7403b852f09de1aec35686b7277614d404c80ff0356062c0508039020a03e48af829b249a199c32d826f066e450c1438e370c82469c21b809110da0a9c40e42878c6e171c56388210a7e22220c5c5350a5e1aec0c58076827f01dc29786bb1cfe4eec29a83c3027e0a1c0d5c1ab03150a1e1e1839b050e0fea0c5c0ff020a0a8209fc3c30a5e1adc09f939b03161cb41e18634827f0f0c9ee8535035604fc9f043fb87860fec2c6c39b079d14fe57f926c88ef09b45e143fb87861ffa1b6c58d04864602063c6e929d501de9ee80690a5e13bc35d86b71cfe4eec29a860507f6069403b81ab027e0db42cf85c50c6e3d6c0df888903c6031c44d85d9100a11dc57f8b1c88ef030457f889c827f314c67b8286818f14d429786b700d20fec03b84ef0d7639fc9dd813f06da171431b839b265e2b5c0df8889263e175c3d480c686db314c29786b70fb104fe29a852f0d6e01a41fd81ab00ee314c9dd813f19ee0a1c9458b12850f118c1e7413f8aae314c56b8f8c80ef0fec0d280690a5e13bc73f93bb0a6a04fc2ab85b3276e01dc41988a7169e21ac57f8b6280ef4edc73f93bb00d204fc2ab85b307f6069429784ef0e120db403b85af0c864f6c2b04077963e01dc3dc874d050e2ab41328a7080ef1cc403b8b830c2e2df21b6c7950f321ed43a69296827f4edc73f83fb034a01a429784e309de4eec23b85db027e4d7406088a706da228209fc5db06d20fec0d280690a5e138c2778e7f277614d40ba853f11562c7c5a7882505121d2c38c813f00c22b3c0dc81ab14aa4c4487083f5018d14fe9dd8e7f0a5e138c03485db0e360da45df83fb0a7e2d0c2d487cf27762c54418853515fe2d149348b4c8a7f4eec73f852f09c601a42ed871b06d22efc1fd85350c0a0db44198b610b521e643df914f07962bfc5b18b690a7e19dc2c0471b96e22d5c1b68b2e8bb714bc27185db15d21b2c5d045db9cfe0fec29784ef0bb61c269f3935c8bb716a43cc8feb12b516a60d2874d17320a2223bc5b3116e2e745bd8451018211dc3cc874d050e2ab41328a8087f701a429784e309de1aec35b8e7f277614d40ba86050b521c242d987bb116e2d7c5138b9d16f611440608ee108ee3d9c03087950f32274c11787cb0e36078c8b085db156e0fec5de47bb8e121eec477480595fe27fa3ddc535277639fc29784ef00d216a438485b309c61aec35b81750c0a2e643dd47ff8b16173a3ddc94d12b621744b780c10f76114477085af1232018446b8795142e08bc3e5949b13191c26034852f0d6e314c38487d98e7e29d2384c0690a6a118e5ed93111b2e1a14231927c8b534e6c0348cf70a5e1adc03485a90c6b15dc2a393108b534e6c0c5ccf7160901a6297818b0a6a060435b8069234e0b76396864080d314d429784ef2776062c4f180690d761adc4f98231086e31ba0c5c5350a5e13bc9dd806909c61aec35b8e7f03024f7421b818b13e631bc048823f1111062e870843703022f748d386410b96062c0f38091047e4f545cc840f01f60bb45b281291dcd062e00580130ff220cc40b883501c2030406340698a5e138c9dd82dd02ee14d416e8635163614bc2778e7f0a3646fc11c8637228a08241e1862b086e0f740c5809110da004c98f8069000239bc73985a91acd01a63ec80691da63eb43848de480d301a4864955f1bbd1f66011802b1aed1c768498b3d211e01a473142dd8c6a2c6c11c86370a6a0f8c21b810503161a8c8a2809110da0b7484c816d1f3118d629784ef0d761adc9dd8535161219047ad81bf0b82222421b85df95fe320a2d4c0252abd13a626a94c485cb198c33280ba854f546c15382e489af13a428a44cf8c5a1112266c4bd0a251326437899689334bc487d911a890b1aa48d889f0871329e41c4900e880b1a0c33886a904da48521f6c31918bd0e263638acc86cf22d456142bf851e24ca149c2930e2d))) (q (q (ReplayFast.packedGroup 6 0x53ac37391c100ce08940b084090e350bc61ed9026859b0b348128621059a409407985d8859b0b347e180ff059a3f0c0798f01204236bca4886e50eca0c0c0f542cd82c63c0421a91ae841710d428b4139809e10242088b211c910326064901d204610b46d783cd0f66032480e804f0272365c810820b028f144c25e8daf29221b943b2931326be407a09cd0251b2e408c064901d028e04e47e1414781fe03cc6d78f01079a12341b341398192407460d901f027236bc1e684ff097a148481041398192407407a8f01204212341e28366819304e40a38f7501920794054829f82d23c020f2c1e5008a1fac1ab839d0bfa013c8b989eb2876437c9ee829f05324ad435d93310b7616e442a8259202d07960228357073a1fac00a805d002620a457c8f8f202a45cc81385bb053e36ac9ee81e4819304e40228357073a1fac27a93ff019204e402287eb06ae0e740a38f75009e007c9328057023e0b344d3872d2052408c1c389a72046013c12b808f046608dc4e78d7f202a406c9c382f1154624621c3cdaf1fc6102480b920f0dde1e346759020859b408c0278281204e45f46d783d7126e24ec25689392996250a0a3c04f027201143f58357073a17f402d80ab24ca07fc1668147103248f486f8c20828f04e402287eb06ae0e742fe8cd319aa13d40a342cda2fa043a0ffc141030504e605e846b2042408c0ff83871e020eb425c8daf059a0d5c23d80dd01ae043c504889902ea133c259879f0dd605a4a758be126de04e2267c489091a0ee421a902488f70b341ab847b2042408c0ff83871e02334c293851d1f86409421a9457222a07ac022805b028202ac98b92a6859b12e46d79021204607fc1c38f01075a11ac80e926708c6149c1668fc288c75244377878d0dd61e7c2598bd50912118a25cc1ff085b013c10543ad809e0f141e9901d1b5e011402b4387a04640841c383d301ea36ba1c3d023204207fc21690250a3a035c1d68387183510b6917926722310eb680f90251bde2cac9d494b6870f125c81280f30c410b360b48ded1ee907fe8119021059a07fc1c3901d24ce0f7c6d794910dde1e341d48bd5203e43842048d448753147481284350a210e1e1ed82cc83ff0b348b483c3204211ac02783df07b636bc80e9267196e00a4a4890e116421b9c80f840f0ed607fa166c3c320464084235804f01ae0b348b494cb164239241c3879f0dd653ac6d783dd01fe499c7e1852709710e1e2449524859b1a8c06b90271052013c1c382cd292e0e343788b2121c24f742078aae870f035c8138829204640841c3901d07c6499c07f8fc30a4e0eb41d48dfb097213c43aa8659099e448450c85f311ee10b42898fc9237e40943a09016899f109437991528973219c870840f27ba2d6a1d6d4d90b42407c4ba840b12910e1e06b902707864084027838706fa3ce41ee8e491b5e53ac377878d075a53643d6901f2052103426743ad878636bca7586eb0f3e408c23583ad0a2e409428e86930975118e60d901e869b0f240148339a922102c1a792490dcd0b8e1088b2283ff0d3c1ba41eb82d23dd20cacf5b169505ceaa78066805b10440164133a41a308409240ad82e6406a027d0210bae013c09980ad1f8605940b1901b0e763c02056c2e3203a021404480871aae405c9278e49013236bc027865b0cce16a48108cd319aa53ac3728c1703d61024206901f06b213a4a088f750ba606548f881351d6e02b4022801f19f2067c7f192cd202906560278087010a0824108820d1fc640540ca804727b207fa171c0850112021c6ab9017249e392404c8daf009e196c33385a92042334c66a841105c63dd48e58e23026a08241088eb71fc602b40218cf91a4e0d342ab92c085c7021c044924f1c92408420880851aae405c04c8daf0b52388c02786650cb6199c0438cd30412083417143039bda12f426a9313203d0b8e171901485874f7425c4133858604ca162c1631f850b0e027808705863c040b48f7506060ce2161c04f0586436a099d01b02de04ca063c1652035013e02780c71c9202547e18709092e1572099c4971e01013e162901d026636bc0638e492042025c80b87090b5202241ab91db077215ec1ed90270c66013c37687c327ba16d2162d023026636bc0638e49012a3f0c8108527012e405c2d4948f0dde1e342ed40c788c6407406380850112021c1628fc31aae405c0998daf204616a481094eb1c461b943778209042208343b2878d1fc6405467592532052174c2f1872b203d118e06380850112021c1628fc31aae405c0998daf03d716a47118209042208347f19015008e4c6c2b78642818f02140448709010e0b147e18d57202e04cc6d78023204616a48108409081a104480f901d29ae174c06390290c6253ac37287750c221b24aaf40c788121c24810840d203e104480e835909d23dd4a6b85d3010a022404382c51f86355c80b81331b5e16a431a9015041a118c06381ea88c70bbc178916b20350b160998daf0046408c38485a92042149c02686ef0f1a05847ba82c5203a118c204840d0e31118e2d4844320410b160998daf2046008c2d4804d0dde1e3437391c12042149c384841122122f54976853e8267408c38485a92042024c04c8e491f86149c162901d08221cc4097813702663adc7ba84631666407c25e878526251cc60498e492042) (ReplayFast.packedGroup 6 0x1c141ef8771204e15641bd40b780463adc0988fc301f20a7a058c02b005a3924032841b082101960118eb7005a39240158419203a40847b0841d0812001c7ba80a5009e334c66a806500f602dc3f38fc280cb008c75b902308e200c41e28035007e36bc7f194910dce1dac8d1837b1f22069c465402b80463adc0038f75005a3924811804f01624074015808128ee04bc5aa8dae805702c480e802d1c92013c104802b002200d401f94111b5e3f8c2e9878703e240540c481e90e661ba4032402b816240740118eb7000e3dd4052802d1c92408c027807d025e02dc7e181690a8200aa05bc00703d502c60168e49009e334c6c38e1b29ae3ce418e93f480cb5244810402b9e0203e46d74007805a392402f8023009e00ac812843109aa0244003812f25ee04a400c800d003602dc926807d00f6339c92a841d03de0c5487e82371dfa1cf2003d021204600b4724802b204a10c426a8f85203a0f140118eb708e200c4027805f0122019478080a30c921bf43828c170ee2438452c840906ea001c058812902860b12058c5d305de07ec0f6901480cb00ac812802d1c9252a4a2d802d1c9200ac81294a9029613548ca80b10862013c02f8091006a019420e835f19ce07ec4c890fd145501960158f7d204900ae0168e490056050c310402b80ca00b472483e5204200ac811851d09f2008c75b88670832106c80e8f6108e214bc4544065805a39241f290210056408c28e80231d6e04bc43384090832407423883c508861e243ce93dd097500b60118eb700ca00b47e1406587ca030c01590251b5e408c01180651eea001409794a9021901961af80231d6e04d45aa806506064072061c225085e01840118eb7000a04d47ba80f91e0205c48128f7d14b2135420a8514815b008c75b802d826e0012015d023203e008c75b8daf004a40841e9851d009a1b9437586ef0eea1e7c3c68443081200ac80e8471096612249a3846329b2174c1f1857b0b1640a428386148057408c810851d1b5e0f4c0118eb7004a0134377878d08861bac3cf955f0c560b0c6d7902320420f4c0118eb7004a0134377878d0a3a04e4178400580463adc8108173000a00b40528f7500b60714023842d1b5e00ac80b80ad204e0f5431987df10b62504104820d246240541bf80cf23f502b60159017085a36bc00281c5008e15bc16691f10412083425a402b885a0b3421680c3041236bc00280231d6e00b40528f7502e6408401591c90812103480f835909d240941d68fc304ba02b20e2c005044a05cc20080c39b5e0b348f8402d80463adc0158005005a0c0c2168daf29d61b9c8d180c304fe031423591f1041247242048173268e100402381c50ad210fc80b820d23f6405221fc5f1009e520a200c20900c2013c20089b114250b0e8078c1b087e1224161442d844a0012016c00500463adc01590212046407c206802d1b5e08960278a96805b0f4c8e44005a042407400283c520450016810901d00463adc81191090dea1c042388649000a00b20b9d02100463adc015902302e640741e28471221200b437a80050b6d05ce811862b2042008c75b802b009e0d5c112901f081a019c0b986fb07860f4c1e8878d1b5e409c223803b18721474a2b9024844b0d5c811862b2042008c75b802b06060894812851d02e6557c2048daf21c200ec1ee92f2844b0c0c8108023085a3f0c1128daf07ba05ac085442d86060d5c0278065152e36ba032c05f00463adc01594eb2392102427480651ee910066d78fe3262a405a1d6c0231d6e04dc11243038786013c8be82cc82d7125c60d40658dce47040118eb7026a013c0b6816b204a406c218835126a2019211dc409081a0e740208e4884730d5c11c83b9086a306c80f90211b5e008c75b80250a36013c811853507a60134377878d08861024206817d1e72392211cd0211b5e008c75b80250a360f0c1ed804d204e1bbc3c681399052013c2248a9f0c5a405c48a90288193524490b8bd4815340748109023078a008c75b84710a36013c6d7949108c61bbc1f1878d17aa407c02f835f085e5364048858b0b8240a441b8d45202e102411982592a3e1002011c023203a02a4780902101ea04e46d740a9815203220f5c1611ee903260f58023203a032407f8daf02724082064c2390a6a032211cc30325ee2ccc80f84bd058a008c80e80c90a3603fc8108c031b5d008e064802309da11f435d86b7008a0c0c1ab80a90746521c8b983db2886409c41481e5a1be0382011d023060603241ab80231b5e0f7407f80f51e02133c8108535075a0d9c2848b3303d5008e810842d1c92008c0548357008a408c18180c90a360f4ca7586ef0f1a11ec204840d203e017c2178aa521c2557c11c90290c5a409c1ed8d7f03ca35041dc823b150508e628d804f0e5a409c54f90170472024223dd02307a653ac377878d0192146c221442da046408423d8daf07a655b4216447b92a60322216c3032042013c59090230192146c1e98386815302a478080ab03d510466698cd50fc904e618180c90a3604e4a4892171a890e1e2048442860703241819306844b08942d74065a02a019480b430382fa0322166d0211b5e07fe1e990228193408481180c90a4e3f0c0798f0120420324811852703fe3f0a064c2cd203a03241ed86a327ba25da0ffc04f02d207fc7ba42258046)) (q (ReplayFast.packedGroup 6 0x28b459b88650781032616a8035066e493486d80ff01922e7a011c023131501f681a82a91ea901ee189850508ed00d616a90db173201ec01a807d01931a8c6cb85cb00ae003401b80f1021501fe475892b05ae241201ac07b05aa2e6486d8a6916da0cec11b803500ae1a8c2e5807da0ae01f436388ec80fb1b1c9d14035806a00e4067407b97320b5419b833b047a08dc064813b027201ec0068d9715d501ee09d80c9067608dc11e8b9905aa0cdc354807b062a01fc0e185ff00fa047c9d7870c80fb0cec11b807b05aa0cdc18a823d01922e6409d807f038617fc11686a921b601f40a8889280ff0c5411388ff0d3e343c32d941680f70cdc19d823d046e032409d808b048a436c0de81331c8a01ec03f8ce302fa278498680d2827304e40a081bd0eb204ca0a0c6a9062a05040e1822711fe2cb20a0c5ff045a05345968bb50e1904ee5cc82d51b2e2e9a09cc043007a033e113814281930064007803f06760b5482b8b99066e436c5349555019e04e45d38aeb01921a7c351870d01c2196432b84eb08fe273c2b781bf25420a3a09cc2d51b2e2e62067c6cb20ad032600e8015001e0cdc18b81410da5031e83883471fbd00fe16a803f018e33342c88c5c818f0b5401f80cf29b6031c064827f266a2f44804944507da23140ad813b15ea372c425915301fe0a7491c8e0c8193031c16a803f019e536c82b80c9288a04cc34f86a30d06303c0ee90af0fd2008c089898a81932f4409c80c8828739140994139818e0b5401f80cf29b6066ca8580e70266003c722807b0d3e021c34181de8267230446182d71189032616a803f061a0772063c03f05aa032201fd4db05aa270c063933517a204cc8c181912652022c121803f063206d4a8f94c927ba26341af8a76807f0b54a6d89c3018e4cd45e8813323b2417c8c18087011606448228d2b23160834734803f00f601fc66e88df112215b48d2413385aa536c4e180c7266a2f44a018af502720b6c0a18dcb0276477411a800f002a006400e819b0d720c649779145026638c209dc027208a0624a22813b241d050e16a89c315ea536c063933517a2050ca22814703b2021c8c58319044e290c59082a0828f1ff416a800f003a066c35c829d063203fca1288c48287477411a809b001e005400e825706321ae209cd00902634f743bd40cf861a4cca064c30d2651031e19b91851841031697394dd008e4362061c3db240902de02087ea81631b3c4c24065811a022c1d78628809f00c4993939b0bee0eac63e40318e7e1f82016c40f129900ae0298b248047182c3048982800f11c44ad4005809e3f0c0158409005a40740029021000e407c2068e4913c633541ab8041006236bc1e180231d6e009402686e7234604bc6878f75014a0314235897d074500ae0188daf000a0f0c0118eb7004a00b480e9021009a1bbc3c683db204e408c22184450a3a00ac812402da04600141e180231d6e00c46d78025000e407c2388339204100160188daf000a407450a8005203a001c80f8065005a008c0028eb7203a408c2388031021a03ac003901f016240941a78daf004a013c7e183750ed21dc43b286ef07d2088ca7584bd1eea4bf472440b1805a00c4061402da042001c80f8005203a00c46d783c92922032437286e70a361d9401693130f1e4092002c0231d6e00c46d78025009e3f0c1ab800509120ee49a09021011e10d4814902520461474aaf862b0c62439c80b4005818e02dc0029021000e407c1ab80311b5e408c1e980cf204a147458880b122aa08ea067c031016e030e01180c2818f02dc0188daf2042008c75b80250812408c1e9804d0dde1e34221851d204a030e24b810c816f40840188daf03fe0d9a002c0310472030c05b800700463adc91a8e11018e392487d80050ad604bc09a8a4d024e3dd2063c0231c22030c276804f1f86334c66a804108421fac3f3804f1f86335433c80530e51030e28d80311b5e40840118eb7004a030c315955f2045030e06180b70e5a40a401180c706ae38446cb83b7073605149ee850c818f00c411c40c3a04202dc396902906ae001c80f8023077235fc91a8e111b2e08ec140839b27ba2b9c9cd860716cd02de810902700463adc0188daf004a0f5402686ef0f1a02dc780922f02721b7481240b78062008c071810c806308948119021000e407c0118eb7203a00c41a783c5081611c41ba8d9d0ede12f43cf93dd097612dc28d8489075102c60278fc3000e407c0118eb7004a0324026901d0dde1e342218409081a278c72440ad88725162054c30528c1013e0b3804f018d01962059020809f408c8128007203e008c75b804f204202b42938e4900b243f481480651b5e009406483d3009a557c80e86e50dde18c40208c170f1a405c1c3807f1af6087c10490151fc60624a284065815a392481190210a4e40940ba80a9009e016487e9029000e407c21a806501220d4411b9015202e20dc318878b2a861eac80e860f06ae0f748a340a9a046008c1e183c5203a48bc0854065800e013c92083511d5500b63bb84cd262500ae414804f0c6618b480b90ff2051001e0038f75005605b4812402b804600b4724802b0832408480e8065021a125c054814680cb00ac0168e4900ca01e40118eb72046106480e8471006240841e28f610812001c7ba80a501623f8c05b8649112e) (q (ReplayFast.packedGroup 6 0x180c917809705aa1a7c5cc40978bf2025c7ff816f1df5025e17685bf266101ae2fc84e70d4e017407f8133023e3c441f98ce700fa01c4035813b028218f404b8f81001a34220a0ccd7062209ec684406b826617e427386a700ba03fc08f8f1107e6339c03e86bd07de01c404a813904e6276c199946300d6025c13a868b08d253542c2863c827701c42fc805d01fe02548a9813309ce1a9c08f8f11027204ec04b90f3220207243d3810922a60fcc673818317d22bac1768df1183504ee03885f900ba03fc04a91530266106427386a7023e3c441f98ce707de04e431e8cd70ff601ac01e80910c3e04240c18be90a4504e62fc84e7153904ce2fc84e70852108c02e807101fe02541a2809705ba18f207fc5f909ce0fdc5498c3d148e46e42f482870cc6267c26c806b0931033e2fc842928c60d1204ac121291a01f635a86532239017609982fb0d6a01f41fb84e70bf203fc04a8365019e01c41f7805d0d4e04e4952814104664ef46ab8d83027651bc28b41418d4e0fdc1f78365064a1624641413989ce17e409986b500fa0fdc07f809506ca033c03883f307de4fa409c413b8d121a142e7413980ba1a9c100800f1b064e5c04885f909ce18f46ab80970c060e8429b839082671a9c2ca84e70bf201f41fb807101fe1af432990d303f22e4c1f7830b06a2431c06783f3175e194c869800f0bf204cc3018097154e162c31e4133874217045698536823f19c48db40958d4e025426d40ff8d4e0bfc26a86bd0ce23c42067c5f900fa0fdc1f9805d09ce033c3f7807100fa0fdc27385f907e6033c1b2887907de190463e80ff075e298207fc1a1033e003c27386a71a5e145c04b8df904d6180a067c6a7080e02567888651236d01f62fc92f109ce01c42fc807d0b460d142fc807d09ce1a9c35e82ff1f42116c18980710cb238ac17d8097012a535440785cb0a6e032415b8f6b02c23ef2064c9850da226aa03ec5f900fa4bc2063cbd72aba2fea03ec65127063e84038830509ce17e41a280950ce2139c29b8297197e059464c40718bf2139c3538315018e1af4001807d046208a403887a10c7901f603e85f909ce0c5435386bd1cfa1c4406380c904324bc2064c0030ca60c5438385f9045a039c0388a5680fb031c18a85f909ce1a9c26a83ef01921af418a865300063ed488e835100e201f2064c0c707e60fbc26a805f062a17e400c800d04f6267488e835118de01c411884e70d4e39f4388932e818f139c26e80c709ce1a9c18a85f927e21362063c3b30e223c4203ec3150bf208b4118860303e652f203ac089011e0234984910104bd00fe44684e8806b035401a807517a200fc6e580f51e6e032c09280c6807f00d401f82d500ea2f4403e80c9284a3f4c47a8a0f247a05847cf407d85aa00d401f807d01e6283c47a86cb121901f60248035007e0b5403a8bd1205609fc067807d0d220b6c087923d1c6101f616a807517a200d413f803f2056033c73491070dd61d5c03e8a0f05c101f616a923d00fa365c8a840cfa37e43cc80482090a02483a064c0f3246628ba063c1691f3d01f601a82db0ef638c203ac03505aa4cd4610924d264a36ac0c980430156007c03e85051416084c04b809b2a3a096403a81270856513c25383fd072e18dc3518a550ea501f601a803f00fa417c80c82a511ea0cac486407d86920b549268035007e24cc47a8a0f22a21b146cb8930806b00d416a8337194a076c03e893317920b5446a899521b6365c62986a30d3e172c2e28657128a272c1f3833a80fb00d416a8337249a032c13692b121b6308403d80430626076c354955500fa03d419d80f3264609145b78461144a03246cb80cf27ba263449889870c1a031a067c59707cd032616a8337006a09b435481db249a032c86d807d01ea03cc9918c210086555418992b116de1184512833b048a01ec064813320e1032616a807d0676091419b8035249a03cc0648fdf068e0afa064c2d5066e00d413686a903b64934065807d01ea03cc9918c210086555418992b116de11845128023093616aa03ec2d5006a0cdc13692b1249a0c4c01f92a31516091406480cf023e0ad43e280ff00fa0a44011411f819e032416a8337006a09b418992a315160914958924d21b6308403d82ef007e4ad408f813927ba2154485901905523c8209cc2d51d3204ce365892f0c1624aa08fd035209a41c403e82d11ce9033e06482d5066e00d4189826d25462a2c958924d13aa032c65290db184201ec02181db0d5232041c4810f0e1a26dc06781b703ca4f742f0842b14aa15bc2b688711a462152067c2d5066e00d461080c904da0c4c9518a8b048a4ac492680cb0086076c01f9555019e0ad43e293dd01fe01f4011854d080a43b44c681d5271a2832067c2d5006a0cdc652826d06264a8c92680cb15164ac486d8c211902043c38689b701920e2412289d500f6010c534803f038221943e08197019e2c6407f807d00460e0c2e8943c81ff23d436a8908819f24d40a78a1b10c60aa448440c985aa0cdc01a826d25620c4c92692a313aa2a2c0658ca521b6308403d86a905de00fcaaa80c91902043c38689df136e281c55e8e7d126a0e6c82490651e8640c473582a905a1032616a8337006a0c4c13692a315160914958924d13aa032c86d8c2100f6010c0ed8a69094e0324087870d13be) (ReplayFast.packedGroup 6 0x25c419883f10721a6442140bb803e4f64a8b40a99fce07fc00f408b82860f741d5838d22d21164654934706fa04b455680530cde022c0548019180a344c36940a988b232a48aa9169059e1f544a88dfb003e145407594c3021202ec30d935301521db2045c01501160cf46d581c282872ab40a1808b0675050e556916922aa0eac0a183ab075e1164654805307b60df49ec8ae30061050e8c392bd1e720d44113412da2d22ab402984590d4a1aac32a865d0cc21a9c356884526ee4bd4096918922aa050c59082190461050e35286a725ea050c10cc3dd0c99016600a805915921abc334421580a649e493f86b7071e27cc00f420d8ce6003c48942058bce09dc2f5420180a619bc9fa40d39702034a01dc48700761c920ffc127224d07ee28f872083f3302c21a91db0b861f4a0f6cc1b084907ae3178b8e83cb158c3ed41e181ee052424e41db88c22dd20ecc45924fe0bd424e41c98ada4a6c0df41c5877a48147c941c18b16164452841b5a40a0f3a0d0c67f0f49067e00c800d227227720cdc231007234920b9c17329c9065e1de83bf003a07820c8c181257106268e8937882fb31343fa8a0a82f32324125891e82ef0de435141738032004c1c08a4c8017005400581bc82cb15143528a4508ea05120b0c4f10e1d056e36a8b8e82a31b1c5c740cf819e220a0a7c54b0ebd053609f871e82972ab482b414786be10bc90487d682871a9c524414187c222b209dc5b1095104e601384d125c904ce1098640824317fc320411f862a274208dcaad12021dfc4734115849624ca083c98b00461fda07fc2eb15e9039664586572285033e02289e4815f1514a4f40a589da2f3204ad3cf0df1020e22d835a807f00fc27180830a6d01be43d828880cb394c2b9403f807e020c29a403f80c600fc2dc806e807f018c01f85f717364402031c82f27c500fe04a803f284217dc00a800b0026005c02c8085014a019402b806300a620ec5e3839d177e3e3a031c03f012a5084052882f14ce17dca368063290218f2031c0590b724f740314065807e17dc2e380650c7102960468518812f2104424860d10850256a37808381064f8a031c82910221fe4421883300c620e2041c5f70b8a00fc3be86250b5a04fa03ec5c5251101de354811e80df171c962403f8bee2be40378b01007e01bc2a28b31228900fe336803f09da29cc2a28115042a18dc17b406fa8de00fe0378b0917ca00fc2a28df5077d01be037803f00ee171c60d407782f201be2a285f7007e35b493886190c6e342c2b8403f8a8a00fc037807700fa49c41f5863712d901f62a285f700ee4f3c03e84e317d22974299407d80ee01bc01f854500fa204c10e407d8a8a17dc1ff8f8315f64eb4083857680ef01dc5f28b09253901de9388af900ee1aec53f40778cda17dc03790390a8a0fac041927100fa00fc41786a5178e26b403b8b9905da025440c9507122e4f9204ac00d00362aa469e407d8cda17dc0379039007e151457c86a504e61a3433490bf1a762cfc4e28083181a54442f5927112da07f46c9863714c64bac17c8333135a01dc04f803b007215da037caad00dd01de296807680df01f401f8337015e49c403786a50cda051493b836300ed01f62a28b9716124a0c59b8c4d110900fe2a285f7007e01f40db9453012a171c31c9283166e05da04ac03f00fa06dc2fb806f10c101f62a2803f00de17dc4638576807f17dc352854504da047c189803f184203942bb8b95051a1a34548403f80fa171c01f86a50bee047c27190e1027e49c203ec6a515f2151461f85f70c3a047c271884f0ae222141028095264a436c8e98640807f1a9457c826d0a8a30fc2fb861d023e138c427808309d60c4c2969417143a00fc894809700fa1b143688acd15be12bc4594097905e4f8203ec6c500f9025635285f7023e138c30e854509d615c4894812680fb20bc3e48b6880e326f430689ba80df41545f2404580e217e427386a7023e011403781bf155219b473e837726b601f426e8f11127e136492582fd0cb211842b7825b1116033a03ec4e70d4e011403885f9023e01bc0df8e7d00fa492c2b783a5237e10a203ec07d09ce1a9c02280710bf2047c0df837707de0d94a0081bf1452145c63e866d174501f62fc8071008a01bc35384e7023e06fc1bb917b00fa02546738f10812b01c402285f900de1a9c273811f037e39f49ad837722f624fc5f4850b077101f6269856f1be501be27386a707f6048418b806f0d7a194c3e84045808a0ddc2738045267e4e6c03880cf008a252c9cd929c80d7236c46181a71205011603880450d4e139c2fc811f00cf26ac365805d87f22602022c5f909ce1a9c02e80ff0266047c78883f319ce01f41b283ef008a09cc03386390b2631f2033c4e700d6180c1ed84e70d4e17e408f805d01fe01c409983f31e22339c1b2807d008a276c94982730b9e162431e91f728de2eba022c06b09ce17e402e80ff02661a9c08f8f1107e6339c038809502720bbc25e84090c06025c66b87fb00420e2c022803b0e5a16b40c2813b0236019c75a80a51add046e7b48d91014b0f544294067814a046c38986f700ce0584719413b9f8205847b640978bf218f4038809721b6474a04bc5f909ce01ac30186a700ba03fc099811f1e220fcc6738071012a04e418887fb0716196c2fc863909ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc4b48c4d0c8102fe10a8127040102e610a866d254202e432b85450d420bac02740b9842a17fc2b990ab036e013c57c80bf082e0faa05ac03f15c9019601f953b0235018e10a803f0bfe018c28b84390c71013e0278063007e082a027c6a9042a4cb42ff866d00ca02d46b082730582198c2a3804f022203bc0bd404f842a4cb433685ff016a09cc03286a91ac20b042a18547009e27d205ac065042a17fc05a939b009e54542a389f4816b02d410a8120816b06e418a821504a6084c545866521560d5c19d80de80cb0c5410a85ff043615cc855811d00ca02d4445865b0d160d5c1dc9341011e18fc1098a8a816b047410a85ff1755019610a8315265a01940ee8273175901962ff821500ca42ac18a932d016a53e4a6d835701bd02d610a85ff0ae6028485586a9265a19b46b082730d164b3c56593f9017202d461591f3021904762ff8215043601948558573062a1aa41bf811d02ba4fb49f780df098a4f6405c8d93259e536a08ec11d092a05aa08ec215043642ac1bf85ff00ca15cc18a8123164e13149ec811d02664472091c215043642ac1bf8219024629a41e041238436527c64585ff042a0194788932d1ac2131409181ff02d5048e091846684330854855837f293e322c2ff80650ae60c54354932d0cda4fb49f7827112e613149ec81ff017219a434782190591087601f828b01ca13da10dc21b042a17fc42c421b8a8608542ff8c7c84330ba40b54215807e5002106cd791ae21b0c6ba4207847e4e5461840bf8bfe151458781f7224a02fc77f41d3865e074a102c6cb029501d62e28075049908062e285f702fe4a744fa83b1224a31f20ffc3150d52480c01f84f683eb0c5c4c841ef8cda2ca2042c08522f904564c9811511b10786044917f080506f61cc88af090106be21c8516833f4ac425183531ca9066e1a08b0a8313316414e418794d2145a03dc33721b601ea0bfc3bf1a3e29d404780890e5d05f66408089077d05ae01f8bae828723449ba412f984205f499a40dda51a037432c865b09021aec95d412d96fe08c2094cf770335049e99685f7275649b4129863a81f3034c6a940eba53a49c2028c2eb0d450036006809900a203d40938fcc80a3003402880991f9a026c0438f7701d603e4093c1631e5d03e684990950a4e059c84c922f02d642241e2871c81d74164731820904223a348038193037a49345a0400d801a426407580f902e23cba075c1671f99003602b80371d7e45f48448c81200e00440068f7701d6302c24b94571e5e42542bd80e901460014324818725b61bf2075cebf1cc604bc0bf81351f32049c97b8c0b246a060a068c21b263502bea3a8b3e8153172c42b409783124e2a045c6a913e101663a382288027014c3b080130e523142018cbd324fd00b69008230802704b48b48aad00a6116433791551952004c323937724fe499ca6386b7019a00c40168b85074e22c4466827900b208c41068b210d0a1a24a318af280b30164692819510ce186c527402d88b232a48b4915513f2004c9bb86b7155a014c1d3927f24ce00c487080cd298e04b433793dd005a1a148fa91431b2e06540f089f701760832016cb9905da00b2018c4590026531c933916900a600c404580af0e0e02a2018c01d0061022e04b801326ee1adc22c8ca922aa45a402989f7011629f40fa80a9874e22c2045c01324fe033422c94c7025a2ab4337805985da1a148fa819480271164654915522d22ab41be801300b213ac272847d006202a404581ff10ea1452054c0eb2752007c5528b470ce9022e1d7808b00b2139400985f506fa45a487c820521c20eac0f886270bc9022e02c84e509d6004c556808b00b6017c0469523168e145432b867512f5022e8b4837d00260164272803108fa1164654801f01d607fc1be8459195245a4009805909ca00c400f80eb075e11f427585f522aa21d43868f83011607dc05485e5236625ec1ed850f04aa51e2054d0f92a820b92045c5f500a6444c5558889290a43e2018c5f50aa600c202cc201002500c60fa82048027004c045837d08b232a40298059002a02a44f48030815303744b54031806206bc22c83af22aa45a402c8013195204b4029866f1b0629f435b85fb09861f8204bccab0fc100c6708915522d2004c045812d00a611643378097041a0f6c2fd8030812f45a426f92f527ba2ab4342814280b345a400993dd01160df41c68369155a014c22c866f0faa02a4708822104c203349f6827d075e025c02c40a980260df41c680530152332445f87070dfd02a6009808b06fa0e3422c8ca922aa45a455680530cde1adc23e89f314fa085406880eb075e04a40cf80a90d0a21d49b041298d6e279c1038087102902a6075805313e6116465480d122aa45a453e8aad27de4f640f78ab5107a08c49b08c6f21cd004e045837d071a11646549155025a2ab4029866f002604a406f93d912b2064c05483af059e067c0d7c685175d04a60298aad025a022c009837d071a1164654866f0252442c1d783ab0aaa294c0e14129a2aa137c0d780eb019a04a4a3c41ff87ba04220d7c68522d2455426f92f500a62ab4096808b00260df422c8ca9003e06bc9ee81438ef62e641768a0120e9004e1be838d06d245a400a80130fe64fb433a83af02864f7404b414388b219bc55986df04c209f204bc8290d0a) (ReplayFast.packedGroup 6 0x364c12185eb1f0e3dba034c06127260f0c315866d0ce201a40df820900ea01ac672806107864e4c31580031a06559c67f406b80c20f0c9c9862b000601aa03ac6b10d66108c29c80030cda1ad433880210052307c6338c41165a058c653406b99ca33f2034c02700d201ac03a80610786013437686e10dca46749c9862b18d2330c66d816902722a6459a8c8d054633bc9288d2080d301841e193930c5634d42928448802f01840019393104e0f6c2e086b10c7a01f40228435078619b4335866f0ce201a4a6c801715ae009c02686ef0f1a020c15b800300c20f0c013804d0dde1e349c986b10c7a18ac359851b0a6e027403a84491a6901d603083c3009a1bbc3c693930c5619b4335867100d6559c6628ce504a2082403a409d98d205bc0f38d20810701841e193930c5634dc6a195671a7d01f6022843500c20f0c9c980030cda19ac33786b10ce2125c413863d00d2063456b8017003603c415180b912c6079c0624061a7262474030807d00061ac4413863d0e5a549a03ec061123a4e4c00186b1104e18f45fb83c50e5a2fc2030cbfb000619b433780611a0a34dc1cd954906ae1024612878105c6331a030d56512390116022807d01da0184aaa407d8c96112a035d3930c56000c6818be7005e33fa034c43721ed0116030939300d6000c413859f0cd619bc03e808300d2256c544853b103e2534335807d151226546a5867d0cde19ac4ad844f0ce223bc00186b10c7a1814413859f0a0631944b78267008a2462034c003104e19c4336807d0d6218f433585cf00d24ee2041c66d0cd61e0a03ec0030d6218f4413859f0cda19ac30b85c1123a1e0c335866f00fa256c4cd898c80fb19bc362895d0276263a035c66b29de2592030c6b30c9619ac33786510a5e0184071849d056d018603086b30a5e31b4035955d188901ae335867101ee2e6468b40618d6614bc030807d17fd018603083d3010655b4035408398e61acc29786530cd619bc3388b991a360bb407d82b905764bac9ac888e80c3000c335867100c2341c6398b991a360bb407d82b919620d0c696407d8a3a19ac33893c717b22fac07d816717bd01ae28e93930c5619b43378449088e0f0c1e983c50812255a030c6710d6614bc28e866b278e000c0308bd917d603ec5ef82df0572554a030c51d272618ac1e989a080671b2c4904027804e2fc40198be2800701f4030806b0cda19ac0ea8003231501f60358083013a166403e806b0106193c32580c701624d0c600801121d5031e04e806b0106347a04ec07d00d6020c336866b013a173c16c8c01017f026c51c8056813b0274058c07d00c201ac041866d0cd619bc33885d1000606fc0588be3130a26bc5fd40b180d6020c04d8057002247141dc409d80fa01ac336864f0c9619ac338859d013a30040ea93dd000606fc4c28be2813b026c02b801101d101f6041806b18361acc358809d00fa34ca04ec09d00d6012448e866d0cde163204ec08300d6306c359866d0cd619bc35886710ba2173c0018d6d037e0274699839b0162032425840b180c201ac48e80830cda19ac33789b3137e26e44de813b136901863368671041206fc03040278052009c660407daa92108a030c061041201ac48e807d016248dc7bb8c1d18460f1461240b184120184058866d0cd619c40648be2816301ac48e80830d6619b433786b1013a308c1e480bf18390276035866d01061acc33786b1013a306caa48423126a34d204ec06b123a0f241e9806b2a9234da03ec06b123a01f46a38c291eee3004aa4809c80fb01ac48e866d0cd619c49ee8985182233147bb8f7e80c30824030823300d6020c359866d0cd619bc33891450a6e2c5c0588cc680c31acc03580830d620184336866f00fa02fe699839a80fb018403580830d661ac403e8d3300d619b4335866f27ba16ca03eccc1041e33b2035c0bf0d6614dc3358af300fa01aa03ac6d1130901ae33580df00d601d205ad141175d01ae05f83c301061acc336864b0ca619ac3378671046e02d40df806b05460b2c41582d30a6e03dc06380b9856e02e206fc0030fc102fe05780bf046e08d432986b50cd619c4062806b05da000c6868575061204c2062c64b0ca6487205fd1450006439a05ccce10272331a05ac003272501ae338866b05da2e6433681bf197a26ac035857f00ba0ca468640838cd6020c3f040af8cd619c45cc409d879234e2041c083000619b43358671037e0bb45cc80671979020e03e80030ca64bac8fb896312c101f611a800300eb1acc8a2853712c1018e2bd85cc807f00fc5d7804f8b8a4e942e2873f18a605fc2e285f718a6018c027857f238a0394468809d05d625b463e4065979625e2031c5c50749013e03e82150bfe15cc1348e3d01721a9c3368157007e02bc05f804f042a17fc2b981b700ca42ac1b481a5016a01d48fa869d066e1a0c04e83a5189a44940318c7d10ea3f5438a8a23147e127c3648bb90db501d60418eff225203141d28075024a138205cc0af017e08542ff803f01be13dc44880b90d3a1a0c4fa40df8bfe38f42428d2281731a7410e8b48815f08542ff80af16921a72057c21521560a2c417847d18a60712027c2150bfe15cc0db866d254202e402784f109ca02ba05fc5ff017e0cfc05c40bf842a42ac39f8c53017e0dfc3d6877c817f08542ff8c530ae6)) (q (ReplayFast.packedGroup 6 0x16c02f81688463088410e8d970fda0404a37422d88b21a148e282590e1e32ac0bd80f7031a1272114c1031b2d08966ae81b50f25088e46788c51186230457788d2844344fc39f83db0c8e4dd210ec49508b20a2c342821d26ee49e41c2947d043f03dc6cb41999b4235640da8198843b013c10dc4eb26e908662df9374802f005c29740ab815653c210ac089011a2ea2109c15903c908461a2801106b22662107c0ed00521b32103c17b02390806365892283ff04c40bd848083f70f6448e41f1879224720f3c3cd123907561e8891c838b0dac48e41bb888224720dcc3cb123906d61e9891c835f0f5c48e41ad894a24720cac4ab1239064e25e8518831b12f428a417f897a45da095c4bd0255005e285801682f7139400b417589c6005a062c461002d01b603680c482d705d40fd41698a2e38ac28a40b5a65e02d2083c57b020d059ea9183f081d3257448680e911e1057e47e82d711c9057654d8c57151d05661b7891c82af06d448e41478dae248a09dc10101f6076209cc74f0915048e1f18122826f10ec48e41338b4a2472098c45b002d01be14191cf00dd049e2fa854b03e24f3c311824682470f3c48e40958bea08a404a822e82433d6c37f411d89b2005a077c2a3064e2442076c4a1123903a613f814b10be104c228844f002e15e44b340e59b3612fc6e740598d6e2c32001c00300b1037e00188768193000c64240c78006051a062c003181102e60018a4a816b000c0ca40b180062bf2057c0030b1d02b60018a72814b000c39c40a18006301a04ec003140d024600182948107000c5bc407d80064a8203cc003262d01d60018d8280e7000c90a406d80060d8a035c0030d7901a6001866880c317b40308cb926e901862f68bae809b16f4522404586d227f2016c43d123900a61b8891c804f000c052401792e21b2c492400787ba4812001c003002e0f7c0134003923a00a400380030cda19ac358863d009a2ecc0ea8d39078a351a014c66d0cd600b4014804503aa3532022c029005a2eca014c007005100b600380030d6218f400b83df000e353c0018d0503d63532003c01700d60f7c0038069002e011435886b5020603f435984331a9a31dcaab8d50800f167c00b80450d62001c3368671037e040c001810500d64f74335866f0c82258c2d0895b257e0ebc21b83dd005a01b48ea8a1101820adc030402d80d2000c358866d0ce2001c00b81bf0d6a00e4923802d0d66108c039886680d3005c02286b10d6a001c3368671037e00e49238103000600b407e80931eb60414050864b0ca643f4169806880e7001c00b8039008a491c0c986b1020a1ad43368671037e040c3598159000600b4049932f1eb6194c32884d901220914127406d802e001c35886b50cda19c40df8039248e000c016809304de4d1a003c06d00d64f7400b866b0cde01cc03a83df07ba001c69c407580e601ac00b83df1a9901ce036806b27ba005c1ee807300f2167c00186b10c8219ac337847100ea2e1c65d8633198901e629c84890b3e000c358864127ba19ac337867119fa34d431982b71ee206ea03ac66d0cd619bc238855916f501ce2cf80030d621904336866b1a0a331c6a18d370c6615645e0406180c2005a036c06b002e0f7c03593dd008a005c359866d0d6a19ac3588103186610cc4bf855907ba3102035c01700061ad4358806d00d63ddc118406daa62005a035c0171eee005c022810300d624749ee86b30d6a19ac337815f00da01cc03a8c991822331c09b8a410a7101d69ee866d0cd619c44c24073800630cc61d8211000101b648e80170cda19ac337867113a6271c264837124f63102035c045020a005a034c017008a03f4335867126c101860818c46808b02bc022404d802e19b4337927a808b005c336866f1a2e013448e8045078e49ec6884045809a0114336866b0ba23472026c017009a0f7c68e404d800633ec68b8633008a19ac3ad40459a2e000c4138d19002e1cb41ef8d11005f0f1448e402980061ac431e401780c24e4c001866d0d6a19ac3588671002e009c2e0863d00520db46c9807d17c500a600b8bfb17ee000c35986530cd619bc0148bdf0a6e149c01782df2aa64bac447402f802e00a45ef802f00e500a69c980030d620184013863d0b820114327866b005202b4a9180b5133d00be9c980030d620184013863d0c9e170402280ad2a46267c24b9141035d00a606280172aa5009e00188272725005e03083c3272618ac00186b1104e18f42e083db002e34dc6828d430052009c663804d005e1bb469f86e11532081c67a4027800634149c98061078618ac3368671037e08246724017802e122403080032726209c1ed86b10c7a19b435a866f0ce214e4034806b004200a40138c1f188206fc997806d263d01ae0348017091214e403080032726209c1ed86b10c7a19b435a866f0ce201d40df932f041201ac041931f00da010c60f406d80be01e4036899f268d020e9c9862b000630ec44a8c4480eb01a4030939300061ac431e88270b8219b435a866b0ce201d4103807d8452032203ac069002e122429c806100064e4c41383db00fa01143598c3318aa05a463f8f7d09aa06b43014069802e12249c9800300c2209c1ed807d010601841e180690f121ba4026939300ea009a041c06100064e4c41385c10d6218f402284350c9e) (ReplayFast.packedGroup 6 0x56a060d3e3252603d41b480c11ee203a2060d3e306d203d44789293121a052c0098061032213cc1c9896702e645f442f89810182079446c802712360cdc5e88117017a049470f4117a7c6004c5dd81ff089a045c0958ca104563e7c2468edc824b064403088090702003c02b89fd27c61d243da893306d2030494c89890daa314c5c740c18026167c04f4045a7c6217c13f814b008a04944ae8373018203a440d86870c8a1a742cf84c0808b4f8c13f804512ba0dcc94980e8808b4f8c275801312ce24cc36a8b8f008a314c4c4929327c619f429d8809126609fc0a5890d04ca3aa446c807d0bf62f4405481330ab6468409c87ae824b4f8c275880912664a4c48686d5171e011462989891d5223642fd80a90247001c00992050d2d01e603c8946821f33449f1410b854e23ea083c03312b903d69f182eb00450376027815a81b729ac9f140d18aca07ba038c071138101de0928d9e808742cc25f8fa2804754ec011892700461a0201acd9727c5008e9f180db01ea008c19080350d46172434f865b01ba4cd4926831300860344548807681bb03d45e88022806b008c07a803d17a1008e9f180f501b6365c34f86a30cb61a0c07f803d006e0cdc06e804f0ade2f6c51e8a452576008c01a8dcd03ce428206ed3e31b2e03fc01b869f0d0603d401e83370caa03740bb8107147a0272083c39b126a427c6e481b5213903fe07993e28047008c083898881eb0b9c9f140dba7c6036c079c8d11719036e9f18d970d3e317c3418a3c806b00d483c40d58d3e4f8a065c0cb09fa257a065c4fb0a0625e201bc03705d64f8a01bd3e31eee00dc18d80ff01aa06ac640819f02a900de9f180cb1902015c01b818881974f8c6cb80990112032ca0e819302ea14da065caad007a0cdc06580f5254e3b9a06cc33717a23f52065c09901122ab408580f100360ee2048c6a327c5014602893e2807b4f8c02893e3155a00f417580f280f7076ca0b404da7c616fc6cb83be807b4f8c189826d1b561aa455682eb257645640658299007a06dc86f856d0ace11d403d8091009a2a3203dd3e3062609b495d86a9155a2a44691403da7c60c4c13692bb155a00f454893e30d520c4c17581771b2e09b414c830101b500f69f182eb0d3e4f8c189826d25760bac14c8aad22b2024454580d901a201ec01e842681e731ec92680f501e62e9a06dc52f10ca07e2048c0870e1a3204087407b84da0c4c14c8aad00f604ba01ec63d27c61a145ed4007a7c6004c01e869d0d06196406d8091000e048a06dc21b007a1adc06d812300aa38dca0c4123a7c6036c01e869d0d061adc10d80130c7210dc65640dba7c600f434e821b0d061adc0098a74816b06fc2a780b527c6172c0df825901b63fcc6d68ff5069a3fc206dc1bf01b60d2c49340db8a5614a480840b59f763edc6d2834d1f7100f69f1803d0b96086a01ed3e309e2004c35d86b72526037405a821b009e036c34f8659007a02441cf847d29ca2b5c0a08aea81b74f8c009821b18a602d434d80db0186024206dd3e318a6004c3568667016103369c586d516b227341098a7a816b13ac9ba93e300261adc6298ad481234f8c9568fa9016a02440a193e30d3e1a1c341801302fa036a048d3e3016a120c23f86ad255a004c08180cd013e1a6c04880df807e4dd2066d3e308fe1ab4241828b07c61a6c04840b5a7c6120c00980b50d461a7434187e30206055a05ad3e301ba4f8c066847f0d761adc7d492ad007a004c05a86570d061a1c34d8a2101b643ac09440db8b4e0efa05ac0cd08fe1ab400980b5015e02c205ad3e3019a004c241847f0d3e2f6c60d803d1f520b5464386bb0d6e1ab406f8a7d02f602f495682630cca28842f281010ce60c1c9ba863d13f2313c9c5859f050a1d243da80b51a2a2bb458381591e1902d626680b5028e06b444340cda55a4f8c2e59374807b4f8c009801110160334668838f090600dc021803d024601642e58bc5078103369f1880b0d761adc0088013019a120c021803d00b208bc1dc83bd04660224629825e819b4f8c40584eb0e2e004c90240b589f6051a04fd3e30d3a1a0c0ab4095983601d203cc45d08be37ec29e40758262081a02fcd731d9e06bc769403184b2027a009d3e300261cfc93f83db002649fc02f8cf3043a004c655805f0d0a076493c817b08b22b846c7927f29ca53c407e813b1c2202240188199189d017e0098e110e2d016e7fa81b51b59004e556805b00be13ac242801280bf016c02980db08b2497406e821d0d0a017c2fd870f02c232ac38386ad02f611f406f80f7116212741d8818c80bf087406e805b00be048406680db08b2497434283b5043e127403a814908f201e49bb407588b21a1410f849d043a037402d805f02420ed46fd83b7019a036c2a6805304422ab405d833721ba02d403a8095031a05a40bd934726ee1804155822e82d306340bd8168824b376c25f8de280bf088410e86851e29016e02d8259045a13ac387405b8d0a1a7402f822900b5017e11884590d0a05ec65580f7093a10d40c6405b9b2e0874110845924ba1c3c2e693770462033406d868501ee314424e83b5086a016c02f8079083204940b4405f843a088406e84590e1e173407b83b504621a1424e843500b637ec9bb872d0b0e31442cf81bf155a227c03a82f7052e088c1128e4480b7))) (q (q (ReplayFast.packedGroup 6 0x2245e28017008204149c4833b0056039402181f10e061c8c4a7404390c63b2c7f28e6b1f4a04d445e4015803a057ca2b83bd002a29bc06f853501f600d200acaad003a057c1dd808f28ae0cec1de812b253a022c018800f00ae152400c80691ef6005401e8037013e03840c18108806f21f429784ef00f5005600e815f077a1524556929d011604ac03480c507763dec226808f28ae3e3419d81df007e2f140a28031001e015c00c817f006e035416a80150406068c0d2856f036600ac9ba8f7115b628d45d8806f0e961e5c021847303e2280a021c02f036a1de2015c04300ee079c0274015803a006400a88cd02220564300802b00a6107c0354037955a00c4007805700a2024200bd50729e2005a018c01d011200c409d83ba80632ab4018818902a6001416a801901ce021c00e800f002a4f64069859f0126078401b808907760ee403680af022a045c06290db018206fc077806703ae40447dd816b124e03345d2415381ce00c404981e1010e054c0b18019003a003c00a93d901a6062401b808907760ee40578117018a045486d80c1013e06fc07781db00ce075c0c2817c82c700640738031003a003c00a93d901a600dc07090db013d034e29b86bb2a0e505a04fc01d002a003c0694087810e0cd40c481530062024c073801d0032062c08180fd030e045c5b9809f031a058c15e8f3482c700bc79b81631fa5063679981631f9d027e51f809f031a0c8c0ca8fd902c63d0a0c6cf71143a0d7438a418b8112007401a83b8831303740c3c01d01120eea0bec8a3026e06ec4524153800e039c29b93748063022400e8031077503be00e800f002a4f640438019282e2a2ca7881fd058d020e077832714d900c6018813b01ce20049ba40318062037402081170276109a018c0f501ce00c400e80890772124c24880130032003c09d810901060382018c089003a0ee4009801d001e005400c854d0252022486d8a530276039c01880e10212125c29a9374821f36544ec4031803a04a404490db21ba04ec0738031092e020e959937480631274084808300a6054c01840838112020c26b806a81cf060407340e5805e06d40728dd481cf022400e8177077503460738922814306ec5c74045886a199c24880a08003000400280f5008a040c5fc817d030e06240658131021e0fd40688a1e831300040028101100254f20c3cf712a7905f600280010202001c29b953c82ef04ec9ba410f808a001400080f70202043c7eb81631e81043e0028103021e05dc0b18da682ef079c0b18fda821f36240f38f4c813f28fc014886880a3027c0288c14819703e404f40458196000400280652a7a05dc087804525bd05de092815082e710d40b4c00700260f0468583608197032c0004043808642e20b2c21927c5058646893e282bf12549f1415b82ca4f8a0acc29b27c5055614993e2829b062c9f1414b976e4f8a0a4c53127c5051e14593e2828744fc9f14141a66e4f8a09dcc5327c504e68a193e282631a6c9f1412f8d0e4f8a095c68527c504a634193e2824b172c9f141178b764f8a085c5c327c503ce2df93e28197040c00240558d3a4f8a022d3e30e7e208a020c2e927c500069f180010082172c5c6404180ca4f8c02a8b8d008200cc02284890002001417491431d9e314c32d849f019603cc0858e8901fa4b1c6568ab90615042e244848d04163b42079d3e3171a00046298ecf000a0ba402a80450912061c5348ed1195a123407e8e8881970cdc1918ec280ab4f8c5c6804509123b4c4148001000a33440a68823020a01544009100808b4f8c0008045227e248c02fc6cb00c901165c7936301f2257c363804480834f8c00981ff008214c426680cb1da10106000800707b6121a000d3e302160d5c00094571da2001402f8ed3022a35cc079872d1daa01943618ec305d229a2000c10b0002004c00381ff18263b4429780ca80034f8c02f8ed30b223ae42dd85bf0af6042c08a8d7306ae0e843c0839b00823ad42048001039e3eac75e872704b24704104921e822b4f8c1ab90e9011235fc90885bb00262dca085cec9000a3b3c0f38d73020a03f475781631d11017e08b859f02163af4a79805e8217042c08a8ec90b3e10dc07c9210822f3b2408ac1b91d9d042e124859f0c7e07ac76a40f98e7e4f8a079cecf03ce35fc76440d383ea034a074c1f501f1013e852816f1e990016027800500460812073caad02bd036e556810a809f013c002802302a2052a027d3e3000a013c46884c701b6248c07380ed02462482073d20502462e2485b409b83ba077c00e880c800b4f8c0798004802347b49f14005a7c60c349f19091000a37140f390831b2e4812002c09b000a039c8018011054600d41df83bd14d2006c0788a3a81cf4f8c6cb817c81374f8c3d194cb274a065a008cf771cbe004404d80e680234f8c02b80111b2e0ef2073c1cd20a5025600383150bfe0e544fb81bd001e06c404a40dda50a4f8a02ec13102f611fc054805c81834f640f980e681534f8c0bd813108fe0df40098cd103f201d6a6c8074812b0c5456e405d8026304c04a405b837e017408a825900b606fc02e811504b23fda032c065008b03044c080a9129e03d44788f71008903069f180dd126502a69f180a901822e2c5c78c53253a37ca054c93301d24f8c499880909da02a40ad40e98bf2) (ReplayFast.packedGroup 6 0x2c0c4d487c70335016e29d8013000e248c02d856106d211fc243844d017a17743a193ea80b71ebc3dc87350e9a07fc05e93ea808b015c1328677008a069c3a487430f6a1d3c95b857d0d82008a001c5ef0d4a1f1c92c831503ee29a4331865718de000a02cd3050afe1f1a02bc60b0d9624a401f8b8e80a3009400384810cb20f6c02a40118022025a027c011082501360088e1e8097004414140478022132a002cc150009011600887da808700448e840418022473a01ec0fd000900e607d8004806b03dc002402f82060012016c1310009009e008828480470044157402180220ac200fc0110565000600281010002001c0104001800a008c06e810b020a045c079857b0736162c2c8802d003e009c000802f04b2439c6af8bc526a208cc1048127268e00d46e48db90ef2074c15680fb1b0900d60da90bd208e42cc2ea91bc805f36f40da9062804f40bc0da8db08003001401680dd0216041408b8023073603cc2c580011ba237643188b8e804b04040024001800a007c01680dd0216041408b80230736009c094857b036a000407a802500961b9407d919d1e8205c47d581d102de42e4806909d086a011456b80af014e0ee200fc0dd0216045c01180f30b16007c06e80f30216008c08b839b0b1600b48618591206215ec124825921ce357c5e2935118f20824093909f031e4d1c85a94510baa1cdc0e9876306621852016c0dd022e042c0118934804f071c5fc802f17e5008e00280dd0216041408b8023004e197c33081c717f200bc0638bf3016e20ea013c0f5000a00b4013802301ba042c094817709da3a1c297804103020cdc064843507721f3424880ad00d652d430080a50381009e0bb800501ba042c01e8105022e03cc013815100b500b606e80f31ee24dd2011c005000e0404010c1550901007e1cd8b8f126a218a00ac005003e00549b18b8f0026010407a82590246162c08b81bf0042304c9088e7f0112504c0ce8a691ff23ff47f786c322fa016a010c005002a007c09180410026306c0458131000e11fc2438667020202e40b2401f800a00549b1800708d603d40a380610216006c1ed80a902e6121c73f8101033a02d200dc005000e0f8459d4015800a001c9ba8bf50291004616a8004801b0c54a0b400b9722236a002c069000a005401a802301fe0044005800d0042046c09b801b0bf22b52006c0ff004600d400580d100220054032809101aa195432b800d01da00b2006c59f00fe00342e6806d0a76007c00d881f005b048c037401f9ee217e4a3784ed013a060418f8167068a0844067400d807e0542005c015004603fc0028065008e3ddc005801f007e09640068e612335003600280ff003e00fc5c7802d008e00340488f77006a00bc061803f171e005412c859b02f2414200fc00501fe011c01180150016019c026400d802a00d4006805104b253cc021400b9902002c8bd8aa9007200c400f404d806a40140179205200100560088015171a05840268090802b2e340278a69004600d400a80d100e200fc0b0809100fa0354036859f000e196c0378fb524aa03b4014844f258e27245078906809f29a40118035002a03440348bd1009e2f1401f816100da048c902806f01da00a484f404f886e044c5c6401b923e238416b88f8802f001c2404015806a00540b08017258e013c00d8bc501e202cc7da8bd11f2a05b483d8439171e2f44701401b802e01a401a801b006a03c2027c035002e4b1c53490db0e760cdc1a8830e802f013c034803500ae05a41e08017004604347b883f480af013c00a8017086a05845e2802301224eec43e85351cfe14bc38586b709de0434596812c8037006c1e0404f81220f7c00a4017809e0056034803500ee3ddc02b807b001a02442e685ff002e14dc003817500b232040448193002901ee5fe94f301aa024432b86130b99015e01a8057004600fc040803500f60032040cc81007200c40e1407b8bf618f409f84391eee090402c82270bbe14da03bc069000a011e01a804680e301a40088035013501be06d892080db24a447482d71205013e0b09374801b0144036800503aa003408a806d00a201bc038800503aa00340178f7720a2306c5ed840f009e18c45a981ad16b101c60368f7703da45f4044921080df014409d8091000a030c021c02f01aa04bc048804d14d2010a036c069000a011e023815680a30144034c12901a901469ba81610122015c5ed805080af02440b08005017e011a028d3750122058402880470009014684b809102c200fc0118f77000a18f42fd85f903923984802819d026e17bc038404fa12e00bc84540478186011c01781b51b85011e84281f11b8d010e21b8435210e393428e8978806f035c43a402b98364b1408e40218142046a00ac5350a5e1adc00a8105002f026404880d5185a320493040158a5e13bc0af8015006a004401183bd00360fd45754015809e032c09880170a5e05d427684ef0d761ab435b853502be053400a803f253a02c4039815b0776023c0448bc5155a03ec080849d08ca076c01b8f8f18e20084440808100a2011c01580e50232010c04181f10e0501465e8810e809f032c09880170a5e1ab40af807307762ab453440178a5e13bc35b865b0d5a1994333853501aa03ec24e80f503de057c0ba84ed029a00fc94e83bd240a0efc00d8577011e)) (q (ReplayFast.packedGroup 5 0x400d802f002202142434001800e008455680f5005a00140098001027200540908079001e006400e80bb01e2008ca7880a88047035c955805102110006000813b0245000600380210b9a000495c937480430014354803f002a224c04a4011800e00bc01d8487006245f2002caad000a002e0008025000e00442434005800a146c009800b099a0172005c0d9000b0014000800b09d605cc297400b800a0004005801180a2048a005c0070002121c01b8168800b4ae457240038af6001401386050c1618340018aad0056002c024803d0b9a4a742f780110bca17a431e86650aa2053c11980210676047c029821728ae00e401a85350d2a48f40cc8bd11faa21fa005caad000a000c30580230c0a15ec305860d00060014556802b0246018c019800b007b1b2c52d400b81ea4a742f780110bca17a431e86650aa2053c119802128ae00e401a803d0676047c0298217041a1a54005402b807e1c2c0758a86804f2ab4001860b000a008e09286cb14bd00862f786a5005a01cc31e91c5077500461df8cd904290016365800480132ab447a4005955a000c305857b0c0a296c51b8a5e800703d436588dd0d96001402b85570c1615ec01585cd04ca19dc02b853b00221f743a8860b000a00ac33d875d0bba1d0c3b380450aae09fc151860d0c0a24b44628803000617bc479890f0046008417980410086072c05181e303d206a42f4873307ca00240e283548023001402b8265089a00444908007090211fc05e8369003e1ee43a680268023001402280570c1a182c3028010803f167c94c4011889e248c226802d0b3e14ec13286770af600440d085830f5e1efc3718023003e0c84196806101c6016c092947d261a24b2008c53b005600a422984550b3e012c0d486d90dca156c3db87b90ee61e5c3a6804708da0042015c125171d0016365857b01f2248c002844d08ae113c490817b00b200aa002c6cb00ae00142be80670cee099407c89230f3614ec2ee8743009a02f48d083690d7e123c238814b1241012e2af804a80cf1b2c002857d00ae19dc132853b0fba11343a2804d017a019c4908bbb284d019e3a282650cee14ec3ee804d08de11b43c84011a41e07ea002c6cb00ae0994151801100ce2484107892304fe0012033c057002204cc29d82650cee15ec00989230b061ef43ee844d08ae05ec015405b8af6315c0ae8ad10f8e268a02cc92308ae113c05489208023011402b853b04ca183433b860500ce008c3a887450fba11340088921089e03e4491401184fe0a8c003805b08fe12040d286c900a202f429b8011134a01645784067808a1834305860500c204f446240618642) (q (ReplayFast.packedGroup 3 0x2e34032803f2a6d0006000806500061b2c004400380ca001c0028b8d0286000c005800d089e0802006c04f0d9621447b8942680170dcc365891f0fe2509a001c53b0016000c33f826518c9002e0a186cb00b1001e0038065001603e4100400b826600a4032800b0f62007a005c0030cfe14ec3de8580800f0014132820e800b017c46e4001820e000406e800500164ae2002c00f000a00bc00b4005800a000406540058022003c00080050026001c02a847f10161204097865b06fa32b40468a690f5a03a405594172446000402a812f0cb6001400680148023004c03a80010026208c009800102ad003e0a08001800e) (ReplayFast.packedGroup 0 0xf500be2e3409d892b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31992 : (runProg 6 (evenMask 217) (s31992,get4 s31992 0) p31992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h15 h20 h23 h64 h76 h84 h96 h99 h104 h108 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u35 := (R u99 Z1765 99)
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
  have good : Claims4 f s31992 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4132 u20 20) u84 84),Z7523,(R u1 Z6 1)⟩,⟨Z1072,(R Z5349 u96 96),Z1072,Z1072⟩,⟨Z1920,Z6022,Z1920,Z1920⟩,⟨(R u126 Z2818 126),Z6895,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z297,Z4964,Z7742,Z297⟩,⟨Z1302,Z5497,Z1302,Z1302⟩,⟨(R Z2185 u108 108),Z6248,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u57 Z3034 57),Z7042,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5095 u20 20) u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1484,(R Z5645 u96 96),Z1484,Z1484⟩,⟨(R u15 Z2411 15),Z6512,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3415,Z7217,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z802 76),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1743,Z5783,Z1743,Z1743⟩,⟨(R Z2634 u35 35),Z6752,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3677,Z7332,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z35,(R Z4372 u96 96),(R Z7592 u104 104),Z35⟩,⟨Z1116,Z5400,Z1116,Z1116⟩,⟨Z1969,Z6080,Z1969,Z1969⟩,⟨Z2863,Z6920,Z2863,Z2863⟩⟩,⟨⟨Z387,Z5000,Z7775,Z387⟩,⟨Z1340,(R (R Z5520 u96 96) u127 127),Z1340,Z1340⟩,⟨Z2244,Z6310,Z2244,Z2244⟩,⟨(R Z3121 u108 108),(R Z7064 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z635,(R (R (R Z5117 u20 20) u84 84) u96 96),Z635,Z635⟩,⟨Z1553,(R Z5671 u127 127),Z1553,Z1553⟩,⟨Z2463,Z6578,Z2463,Z2463⟩,⟨Z3493,(R Z7244 u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z856 65),(R Z5234 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1762,(R Z5837 u127 127),Z1762,Z1762⟩,⟨Z2667,(R Z6775 u108 108),Z2667,Z2667⟩,⟨Z3733,Z7367,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4704,Z7651,(R u65 Z68 65)⟩,⟨(R u71 Z1172 71),Z5422,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2047,Z6138,Z2047,Z2047⟩,⟨(R (R Z2930 u104 104) u128 128),Z6950,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨Z459,(R (R Z5057 u20 20) u84 84),(R Z7813 u108 108),Z459⟩,⟨Z1378,(R Z5588 u96 96),Z1378,Z1378⟩,⟨(R (R Z2316 u46 46) u61 61),Z6370,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u64 Z3220 64),Z7137,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z679,(R (R Z5135 u20 20) u84 84),Z679,Z679⟩,⟨Z1612,Z5699,Z1612,Z1612⟩,⟨(R u57 Z2521 57),Z6664,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3551,(R Z7267 u104 104),Z3551,Z3551⟩⟩,⟨⟨(R Z913 u84 84),(R Z5267 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5860,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2698,(R Z6835 u108 108),Z2698,Z2698⟩,⟨Z3795,Z7409,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z247,(R Z4924 u96 96),Z7704,Z247⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5441 u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u121 Z2121 121),Z6196,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2960 121),(R Z6997 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z491,(R (R Z5077 u20 20) u84 84),Z491,Z491⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5618 u96 96),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2347,(R Z6434 u108 108),Z2347,Z2347⟩,⟨Z3326,Z7182,Z3326,Z3326⟩⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R (R Z5159 u20 20) u84 84),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5745,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6720,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3596,Z7299,Z3596,Z3596⟩⟩,⟨⟨(R Z969 u67 67),Z5316,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1860,Z5972,Z1860,Z1860⟩,⟨Z2758,(R (R Z6874 u104 104) u108 108),Z2758,Z2758⟩,⟨Z3839,Z7488,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R Z4188 u20 20) u84 84) u127 127),(R Z7535 u108 108),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1076,Z5356,Z1076,Z1076⟩,⟨Z1924,Z6034,Z1924,Z1924⟩,⟨Z2827,Z6899,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z322 71),(R Z4978 u127 127),Z7746,(R u71 Z322 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5506,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2189,Z6260,Z2189,Z2189⟩,⟨(R u121 Z3058 121),(R Z7048 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R Z5099 u20 20) u84 84),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1495,(R Z5650 u96 96),Z1495,Z1495⟩,⟨Z2428,Z6524,Z2428,Z2428⟩,⟨Z3424,Z7226,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1750,(R Z5787 u127 127),Z1750,Z1750⟩,⟨Z2644,(R Z6759 u104 104),Z2644,Z2644⟩,⟨Z3691,(R Z7339 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4440 u96 96),Z7596,(R u1 Z39 1)⟩,⟨Z1124,(R Z5407 u127 127),Z1124,Z1124⟩,⟨(R Z1974 u104 104),Z6094,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2877 u127 127),Z6924,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z5014,(R Z7789 u104 104),(R u65 Z415 65)⟩,⟨Z1349,Z5544,Z1349,Z1349⟩,⟨Z2250,Z6326,Z2250,Z2250⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7072,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z649 u79 79),(R (R (R Z5121 u20 20) u84 84) u96 96),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1560,(R Z5679 u127 127),Z1560,Z1560⟩,⟨(R u64 Z2473 64),(R Z6586 u108 108),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3501,Z7248,Z3501,Z3501⟩⟩,⟨⟨Z884,(R Z5244 u96 96),Z884,Z884⟩,⟨(R u99 Z1794 99),Z5843,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2672,(R Z6789 u108 108),Z2672,Z2672⟩,⟨Z3741,(R Z7384 u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z141,(R Z4732 u127 127),(R Z7663 u108 108),Z141⟩,⟨Z1182,Z5427,Z1182,Z1182⟩,⟨(R (R Z2055 u8 8) u39 39),Z6162,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6961,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5062 u20 20) u84 84),(R Z7838 u108 108),(R u76 Z467 76)⟩,⟨Z1388,(R Z5595 u96 96),Z1388,Z1388⟩,⟨Z2323,Z6390,Z2323,Z2323⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7147 u104 104),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z685,(R (R Z5141 u20 20) u84 84),Z685,Z685⟩,⟨(R u64 Z1624 64),Z5705,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u121 Z2542 121),(R Z6686 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,(R Z7279 u108 108),Z3568,Z3568⟩⟩,⟨⟨Z917,Z5292,Z917,Z917⟩,⟨Z1831,(R Z5867 u127 127),Z1831,Z1831⟩,⟨Z2706,Z6848,Z2706,Z2706⟩,⟨Z3805,Z7444,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z4931,Z7721,(R (R Z270 u5 5) u8 8)⟩,⟨(R u57 Z1248 57),Z5452,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z6210,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2964 121),(R Z7005 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5082 u20 20) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1430 76),(R Z5630 u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2384 126),Z6456,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3353,Z7186,Z3353,Z3353⟩⟩,⟨⟨(R u15 (R u7 Z716 7) 15),(R (R Z5165 u20 20) u84 84),(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨Z1712,(R Z5752 u127 127),Z1712,Z1712⟩,⟨Z2596,Z6731,Z2596,Z2596⟩,⟨Z3632,(R Z7315 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5326 u127 127),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R (R Z1893 u5 5) u39 39),Z5988,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z2769,(R Z6879 u108 108),Z2769,Z2769⟩,⟨Z3861,(R Z7507 u104 104),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4248,(R (R Z7557 u104 104) u108 108),(R u65 Z23 65)⟩,⟨Z1088,Z5373,Z1088,Z1088⟩,⟨Z1937,Z6046,Z1937,Z1937⟩,⟨(R (R Z2849 u23 23) u39 39),Z6906,(R (R Z2849 u23 23) u39 39),(R (R Z2849 u23 23) u39 39)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z4988 u96 96),(R (R Z7759 u104 104) u108 108),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨Z1322,(R Z5511 u96 96),Z1322,Z1322⟩,⟨(R u99 Z2226 99),(R Z6274 u104 104),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3071,Z7054,Z3071,Z3071⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R Z5107 u20 20) u84 84),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1499,Z5656,Z1499,Z1499⟩,⟨(R Z2449 u79 79),Z6538,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3441,(R Z7234 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5190 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1754,Z5800,Z1754,Z1754⟩,⟨(R u99 Z2649 99),Z6765,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3708,(R Z7348 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4508,(R Z7608 u108 108),(R u1 Z44 1)⟩,⟨Z1128,(R Z5414 u127 127),Z1128,Z1128⟩,⟨(R u71 Z2018 71),Z6110,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2888,Z6931,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z424 65),Z5040,Z7796,(R u65 Z424 65)⟩,⟨Z1364,(R Z5565 u127 127),Z1364,Z1364⟩,⟨Z2259,Z6338,Z2259,Z2259⟩,⟨(R u126 Z3204 126),(R Z7078 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z653,(R (R (R Z5125 u20 20) u84 84) u96 96),Z653,Z653⟩,⟨(R u15 Z1572 15),(R Z5686 u127 127),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6600,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3519,Z7256,Z3519,Z3519⟩⟩,⟨⟨Z897,Z5249,Z897,Z897⟩,⟨(R u99 Z1802 99),(R Z5849 u127 127),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2680,Z6810,Z2680,Z2680⟩,⟨Z3776,(R Z7392 u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z4908 u20 20) u84 84) u96 96),Z7689,(R u76 Z178 76)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z5433 u96 96),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R u57 Z2089 57),Z6174,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2952 121),Z6980,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z476,(R (R Z5068 u20 20) u84 84),Z7852,Z476⟩,⟨Z1392,(R Z5604 u96 96),Z1392,Z1392⟩,⟨Z2332,Z6404,Z2332,Z2332⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7164 u104 104),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z693,(R (R Z5148 u20 20) u84 84),Z693,Z693⟩,⟨(R u1 Z1668 1),(R Z5716 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2550 121),Z6702,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3574,(R Z7286 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5297 u127 127),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1835,(R Z5871 u127 127),Z1835,Z1835⟩,⟨(R Z2718 u84 84),(R Z6858 u104 104),(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3818,(R Z7456 u104 104),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z289,(R Z4936 u127 127),(R Z7729 u108 108),Z289⟩,⟨(R u121 Z1271 121),Z5471,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,(R Z6218 u108 108),Z2151,Z2151⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7031 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R (R Z5087 u20 20) u84 84) u127 127),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1461,(R Z5634 u96 96),Z1461,Z1461⟩,⟨(R u126 Z2391 126),(R Z6474 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3372,Z7194,Z3372,Z3372⟩⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨Z1726,Z5766,Z1726,Z1726⟩,⟨Z2607,Z6739,Z2607,Z2607⟩,⟨Z3641,Z7320,Z3641,Z3641⟩⟩,⟨⟨Z1053,(R Z5339 u127 127),Z1053,Z1053⟩,⟨Z1900,Z5998,Z1900,Z1900⟩,⟨(R u126 Z2803 126),Z6886,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3881,Z7514,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4312 u127 127),(R Z7584 u108 108),(R u65 Z31 65)⟩,⟨Z1108,Z5388,Z1108,Z1108⟩,⟨Z1957,Z6062,Z1957,Z1957⟩,⟨Z2854,Z6915,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z365 71),Z4995,Z7766,(R u71 Z365 71)⟩,⟨Z1336,(R Z5515 u96 96),Z1336,Z1336⟩,⟨Z2234,Z6294,Z2234,Z2234⟩,⟨Z3091,Z7058,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z5113 u20 20) u84 84),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u126 Z1544 126),Z5665,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6554 u108 108),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3456,Z7239,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z849 65),Z5208,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,Z5821,Z1758,Z1758⟩,⟨(R u99 Z2658 99),Z6770,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3715,Z7360,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4644,Z7634,(R u65 Z64 65)⟩,⟨(R u71 Z1165 71),(R Z5418 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z6124,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2925 u104 104) u128 128),Z6938,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5053 u127 127),(R Z7809 u104 104),(R u65 Z431 65)⟩,⟨Z1373,(R Z5576 u127 127),Z1373,Z1373⟩,⟨(R Z2267 u12 12),Z6356,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3208 126),(R Z7102 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z5129 u20 20) u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z5692 u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2507,Z6622,Z2507,Z2507⟩,⟨Z3545,Z7262,Z3545,Z3545⟩⟩,⟨⟨Z909,Z5262,Z909,Z909⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5854,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2693,Z6821,Z2693,Z2693⟩,⟨Z3783,Z7405,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4916 u20 20) u84 84),Z7695,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5437 u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u121 Z2112 121),Z6184,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2956 121),Z6992,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z480 76),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1398,(R Z5610 u96 96),Z1398,Z1398⟩,⟨Z2342,Z6418,Z2342,Z2342⟩,⟨Z3317,Z7176,Z3317,Z3317⟩⟩,⟨⟨Z701,(R (R Z5154 u20 20) u84 84),Z701,Z701⟩,⟨(R u65 Z1692 65),Z5735,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z6715,Z2576,Z2576⟩,⟨Z3589,Z7292,Z3589,Z3589⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5311 u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1842 u35 35),Z5962,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6862,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3830,(R Z7464 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z293,Z4950,(R Z7737 u108 108),Z293⟩,⟨(R u121 Z1279 121),(R Z5487 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6232,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),Z7038,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5091 u20 20) u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1475,(R Z5640 u96 96),Z1475,Z1475⟩,⟨Z2401,Z6492,Z2401,Z2401⟩,⟨Z3378,Z7202,Z3378,Z3378⟩⟩,⟨⟨Z774,(R (R (R Z5177 u20 20) u84 84) u127 127),Z774,Z774⟩,⟨Z1736,(R Z5773 u127 127),Z1736,Z1736⟩,⟨Z2612,Z6747,Z2612,Z2612⟩,⟨Z3665,Z7326,Z3665,Z3665⟩⟩,⟨⟨Z1060,(R Z5343 u96 96),Z1060,Z1060⟩,⟨Z1908,(R Z6012 u104 104),Z1908,Z1908⟩,⟨(R u126 Z2812 126),Z6890,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4116,Z7519,Z4116,Z4116⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4140 u20 20) u84 84) u96 96),(R Z7526 u104 104),(R u1 Z15 1)⟩,⟨Z1073,(R Z5350 u96 96),Z1073,Z1073⟩,⟨Z1921,Z6028,Z1921,Z1921⟩,⟨Z2821,(R Z6896 u104 104),Z2821,Z2821⟩⟩,⟨⟨Z298,(R Z4965 u127 127),(R Z7743 u104 104),Z298⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5498 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2186 u108 108),Z6252,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u121 Z3046 121),Z7044,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5096 u20 20) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1485,(R Z5647 u96 96),Z1485,Z1485⟩,⟨Z2413,(R Z6514 u104 104),Z2413,Z2413⟩,⟨Z3417,(R Z7222 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R Z5183 u20 20) u84 84),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1744,Z5784,Z1744,Z1744⟩,⟨(R Z2637 u35 35),Z6753,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3679,Z7335,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4416,(R Z7593 u108 108),(R u1 Z36 1)⟩,⟨Z1119,Z5401,Z1119,Z1119⟩,⟨(R Z1971 u104 104),(R Z6082 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2864,Z6921,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z389 1),Z5005,(R Z7783 u108 108),(R u1 Z389 1)⟩,⟨Z1341,Z5522,Z1341,Z1341⟩,⟨Z2245,Z6314,Z2245,Z2245⟩,⟨(R (R Z3123 u108 108) u128 128),Z7066,(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨Z644,(R (R (R Z5118 u20 20) u84 84) u96 96),Z644,Z644⟩,⟨Z1554,Z5672,Z1554,Z1554⟩,⟨(R u64 Z2464 64),Z6580,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3495,Z7245,Z3495,Z3495⟩⟩,⟨⟨Z859,(R Z5236 u96 96),Z859,Z859⟩,⟨Z1763,Z5839,Z1763,Z1763⟩,⟨Z2668,Z6778,Z2668,Z2668⟩,⟨Z3737,(R Z7372 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4716,Z7652,(R u65 Z69 65)⟩,⟨(R u71 Z1174 71),Z5423,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6146,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u57 Z2945 57),(R Z6954 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5058 u20 20) u84 84),(R Z7814 u108 108),(R Z461 u12 12)⟩,⟨Z1379,(R Z5589 u96 96),Z1379,Z1379⟩,⟨(R (R Z2318 u46 46) u61 61),Z6378,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3231,(R Z7140 u104 104),Z3231,Z3231⟩⟩,⟨⟨Z680,(R (R Z5136 u20 20) u84 84),Z680,Z680⟩,⟨Z1614,Z5700,Z1614,Z1614⟩,⟨(R u121 Z2535 121),(R (R Z6674 u104 104) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R Z7268 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R Z914 u84 84),Z5268,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1818,(R Z5862 u127 127),Z1818,Z1818⟩,⟨Z2700,Z6840,Z2700,Z2700⟩,⟨Z3799,Z7413,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z267,Z4925,(R Z7707 u104 104),Z267⟩,⟨Z1235,(R (R Z5442 u96 96) u127 127),Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z6198,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),Z6999,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,(R (R Z5078 u20 20) u84 84),Z493,Z493⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5623 u96 96),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u126 Z2377 126),Z6448,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3339,(R Z7183 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R (R Z5162 u20 20) u84 84),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5748,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6725,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3613,(R Z7302 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z1023,Z5319,Z1023,Z1023⟩,⟨(R (R Z1870 u104 104) u108 108),Z5974,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2761,(R Z6875 u104 104),Z2761,Z2761⟩,⟨Z3840,Z7491,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4192,Z7540,(R u65 Z20 65)⟩,⟨Z1077,Z5357,Z1077,Z1077⟩,⟨Z1925,Z6036,Z1925,Z1925⟩,⟨Z2830,Z6900,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z325 71),(R Z4979 u96 96),Z7747,(R u71 Z325 71)⟩,⟨Z1315,(R Z5508 u127 127),Z1315,Z1315⟩,⟨Z2193,Z6262,Z2193,Z2193⟩,⟨(R u121 Z3059 121),(R Z7049 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R Z5100 u20 20) u84 84),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1496,(R (R Z5651 u96 96) u127 127),Z1496,Z1496⟩,⟨Z2429,Z6532,Z2429,Z2429⟩,⟨Z3427,Z7227,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5187 u20 20) u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1751,(R Z5788 u127 127),Z1751,Z1751⟩,⟨(R u99 Z2645 99),(R Z6760 u108 108),(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3694,Z7344,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4444 u96 96),(R Z7601 u108 108),(R u1 Z40 1)⟩,⟨Z1125,Z5408,Z1125,Z1125⟩,⟨Z1975,Z6100,Z1975,Z1975⟩,⟨Z2878,Z6926,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),Z5019,(R Z7791 u108 108),(R u65 Z418 65)⟩,⟨Z1355,Z5549,Z1355,Z1355⟩,⟨Z2253,Z6328,Z2253,Z2253⟩,⟨(R u126 Z3197 126),Z7073,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z650,(R (R (R Z5122 u20 20) u84 84) u96 96),Z650,Z650⟩,⟨(R u15 Z1563 15),Z5680,(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨(R u64 Z2474 64),(R Z6588 u108 108),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3503,(R Z7252 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R Z885 u20 20),(R Z5245 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 Z1796 99),Z5844,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2674,Z6794,Z2674,Z2674⟩,⟨Z3756,Z7387,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R Z4904 u20 20) u84 84),(R Z7683 u108 108),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1197,Z5429,Z1197,Z1197⟩,⟨(R Z2056 u8 8),Z6164,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u121 Z2949 121),Z6972,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z5063 u20 20) u84 84),(R (R Z7844 u104 104) u108 108),(R u76 Z469 76)⟩,⟨Z1389,(R Z5596 u96 96),Z1389,Z1389⟩,⟨Z2325,Z6394,Z2325,Z2325⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7148 u108 108),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z686,(R (R Z5142 u20 20) u84 84),Z686,Z686⟩,⟨(R u64 Z1626 64),(R Z5706 u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 Z2544 121),(R Z6690 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3569,Z7282,Z3569,Z3569⟩⟩,⟨⟨Z932,Z5293,Z932,Z932⟩,⟨Z1832,(R Z5868 u127 127),Z1832,Z1832⟩,⟨Z2709,(R Z6852 u108 108),Z2709,Z2709⟩,⟨Z3806,(R Z7449 u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z286,Z4932,(R (R Z7723 u104 104) u108 108),Z286⟩,⟨(R u121 Z1265 121),Z5462,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2136,Z6212,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7012 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z5083 u20 20) u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u76 Z1436 76),(R (R Z5631 u96 96) u127 127),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2386 126),Z6460,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3355,Z7187,Z3355,Z3355⟩⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R (R Z5168 u20 20) u84 84),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨Z1715,Z5754,Z1715,Z1715⟩,⟨Z2598,Z6732,Z2598,Z2598⟩,⟨Z3633,(R Z7316 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R Z5327 u96 96),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R (R Z1894 u5 5) u39 39),Z5990,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨Z2770,(R Z6880 u108 108),Z2770,Z2770⟩,⟨Z3866,(R Z7508 u108 108),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4256,(R Z7558 u104 104),(R u65 Z28 65)⟩,⟨Z1103,Z5375,Z1103,Z1103⟩,⟨(R (R Z1945 u46 46) u54 54),Z6048,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2850 u23 23) u39 39),Z6909,(R (R Z2850 u23 23) u39 39),(R (R Z2850 u23 23) u39 39)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4989 u96 96),(R Z7761 u104 104),(R u71 Z361 71)⟩,⟨Z1325,(R Z5512 u96 96),Z1325,Z1325⟩,⟨(R u99 Z2230 99),(R Z6278 u108 108),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u64 Z3088 64),Z7055,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z599,(R (R Z5108 u20 20) u84 84),Z599,Z599⟩,⟨(R u126 Z1533 126),Z5657,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6546,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3446,Z7236,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,(R Z5801 u127 127),Z1755,Z1755⟩,⟨(R u99 Z2651 99),Z6766,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3710,(R Z7349 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4548,(R (R Z7623 u104 104) u108 108),(R u1 Z45 1)⟩,⟨(R u71 Z1158 71),Z5415,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z6114,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2897,Z6932,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z427 65),(R Z5041 u127 127),(R Z7803 u104 104),(R u65 Z427 65)⟩,⟨Z1365,Z5570,Z1365,Z1365⟩,⟨(R Z2264 u12 12),Z6342,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3205 126),Z7084,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z654,(R (R (R (R Z5126 u20 20) u84 84) u96 96) u127 127),Z654,Z654⟩,⟨Z1590,Z5689,Z1590,Z1590⟩,⟨(R (R Z2504 u104 104) u128 128),Z6606,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3521,Z7257,Z3521,Z3521⟩⟩,⟨⟨Z899,Z5258,Z899,Z899⟩,⟨(R u99 Z1803 99),Z5850,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2683,(R Z6813 u104 104),Z2683,Z2683⟩,⟨Z3778,(R Z7393 u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4909 u20 20) u84 84),(R Z7692 u104 104),(R u76 Z182 76)⟩,⟨Z1212,(R Z5434 u96 96),Z1212,Z1212⟩,⟨(R u57 Z2091 57),Z6176,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2953 121),Z6983,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5069 u20 20) u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1393,(R Z5606 u96 96),Z1393,Z1393⟩,⟨Z2334,Z6410,Z2334,Z2334⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7165 u104 104),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z695,(R (R Z5150 u20 20) u84 84),Z695,Z695⟩,⟨(R u1 Z1677 1),Z5722,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2551 121),Z6708,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3575,(R Z7287 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5301,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1836,(R Z5872 u127 127),Z1836,Z1836⟩,⟨Z2719,(R Z6859 u108 108),Z2719,Z2719⟩,⟨Z3823,(R Z7457 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z290,Z4937,Z7733,Z290⟩,⟨(R u121 Z1274 121),(R Z5472 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6222,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),(R Z7032 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5088 u20 20) u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5635 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),(R Z6476 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3373,(R Z7198 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R (R Z5172 u20 20) u84 84),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨Z1729,(R Z5767 u127 127),Z1729,Z1729⟩,⟨Z2608,(R Z6743 u104 104),Z2608,Z2608⟩,⟨Z3658,Z7321,Z3658,Z3658⟩⟩,⟨⟨Z1054,(R Z5340 u96 96),Z1054,Z1054⟩,⟨Z1902,Z6000,Z1902,Z1902⟩,⟨(R u126 Z2806 126),Z6887,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R (R Z4052 u20 20) u84 84),Z7516,(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4320 u96 96),Z7588,(R u65 Z32 65)⟩,⟨Z1109,Z5390,Z1109,Z1109⟩,⟨Z1959,Z6068,Z1959,Z1959⟩,⟨Z2855,Z6916,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z366 71),Z4996,Z7768,(R u71 Z366 71)⟩,⟨Z1337,(R Z5516 u96 96),Z1337,Z1337⟩,⟨(R u99 Z2235 99),Z6298,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3106,Z7059,Z3106,Z3106⟩⟩,⟨⟨(R Z624 u5 5),(R (R (R Z5114 u20 20) u84 84) u127 127),(R Z624 u5 5),(R Z624 u5 5)⟩,⟨(R u126 Z1545 126),Z5666,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2454,Z6558,Z2454,Z2454⟩,⟨Z3458,Z7240,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z851 65),(R Z5209 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1759,(R Z5822 u127 127),Z1759,Z1759⟩,⟨(R u99 Z2659 99),Z6771,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3718,Z7362,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4648 u127 127),(R Z7639 u108 108),(R u65 Z65 65)⟩,⟨(R u71 Z1167 71),Z5419,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,Z6126,Z2041,Z2041⟩,⟨(R Z2926 u128 128),(R Z6941 u104 104),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z436,Z5054,(R Z7810 u104 104),Z436⟩,⟨Z1375,Z5578,Z1375,Z1375⟩,⟨(R Z2268 u12 12),Z6358,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u126 Z3209 126),Z7109,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5131 u20 20) u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z5693,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u57 Z2509 57),Z6626,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,Z7263,Z3546,Z3546⟩⟩,⟨⟨Z910,Z5263,Z910,Z910⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5855,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2694,(R Z6825 u108 108),Z2694,Z2694⟩,⟨Z3784,(R Z7406 u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4918 u20 20) u84 84),Z7696,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1231 u84 84),(R Z5438 u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2115 121),Z6188,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2957 121),Z6993,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5073 u20 20) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1401,(R Z5614 u96 96),Z1401,Z1401⟩,⟨Z2344,Z6426,Z2344,Z2344⟩,⟨Z3318,Z7177,Z3318,Z3318⟩⟩,⟨⟨Z702,(R (R Z5155 u20 20) u84 84),Z702,Z702⟩,⟨(R u65 Z1694 65),Z5736,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6716,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3591,Z7293,Z3591,Z3591⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5312 u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u99 Z1847 99),Z5964,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6869 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3833,(R (R Z7479 u104 104) u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z294,Z4952,Z7738,Z294⟩,⟨(R u121 Z1280 121),Z5491,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,Z6234,Z2171,Z2171⟩,⟨(R u57 Z3031 57),Z7039,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5092 u20 20) u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1478,(R Z5641 u96 96),Z1478,Z1478⟩,⟨Z2402,Z6494,Z2402,Z2402⟩,⟨Z3380,Z7205,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5178 u20 20) u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1738,Z5777,Z1738,Z1738⟩,⟨Z2613,Z6748,Z2613,Z2613⟩,⟨Z3668,(R Z7327 u104 104),Z3668,Z3668⟩⟩,⟨⟨Z1064,(R Z5344 u96 96),Z1064,Z1064⟩,⟨Z1911,(R Z6014 u108 108),Z1911,Z1911⟩,⟨(R u126 Z2813 126),Z6891,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4120 u127 127),Z7520,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4156 u20 20) u84 84),(R Z7527 u108 108),(R u1 Z16 1)⟩,⟨Z1074,(R (R Z5351 u96 96) u127 127),Z1074,Z1074⟩,⟨Z1922,Z6030,Z1922,Z1922⟩,⟨Z2825,(R Z6897 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),(R Z4966 u96 96),(R Z7744 u108 108),(R u71 Z318 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5500,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2187,Z6254,Z2187,Z2187⟩,⟨(R u121 Z3047 121),Z7045,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5097 u20 20) u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1487,(R Z5648 u96 96),Z1487,Z1487⟩,⟨(R u15 Z2417 15),(R Z6518 u108 108),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3420,(R Z7223 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z811,(R (R Z5184 u20 20) u84 84),Z811,Z811⟩,⟨Z1746,(R Z5785 u127 127),Z1746,Z1746⟩,⟨Z2640,Z6756,Z2640,Z2640⟩,⟨Z3689,Z7337,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4420 u127 127),Z7594,(R u1 Z37 1)⟩,⟨Z1121,(R Z5402 u127 127),Z1121,Z1121⟩,⟨(R Z1972 u104 104),(R Z6086 u108 108),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2875 u127 127),Z6922,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z5009,(R (R Z7787 u104 104) u108 108),(R u1 Z392 1)⟩,⟨Z1346,Z5525,Z1346,Z1346⟩,⟨Z2247,Z6316,Z2247,Z2247⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7068,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z646 u79 79),(R (R (R Z5119 u20 20) u84 84) u96 96),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u15 Z1556 15),Z5673,(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨(R u64 Z2471 64),(R Z6582 u104 104),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3498,Z7246,Z3498,Z3498⟩⟩,⟨⟨Z864,(R Z5240 u96 96),Z864,Z864⟩,⟨Z1764,Z5840,Z1764,Z1764⟩,⟨Z2669,Z6779,Z2669,Z2669⟩,⟨Z3738,(R Z7373 u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4724,(R Z7656 u108 108),(R u65 Z70 65)⟩,⟨(R u71 Z1175 71),Z5424,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z6150 u104 104),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u57 Z2946 57),(R Z6955 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5060 u20 20) u84 84) u96 96),(R Z7836 u104 104),(R Z462 u12 12)⟩,⟨Z1384,(R Z5591 u96 96),Z1384,Z1384⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6382 u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7141 u108 108),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z683,(R (R (R Z5137 u20 20) u84 84) u127 127),Z683,Z683⟩,⟨(R u64 Z1616 64),Z5703,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2538 121),(R Z6680 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3564,Z7271,Z3564,Z3564⟩⟩,⟨⟨Z915,Z5274,Z915,Z915⟩,⟨Z1829,Z5864,Z1829,Z1829⟩,⟨Z2703,(R Z6843 u104 104),Z2703,Z2703⟩,⟨Z3800,Z7434,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z4926,(R Z7708 u108 108),(R (R Z268 u5 5) u8 8)⟩,⟨(R u57 Z1239 57),Z5444,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),Z6200,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2962 121),Z7000,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z5079 u20 20) u84 84),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u76 Z1423 76),(R (R Z5624 u96 96) u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2380 126),Z6452,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3351,(R Z7184 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R (R Z5163 u20 20) u84 84),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨(R u65 Z1703 65),(R Z5749 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2589,(R Z6726 u104 104),Z2589,Z2589⟩,⟨Z3620,(R Z7303 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z1032,Z5320,Z1032,Z1032⟩,⟨Z1871,Z5984,Z1871,Z1871⟩,⟨Z2766,(R Z6876 u104 104),Z2766,Z2766⟩,⟨Z3841,Z7502,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4196,(R Z7541 u104 104),(R u65 Z21 65)⟩,⟨Z1079,Z5361,Z1079,Z1079⟩,⟨Z1928,Z6038,Z1928,Z1928⟩,⟨Z2836,Z6904,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z326 71),(R Z4984 u96 96),(R Z7754 u104 104),(R u71 Z326 71)⟩,⟨Z1317,(R Z5509 u96 96),Z1317,Z1317⟩,⟨Z2196,Z6270,Z2196,Z2196⟩,⟨(R u121 Z3060 121),Z7051,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R (R Z5101 u20 20) u84 84) u127 127),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1497,(R (R Z5652 u96 96) u127 127),Z1497,Z1497⟩,⟨Z2432,Z6534,Z2432,Z2432⟩,⟨Z3428,Z7232,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5188 u20 20) u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1752,Z5793,Z1752,Z1752⟩,⟨Z2646,Z6763,Z2646,Z2646⟩,⟨Z3696,Z7345,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4464 u96 96),Z7603,(R u1 Z42 1)⟩,⟨Z1126,Z5409,Z1126,Z1126⟩,⟨(R Z1976 u104 104),Z6102,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2884,(R Z6927 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z421 65),Z5027,(R Z7792 u108 108),(R u65 Z421 65)⟩,⟨Z1358,(R Z5550 u127 127),Z1358,Z1358⟩,⟨Z2254,(R Z6330 u104 104),Z2254,Z2254⟩,⟨(R u126 Z3198 126),Z7074,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5123 u20 20) u84 84) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1566,Z5683,Z1566,Z1566⟩,⟨Z2484,Z6590,Z2484,Z2484⟩,⟨Z3506,(R Z7253 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5246 u96 96) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 Z1797 99),(R Z5846 u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2677,Z6795,Z2677,Z2677⟩,⟨Z3763,(R Z7390 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R Z4905 u20 20) u84 84),(R Z7684 u108 108),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5430 u127 127),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2083,Z6168,Z2083,Z2083⟩,⟨(R u121 Z2950 121),Z6973,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5066 u20 20) u84 84),(R Z7847 u104 104),(R u76 Z470 76)⟩,⟨Z1390,(R (R Z5597 u96 96) u127 127),Z1390,Z1390⟩,⟨Z2326,Z6398,Z2326,Z2326⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7158 u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z689,(R (R Z5146 u20 20) u84 84),Z689,Z689⟩,⟨Z1659,(R Z5707 u127 127),Z1659,Z1659⟩,⟨(R u121 Z2547 121),(R Z6694 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,(R (R Z7283 u104 104) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z5295,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1833,Z5869,Z1833,Z1833⟩,⟨(R Z2715 u84 84),Z6855,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3808,Z7451,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z287,Z4934,(R Z7725 u104 104),Z287⟩,⟨(R u121 Z1268 121),(R Z5463 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2140,(R Z6214 u104 104),Z2140,Z2140⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7025,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5085 u20 20) u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5632 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u126 Z2388 126),Z6462,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3357,Z7192,Z3357,Z3357⟩⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R (R Z5169 u20 20) u84 84),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨Z1723,Z5758,Z1723,Z1723⟩,⟨Z2599,Z6733,Z2599,Z2599⟩,⟨Z3635,Z7318,Z3635,Z3635⟩⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5333,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R (R Z1895 u5 5) u39 39),Z5994,(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨Z2771,Z6884,Z2771,Z2771⟩,⟨Z3868,Z7510,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4264 u96 96),Z7568,(R u65 Z29 65)⟩,⟨Z1104,Z5380,Z1104,Z1104⟩,⟨(R (R Z1949 u46 46) u54 54),Z6050,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2851 u23 23) u39 39),Z6911,(R (R Z2851 u23 23) u39 39),(R (R Z2851 u23 23) u39 39)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4990 u96 96) u127 127),(R Z7764 u108 108),(R u71 Z362 71)⟩,⟨Z1328,(R Z5513 u96 96),Z1328,Z1328⟩,⟨(R u99 Z2232 99),Z6284,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u64 Z3089 64),Z7056,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u15 Z603 15),(R (R Z5111 u20 20) u84 84),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u126 Z1535 126),Z5661,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6548,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3451,Z7237,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,(R Z5815 u127 127),Z1756,Z1756⟩,⟨(R u99 Z2655 99),Z6767,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3712,Z7353,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4584,(R Z7629 u108 108),(R u65 Z62 65)⟩,⟨(R u71 Z1161 71),(R Z5416 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6118,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2908,Z6936,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z428 65),Z5044,(R Z7804 u108 108),(R u65 Z428 65)⟩,⟨Z1369,(R Z5571 u127 127),Z1369,Z1369⟩,⟨(R Z2265 u12 12),Z6348,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u126 Z3206 126),(R Z7090 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z657,(R (R Z5127 u20 20) u84 84),Z657,Z657⟩,⟨(R (R Z1600 u79 79) u96 96),Z5690,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z6610 u104 104),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3524,(R Z7260 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z907,Z5259,Z907,Z907⟩,⟨(R u99 Z1805 99),(R Z5851 u127 127),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R Z2691 u20 20),(R Z6814 u108 108),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3780,(R Z7394 u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4914 u20 20) u84 84),(R Z7693 u108 108),(R u76 Z185 76)⟩,⟨Z1224,(R Z5435 u96 96),Z1224,Z1224⟩,⟨(R u57 Z2093 57),Z6178,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2954 121),(R Z6988 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z5070 u20 20) u84 84),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1394,(R (R Z5607 u96 96) u127 127),Z1394,Z1394⟩,⟨Z2336,Z6412,Z2336,Z2336⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7166 u104 104),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z699,(R (R Z5151 u20 20) u84 84),Z699,Z699⟩,⟨(R Z1680 u35 35),Z5723,(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨Z2556,Z6713,Z2556,Z2556⟩,⟨Z3579,(R Z7289 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z958,(R Z5302 u127 127),Z958,Z958⟩,⟨Z1837,Z5956,Z1837,Z1837⟩,⟨Z2735,Z6860,Z2735,Z2735⟩,⟨Z3824,Z7458,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z291,(R Z4939 u96 96),Z7735,Z291⟩,⟨(R u121 Z1276 121),(R Z5480 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6224,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),(R Z7033 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5089 u20 20) u84 84) u96 96),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5636 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),(R Z6478 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3375,Z7200,Z3375,Z3375⟩⟩,⟨⟨Z758,(R (R Z5173 u20 20) u84 84),Z758,Z758⟩,⟨Z1734,Z5771,Z1734,Z1734⟩,⟨Z2610,Z6745,Z2610,Z2610⟩,⟨Z3661,Z7322,Z3661,Z3661⟩⟩,⟨⟨Z1056,(R Z5341 u96 96),Z1056,Z1056⟩,⟨Z1903,Z6008,Z1903,Z1903⟩,⟨(R u126 Z2807 126),Z6888,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R Z4072 u96 96),(R Z7517 u104 104),(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4364,Z7589,(R u65 Z33 65)⟩,⟨Z1113,Z5395,Z1113,Z1113⟩,⟨Z1960,Z6070,Z1960,Z1960⟩,⟨Z2857,Z6918,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z368 71),Z4998,(R Z7771 u104 104),(R u71 Z368 71)⟩,⟨Z1338,(R Z5518 u96 96),Z1338,Z1338⟩,⟨(R Z2238 u108 108),Z6304,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3118 u108 108) u128 128),Z7060,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨Z631,(R (R (R Z5115 u20 20) u84 84) u96 96),Z631,Z631⟩,⟨(R u126 Z1546 126),Z5668,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2459,Z6562,Z2459,Z2459⟩,⟨Z3489,Z7242,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z853 65),(R Z5221 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1760,Z5826,Z1760,Z1760⟩,⟨Z2661,Z6773,Z2661,Z2661⟩,⟨Z3727,(R Z7365 u104 104),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4668,Z7641,(R u65 Z66 65)⟩,⟨(R u71 Z1169 71),Z5420,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2042,Z6130,Z2042,Z2042⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6942 u108 108),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z440,(R Z5055 u127 127),(R Z7811 u104 104),Z440⟩,⟨Z1376,(R Z5583 u127 127),Z1376,Z1376⟩,⟨Z2295,Z6362,Z2295,Z2295⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7123 u104 104),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5132 u20 20) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5695,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u57 Z2512 57),(R Z6654 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,Z7264,Z3547,Z3547⟩⟩,⟨⟨(R Z911 u84 84),Z5264,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5858,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2695,Z6831,Z2695,Z2695⟩,⟨Z3786,(R Z7407 u108 108),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4919 u20 20) u84 84),Z7697,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1232 u96 96),(R Z5439 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2117 121),Z6192,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2958 121),Z6995,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z482 76),(R (R (R Z5075 u20 20) u84 84) u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1407,(R Z5615 u96 96),Z1407,Z1407⟩,⟨Z2345,Z6428,Z2345,Z2345⟩,⟨Z3319,Z7179,Z3319,Z3319⟩⟩,⟨⟨Z703,(R (R (R Z5156 u20 20) u84 84) u127 127),Z703,Z703⟩,⟨(R u65 Z1695 65),(R Z5737 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6717,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3593,Z7297,Z3593,Z3593⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5313,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 Z1848 99),Z5966,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6870 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3835,(R Z7483 u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z295,(R Z4953 u96 96),Z7739,Z295⟩,⟨Z1282,Z5492,Z1282,Z1282⟩,⟨Z2180,Z6236,Z2180,Z2180⟩,⟨(R u57 Z3032 57),Z7040,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5093 u20 20) u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1479,(R (R Z5642 u96 96) u127 127),Z1479,Z1479⟩,⟨Z2404,Z6502,Z2404,Z2404⟩,⟨Z3412,Z7209,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5180 u20 20) u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1740,Z5781,Z1740,Z1740⟩,⟨Z2620,Z6750,Z2620,Z2620⟩,⟨Z3674,(R Z7328 u108 108),Z3674,Z3674⟩⟩,⟨⟨Z1067,(R Z5345 u96 96),Z1067,Z1067⟩,⟨Z1914,(R Z6016 u108 108),Z1914,Z1914⟩,⟨(R u126 Z2815 126),Z6892,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z4124 u20 20) u84 84),Z7521,(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4184 u20 20) u84 84),Z7529,(R u1 Z17 1)⟩,⟨Z1075,Z5353,Z1075,Z1075⟩,⟨Z1923,Z6032,Z1923,Z1923⟩,⟨Z2826,Z6898,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z321 71),Z4977,Z7745,(R u71 Z321 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5503,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2188 u108 108),Z6258,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u121 Z3048 121),Z7047,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5098 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1490,(R (R Z5649 u96 96) u127 127),Z1490,Z1490⟩,⟨(R u15 Z2420 15),Z6522,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3422,Z7225,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5185 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1749,Z5786,Z1749,Z1749⟩,⟨(R u99 Z2642 99),Z6758,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3690,(R Z7338 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4432 u96 96),Z7595,(R u1 Z38 1)⟩,⟨Z1123,Z5406,Z1123,Z1123⟩,⟨(R Z1973 u104 104),Z6090,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2876 u127 127),Z6923,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u1 Z405 1),Z5010,(R Z7788 u104 104),(R u1 Z405 1)⟩,⟨Z1347,(R Z5541 u127 127),Z1347,Z1347⟩,⟨Z2248,Z6318,Z2248,Z2248⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7070,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z647 u79 79),(R (R (R Z5120 u20 20) u84 84) u96 96),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1557,Z5678,Z1557,Z1557⟩,⟨Z2472,(R Z6584 u104 104),Z2472,Z2472⟩,⟨Z3500,Z7247,Z3500,Z3500⟩⟩,⟨⟨Z882,(R Z5243 u96 96),Z882,Z882⟩,⟨(R u99 Z1793 99),(R Z5842 u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2671,(R Z6788 u104 104),Z2671,Z2671⟩,⟨Z3739,(R Z7383 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4728 u127 127),(R Z7662 u104 104),(R u65 Z71 65)⟩,⟨Z1177,Z5425,Z1177,Z1177⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z6154 u108 108),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u57 Z2947 57),Z6957,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z5061 u20 20) u84 84),(R Z7837 u108 108),(R Z464 u12 12)⟩,⟨Z1386,(R Z5594 u96 96),Z1386,Z1386⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6386 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7146,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z684,(R (R Z5138 u20 20) u84 84),Z684,Z684⟩,⟨Z1623,(R Z5704 u127 127),Z1623,Z1623⟩,⟨(R u121 Z2541 121),(R Z6682 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,(R Z7278 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R Z916 u84 84),Z5275,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1830,Z5866,Z1830,Z1830⟩,⟨Z2704,(R Z6844 u108 108),Z2704,Z2704⟩,⟨Z3801,(R Z7440 u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z4927,Z7710,(R (R Z269 u5 5) u8 8)⟩,⟨(R u57 Z1242 57),Z5447,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z6202,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2963 121),Z7001,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z5081 u20 20) u84 84),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1424,(R Z5625 u96 96),Z1424,Z1424⟩,⟨(R u126 Z2382 126),Z6454,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3352,Z7185,Z3352,Z3352⟩⟩,⟨⟨(R u15 (R u7 Z714 7) 15),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R u65 Z1704 65),Z5750,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2590,Z6729,Z2590,Z2590⟩,⟨Z3627,Z7307,Z3627,Z3627⟩⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5324,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1879,Z5986,Z1879,Z1879⟩,⟨Z2767,(R Z6878 u108 108),Z2767,Z2767⟩,⟨Z3854,Z7503,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4240,Z7554,(R u65 Z22 65)⟩,⟨Z1082,Z5371,Z1082,Z1082⟩,⟨Z1931,Z6042,Z1931,Z1931⟩,⟨(R (R Z2848 u23 23) u39 39),Z6905,(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4987 u96 96),Z7757,(R u71 Z332 71)⟩,⟨Z1319,(R Z5510 u96 96),Z1319,Z1319⟩,⟨(R Z2210 u35 35),Z6272,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R Z3069 u127 127),Z7052,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R (R Z5102 u20 20) u84 84) u96 96),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1498,Z5653,Z1498,Z1498⟩,⟨Z2438,Z6536,Z2438,Z2438⟩,⟨Z3430,(R Z7233 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5189 u20 20) u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1753,Z5799,Z1753,Z1753⟩,⟨(R u99 Z2647 99),Z6764,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3707,Z7347,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4468 u96 96) u127 127),(R Z7607 u104 104),(R u1 Z43 1)⟩,⟨Z1127,Z5412,Z1127,Z1127⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6106,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2885,(R Z6928 u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z422 65),Z5039,(R Z7793 u108 108),(R u65 Z422 65)⟩,⟨Z1363,(R Z5558 u127 127),Z1363,Z1363⟩,⟨Z2256,(R Z6334 u108 108),Z2256,Z2256⟩,⟨(R u126 Z3199 126),(R Z7077 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z652,(R (R (R Z5124 u20 20) u84 84) u96 96),Z652,Z652⟩,⟨(R u15 Z1569 15),Z5685,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z6592,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3517,Z7255,Z3517,Z3517⟩⟩,⟨⟨Z895,Z5248,Z895,Z895⟩,⟨(R u99 Z1799 99),Z5848,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2678,Z6808,Z2678,Z2678⟩,⟨Z3775,(R Z7391 u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R Z4906 u20 20) u84 84),Z7688,(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5432 u96 96),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u57 Z2086 57),Z6172,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2951 121),(R Z6978 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z472,(R (R Z5067 u20 20) u84 84),(R Z7851 u108 108),Z472⟩,⟨Z1391,(R Z5601 u96 96),Z1391,Z1391⟩,⟨Z2330,Z6400,Z2330,Z2330⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (R Z7163 u104 104) u108 108),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z692,(R (R (R Z5147 u20 20) u84 84) u127 127),Z692,Z692⟩,⟨(R u1 Z1666 1),Z5715,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),(R Z6698 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,(R Z7284 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5296,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1834,(R Z5870 u127 127),Z1834,Z1834⟩,⟨(R Z2716 u84 84),Z6857,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3809,Z7453,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z288,Z4935,(R Z7728 u108 108),Z288⟩,⟨(R u121 Z1270 121),Z5466,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2145,(R Z6216 u104 104),Z2145,Z2145⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7029 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z535,(R (R Z5086 u20 20) u84 84),Z535,Z535⟩,⟨Z1447,(R Z5633 u96 96),Z1447,Z1447⟩,⟨(R u126 Z2390 126),Z6470,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3359,Z7193,Z3359,Z3359⟩⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R (R Z5170 u20 20) u84 84),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨Z1724,Z5759,Z1724,Z1724⟩,⟨Z2602,Z6734,Z2602,Z2602⟩,⟨Z3637,Z7319,Z3637,Z3637⟩⟩,⟨⟨Z1051,Z5338,Z1051,Z1051⟩,⟨Z1899,Z5996,Z1899,Z1899⟩,⟨(R u126 Z2800 126),Z6885,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3875,Z7513,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4308,Z7578,(R u65 Z30 65)⟩,⟨Z1105,Z5383,Z1105,Z1105⟩,⟨Z1955,Z6056,Z1955,Z1955⟩,⟨Z2852,(R Z6912 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z363 71),Z4992,(R Z7765 u108 108),(R u71 Z363 71)⟩,⟨Z1331,(R Z5514 u96 96),Z1331,Z1331⟩,⟨(R u99 Z2233 99),Z6292,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u64 Z3090 64),Z7057,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z609,(R (R Z5112 u20 20) u84 84),Z609,Z609⟩,⟨(R u126 Z1536 126),Z5663,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6550 u104 104),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3454,Z7238,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z847 65),Z5206,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,Z5820,Z1757,Z1757⟩,⟨(R u99 Z2656 99),Z6768,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3713,(R Z7358 u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4588 u127 127),Z7633,(R u65 Z63 65)⟩,⟨(R u71 Z1163 71),(R Z5417 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6122,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2911,Z6937,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z430 65),Z5045,(R (R Z7808 u104 104) u108 108),(R u65 Z430 65)⟩,⟨Z1372,Z5575,Z1372,Z1372⟩,⟨(R Z2266 u12 12),Z6354,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u126 Z3207 126),Z7097,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z663,(R (R Z5128 u20 20) u84 84),Z663,Z663⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5691,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),(R Z6614 u108 108),(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,⟨Z3525,(R Z7261 u108 108),Z3525,Z3525⟩⟩,⟨⟨Z908,Z5261,Z908,Z908⟩,⟨(R u99 Z1808 99),(R Z5852 u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R Z2692 u20 20),Z6818,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3782,Z7403,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4915 u20 20) u84 84),Z7694,(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5436 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u57 Z2095 57),Z6182,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),Z6990,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5071 u20 20) u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1395,(R Z5609 u96 96),Z1395,Z1395⟩,⟨Z2339,Z6416,Z2339,Z2339⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7173,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z700,(R (R Z5152 u20 20) u84 84),Z700,Z700⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5730,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2560,Z6714,Z2560,Z2560⟩,⟨Z3585,Z7291,Z3585,Z3585⟩⟩,⟨⟨Z961,(R Z5309 u127 127),Z961,Z961⟩,⟨Z1838,Z5958,Z1838,Z1838⟩,⟨(R (R Z2740 u54 54) u61 61),Z6861,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3825,(R Z7463 u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z292,Z4945,(R Z7736 u104 104),Z292⟩,⟨(R u121 Z1277 121),Z5486,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6226,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z7037,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5090 u20 20) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1474,(R (R Z5637 u96 96) u127 127),Z1474,Z1474⟩,⟨Z2396,Z6484,Z2396,Z2396⟩,⟨Z3376,Z7201,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5176 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1735,Z5772,Z1735,Z1735⟩,⟨Z2611,Z6746,Z2611,Z2611⟩,⟨Z3663,Z7324,Z3663,Z3663⟩⟩,⟨⟨Z1058,(R Z5342 u96 96),Z1058,Z1058⟩,⟨Z1905,(R Z6010 u104 104),Z1905,Z1905⟩,⟨(R u126 Z2809 126),Z6889,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4080,(R Z7518 u108 108),Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4368 u127 127),Z7591,(R (R u65 Z34 65) u67 67)⟩,⟨Z1114,Z5397,Z1114,Z1114⟩,⟨Z1968,Z6078,Z1968,Z1968⟩,⟨Z2858,Z6919,Z2858,Z2858⟩⟩,⟨⟨(R Z386 u104 104),Z4999,(R Z7772 u108 108),(R Z386 u104 104)⟩,⟨Z1339,(R Z5519 u96 96),Z1339,Z1339⟩,⟨Z2243,Z6306,Z2243,Z2243⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7063 u104 104),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z632,(R (R (R Z5116 u20 20) u84 84) u96 96),Z632,Z632⟩,⟨(R Z1547 u96 96),Z5670,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2461,Z6568,Z2461,Z2461⟩,⟨Z3491,(R Z7243 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z854 65),(R Z5222 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,(R Z5836 u127 127),Z1761,Z1761⟩,⟨Z2666,(R Z6774 u104 104),Z2666,Z2666⟩,⟨Z3729,(R Z7366 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4688,Z7650,(R u65 Z67 65)⟩,⟨(R u71 Z1171 71),Z5421,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2044,Z6136,Z2044,Z2044⟩,⟨(R (R Z2929 u104 104) u128 128),Z6949,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z457,(R Z5056 u127 127),(R Z7812 u108 108),Z457⟩,⟨Z1377,(R Z5586 u127 127),Z1377,Z1377⟩,⟨Z2310,Z6366,Z2310,Z2310⟩,⟨(R u64 Z3219 64),Z7135,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5133 u20 20) u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1611,Z5696,Z1611,Z1611⟩,⟨(R u57 Z2518 57),(R Z6658 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,Z7266,Z3550,Z3550⟩⟩,⟨⟨(R Z912 u84 84),Z5266,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5859 u127 127),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2697,(R Z6834 u104 104),Z2697,Z2697⟩,⟨Z3792,Z7408,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4920 u20 20) u84 84) u127 127),(R Z7701 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5440 u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u121 Z2119 121),Z6194,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2959 121),(R Z6996 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z483,(R (R Z5076 u20 20) u84 84),Z483,Z483⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z5616 u96 96) u127 127),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2346,(R Z6430 u104 104),Z2346,Z2346⟩,⟨Z3321,Z7180,Z3321,Z3321⟩⟩,⟨⟨Z704,(R (R Z5158 u20 20) u84 84),Z704,Z704⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5741,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2584 u58 58),Z6719,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3595,Z7298,Z3595,Z3595⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5314 u96 96),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u99 Z1854 99),Z5970,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2757,Z6872,Z2757,Z2757⟩,⟨Z3837,(R Z7485 u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z296,Z4959,Z7740,Z296⟩,⟨Z1288,(R Z5493 u127 127),Z1288,Z1288⟩,⟨(R Z2183 u108 108),Z6238,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u57 Z3033 57),Z7041,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5094 u20 20) u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1481,(R Z5644 u96 96),Z1481,Z1481⟩,⟨Z2407,Z6510,Z2407,Z2407⟩,⟨Z3413,Z7216,Z3413,Z3413⟩⟩,⟨⟨Z799,(R (R Z5181 u20 20) u84 84),Z799,Z799⟩,⟨Z1741,(R Z5782 u127 127),Z1741,Z1741⟩,⟨Z2626,Z6751,Z2626,Z2626⟩,⟨Z3675,Z7331,Z3675,Z3675⟩⟩,⟨⟨Z1070,(R Z5348 u96 96),Z1070,Z1070⟩,⟨Z1919,Z6018,Z1919,Z1919⟩,⟨(R u126 Z2816 126),Z6893,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z4128 u20 20) u84 84),Z7522,(R (R Z4128 u20 20) u84 84),(R (R Z4128 u20 20) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31992 ok31992)
